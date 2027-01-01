// An edit right after the page opens, two edits quickly after each other, and the page's memory, on several pages in
// turns: `node quick.mjs <rounds> <name>=<site>…`. The time is from the last edit to its answer; an answer is wrong
// when the page, once quiet, shows anything but the newest text's. It exits 1 when one was wrong.
import * as playwright from "playwright";

const LIMIT_MS = 60_000, QUIET_MS = 4000, SETTLED_MS = 8000, SAMPLE = "hello";
// the pauses between two edits: within the editor's own wait of 300 ms, and while the first one's compile runs
const PAUSES_MS = [100, 400, 700];
const [rounds, ...sites] = process.argv.slice(2);
const pages = sites.map(site => [site.slice(0, site.indexOf("=")), site.slice(site.indexOf("=") + 1)]);
const browser = await playwright.chromium.launch({ channel: "chromium", args: ["--enable-unsafe-webgpu"] });
const measured = new Map(); // case → page → values
let answer = 1000, wrong = 0;

function add(what, name, value) {
	if (!measured.has(what)) measured.set(what, new Map());
	const of = measured.get(what);
	of.set(name, [...of.get(name) ?? [], value]);
}
// in the page: the edits with their pauses, as soon as it has an editor; how long the last one's answer took, and the page's text once quiet
const edited = ([answers, pause, limit, quiet]) => new Promise(resolve => {
	const wait = ms => new Promise(done => setTimeout(done, ms));
	const shown = () => document.getElementById("output").innerText.split("\n").map(line => line.trim());
	(async () => {
		while (!window.playground?.code()) await wait(5);
		let began;
		for (const [at, number] of answers.entries()) {
			if (at > 0) await wait(pause);
			began = performance.now();
			playground.setCode(`print ${number}\n`);
		}
		const newest = String(answers.at(-1));
		while (!shown().includes(newest) && performance.now() - began < limit) await wait(5);
		const took = Math.round(performance.now() - began);
		await wait(quiet);
		resolve({ took, text: shown().join(" "), right: shown().includes(newest) && !answers.slice(0, -1).some(number => shown().includes(String(number))) });
	})();
});
async function edit(what, name, page, count, pause = 0) {
	const answers = Array.from({ length: count }, () => ++answer);
	const { took, text, right } = await page.evaluate(edited, [answers, pause, LIMIT_MS, QUIET_MS]);
	add(what, name, took);
	if (right) return;
	wrong++;
	console.log(`quick: wrong, ${name}, ${what}: ${answers.at(-1)} expected, the page shows ${text.slice(0, 200)}`);
}
async function opened(site, use) {
	const context = await browser.newContext({ viewport: { width: 1280, height: 800 } });
	const page = await context.newPage();
	await page.goto(`${site}/#${SAMPLE}`, { waitUntil: "commit" });
	try { await use(page); } finally { await context.close(); }
}
const memory = page => page.evaluate(async () => self.crossOriginIsolated ? Math.round((await performance.measureUserAgentSpecificMemory()).bytes / 2 ** 20) : undefined);

for (let round = 0; round < Number(rounds); round++) {
	for (const [name, site] of round % 2 ? pages.toReversed() : pages) {
		await opened(site, page => edit("one edit at once after opening, ms", name, page, 1));
		await opened(site, page => edit("two edits at once after opening, ms", name, page, 2, PAUSES_MS[1]));
		await opened(site, async page => {
			await page.waitForTimeout(SETTLED_MS);
			const held = await memory(page);
			if (held === undefined) console.log(`quick: ${name} cannot measure its memory`);
			else add("memory of the open page, MB", name, held);
			for (const pause of PAUSES_MS) await edit(`two edits ${pause} ms apart, ms`, name, page, 2, pause);
			await page.waitForTimeout(SETTLED_MS);
			if (held !== undefined) add("memory after the edits, MB", name, await memory(page));
		});
	}
}
await browser.close();
const median = values => values.toSorted((one, other) => one - other)[values.length >> 1];
for (const [what, of] of measured) {
	console.log(`${what.padEnd(40)} ${[...of].map(([name, values]) => `${name} ${median(values)} (${Math.min(...values)}-${Math.max(...values)}, ${values.length})`).join("   ")}`);
}
console.log(wrong ? `${wrong} answers were not the newest text's` : "every answer was the newest text's");
process.exit(wrong ? 1 : 0);
