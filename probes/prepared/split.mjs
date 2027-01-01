// One edit of a sample split into its steps, on a site patched by patch.py: `node split.mjs <site> <sample> <from> <to> …`
// --said: the sample prints, its report is the end of an edit, not a picture; --soon: each edit comes right after the
// report of the one before; --inside: so too, and it runs at once, without the editor's wait, inside the preparing
import * as playwright from "playwright";
import { spawn } from "node:child_process";

const words = process.argv.slice(2), said = words.includes("--said"), inside = words.includes("--inside"), soon = inside || words.includes("--soon");
const [site, sample, from, ...edits] = words.filter(word => !word.startsWith("--"));
const PAUSE_MS = soon ? 0 : 6000, LIMIT_MS = 120_000, REPEATS = 10;
const browser = await playwright.chromium.launch({ channel: "chromium", args: ["--enable-unsafe-webgpu"] });
console.log(`split: chromium ${browser.version()} ${sample}${inside ? " inside" : soon ? " soon" : ""}`);
const page = await (await browser.newContext({ viewport: { width: 1280, height: 800 } })).newPage();
let events = [];
page.on("console", message => { if (message.text().startsWith("split-watch ")) events.push(JSON.parse(message.text().slice(12))); });
await page.addInitScript(() => {
	const PageWorker = self.Worker;
	let made = 0;
	self.Worker = class extends PageWorker {
		constructor(...values) {
			super(...values);
			const number = ++made, tell = more => console.log("split-watch " + JSON.stringify({ worker: number, at: performance.timeOrigin + performance.now(), ...more }));
			if (String(values[0]).includes("task-worker")) return;
			tell({ name: "worker asked for" });
			this.addEventListener("message", ({ data }) => {
				if (data?.type === "split") tell(data);
				else if (["paint", "gpu canvas", "report"].includes(data?.type)) tell({ name: `page hears ${data.type}` });
			});
		}
	};
});
const until = async (what, limit = LIMIT_MS) => {
	const end = Date.now() + limit;
	while (!what() && Date.now() < end) await page.waitForTimeout(20);
	return what();
};
const named = name => events.find(event => event.name === name);
const shown = () => said ? named("page hears report") : (named("gpu canvas") ?? named("page hears gpu canvas") ?? named("page hears paint"));
const first3 = all => all.filter((event, at) => !event.name.startsWith("page hears paint") || all.slice(0, at).filter(({ name }) => name === event.name).length < 2).sort((one, other) => one.at - other.at);
const line = (began, all) => first3(all).map(({ name, at, worker, took, type, ...more }) => `${Math.round(at - began)} w${worker} ${name}${took === undefined ? "" : ` (${took.toFixed(0)} ms)`}${Object.keys(more).length ? " " + JSON.stringify(more) : ""}`).join("\n   ");
let began = Date.now();
await page.goto(`${site}/#${sample}`);
await until(shown);
await page.waitForTimeout(PAUSE_MS);
console.log(`split: opened\n   ${line(began, events)}`);
const source = await page.evaluate(sample => playground.exampleSource(sample), sample);
for (const edit of edits) {
	if (soon) await until(() => !named("page hears gpu canvas") || named("page hears report"), 3000); // the edit before leaves no event to this one
	events = [];
	began = await page.evaluate(([code, inside]) => { const at = performance.timeOrigin + performance.now(); inside ? void playground.runCode(code) : playground.setCode(code); return at; }, [source.replace(from, edit), inside]);
	await until(shown);
	if (!said) await until(() => named("gpu done 1"), 3000);
	if (soon) await until(() => named("page hears report"), 3000);
	else await page.waitForTimeout(1500);
	console.log(`split: edited to ${edit}\n   ${line(began, events)}`);
	await page.waitForTimeout(PAUSE_MS);
}
// the memory of the page and its workers, twice as the browser says it after a collection of its own
for (let i = 0; i < 2; i++) console.log(`split: memory ${await page.evaluate(async () => self.crossOriginIsolated ? Math.round((await performance.measureUserAgentSpecificMemory()).bytes / 2 ** 20) : "not measured")} MB`);
events = [];
await page.evaluate(() => playground.runCode("1 + 1"));
await page.waitForTimeout(8000);
events = [];
const file = await page.evaluate(() => "playground.wax");
await page.evaluate(([code, file, times]) => new BroadcastChannel("split").postMessage({ code, file, times, pause: 300 }), [source, file, REPEATS]);
await until(() => named("repeats done"));
console.log(`split: repeated in one worker: ${events.filter(({ name }) => name === "compile").map(({ took }) => Math.round(took)).join(" ")} ms`);
await browser.close();
