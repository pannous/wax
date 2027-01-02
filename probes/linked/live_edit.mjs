// node live_edit.mjs [<build>…]: one value of a julia changed by one key in the deployed playground, in headless Chrome: ms from
// the key to the new picture, and whether that edit was compiled by a compiler that waited. Needs playwright and a Chrome;
// it runs on GitHub (the branch trial-live-edit), never on the Mac. Of several
// builds the site still holds (its builds/<build>) each is timed in turn, round by round, on the same machine; none named is the live one
import { readFileSync } from "node:fs";
import { chromium } from "playwright";
const PAGE = "https://wax.pannous.com/";
const BUILD = /builds\/([^/"]+)/;
const html = await (await fetch(PAGE)).text(), live = html.match(BUILD)[1];
const builds = process.argv.length > 2 ? process.argv.slice(2) : [live];
const ROUNDS = 7, FIRST_PICTURE_MS = 120000, EDIT_MS = 60000, POLL_MS = 50;
// each program by the text before the digit that changes, and the digits it changes to
const PROGRAMS = [
	{ name: "gallery/julia", file: "samples/graphics/gallery/julia.wax", before: "0.15", digits: "789" },
	{ name: "gpu/julia", file: "samples/gpu/julia.wax", before: "+ .1", digits: "789" },
];
const GPU = ["--enable-unsafe-webgpu", "--enable-unsafe-swiftshader", "--use-webgpu-adapter=swiftshader", "--enable-features=Vulkan", "--use-vulkan=swiftshader", "--use-angle=swiftshader", "--disable-vulkan-surface"];
const pause = ms => new Promise(done => setTimeout(done, ms));

// counts in a worker which compiler each compile takes (driver.js), set before its first compile
const COUNTED = `(() => { if (self.compiles) return true; if (!self.waitingCompilerRan || !self.compiledProgram) return false;
	self.compiles = { waited: 0, all: 0 };
	for (const [name, kind] of [["waitingCompilerRan", "waited"], ["compiledProgram", "all"]]) { const ran = self[name]; self[name] = (...given) => (compiles[kind]++, ran(...given)); }
	return true; })()`;
const inWorkers = async (page, code) => (await Promise.all(page.workers().map(worker => worker.evaluate(code).catch(() => undefined)))).filter(Boolean);
const compiles = async page => (await inWorkers(page, "self.compiles")).reduce((sum, each) => ({ waited: sum.waited + each.waited, all: sum.all + each.all }), { waited: 0, all: 0 });
const waiting = async page => (await inWorkers(page, "typeof waitingCompiler !== 'undefined' && !!waitingCompiler")).length > 0;

// in the page: the picture shown as a number, small; 0 where none is or it has one color
const WATCH = `window.picture = () => {
	const canvas = [...document.querySelectorAll("#paintings canvas"), ...document.getElementById("rendered").shadowRoot?.querySelectorAll("canvas") ?? []].at(-1);
	if (!canvas?.width) return 0;
	const kept = Object.assign(document.createElement("canvas"), { width: 320, height: 180 }), drawing = kept.getContext("2d");
	drawing.drawImage(canvas, 0, 0, 320, 180);
	const pixels = new Uint32Array(drawing.getImageData(0, 0, 320, 180).data.buffer);
	return pixels.every(pixel => pixel === pixels[0]) ? 0 : pixels.reduce((sum, pixel) => (Math.imul(sum, 31) + pixel) | 0, 7);
};
window.edited = { };
addEventListener("keydown", () => {
	const at = performance.now(), before = picture();
	window.edited = { at };
	const look = () => { const now = picture(); if (now && now !== before) window.edited.ms = Math.round(performance.now() - at); else requestAnimationFrame(look); };
	requestAnimationFrame(look);
}, true);`;

const until = async (limit, asked) => { for (const end = Date.now() + limit; Date.now() < end; await pause(POLL_MS)) { const value = await asked(); if (value) return value; } };
async function edit(page, { before }, digit) {
	const counted = await compiles(page);
	return typed(page, before, digit).then(async ms => {
		const now = await compiles(page);
		return { ms, by: now.waited > counted.waited ? "a waiting compiler" : now.all > counted.all ? "a new compiler" : "no compile seen" };
	});
}
async function typed(page, before, digit) {
	await page.evaluate(`{ const at = editor.posFromIndex(editor.getValue().indexOf(${JSON.stringify(before)}) + ${before.length}); editor.focus(); editor.setSelection(at, { line: at.line, ch: at.ch + 1 }); }`);
	await page.keyboard.press(digit);
	return await until(EDIT_MS, () => page.evaluate("window.edited.ms")) ?? `no new picture in ${EDIT_MS} ms; status: ${await page.evaluate("document.getElementById('status').textContent")}`;
}

const browser = await chromium.launch({ channel: "chrome", args: GPU });
for (const program of PROGRAMS) {
	const code = readFileSync(program.file, "utf8");
	const times = Object.fromEntries(builds.map(build => [build, []]));
	for (let round = 1; round <= ROUNDS; round++) for (const build of builds) {
		const context = await browser.newContext();
		const page = await context.newPage();
		if (build !== live) await context.route(PAGE, async route => route.fulfill({ response: await route.fetch(), body: html.replaceAll(live, build) }));
		page.on("worker", worker => until(FIRST_PICTURE_MS, () => worker.evaluate(COUNTED).catch(() => true)));
		await page.goto(PAGE, { waitUntil: "load" });
		// (its service worker loads the page a second time)
		await until(FIRST_PICTURE_MS, () => page.evaluate("crossOriginIsolated && playground.state().ready === 'ready' && !playground.state().pending").catch(() => false));
		await page.evaluate(WATCH);
		const opened = await page.evaluate("[...document.scripts].map(s => s.src.match(/builds\\/([^/]+)/)?.[1]).find(Boolean)");
		if (opened !== build) throw new Error(`the page opened build ${opened}, not ${build}`);
		const earlier = await page.evaluate("picture()");
		await page.evaluate(`void playground.runCode(${JSON.stringify(code)})`);
		const shown = await until(FIRST_PICTURE_MS, () => page.evaluate(`picture() !== ${earlier} && picture()`));
		if (!shown) { console.log(`${program.name} round ${round}: no first picture; status: ${await page.evaluate("document.getElementById('status').textContent")}`); await context.close(); continue; }
		// at once: the next compiler is not ready; then with one waiting; then with the waiting one dropped
		const digits = [...program.digits], said = [];
		const first = await typed(page, program.before, digits[0]);
		said.push(`at once after the first picture ${first} ms`);
		await until(EDIT_MS, () => waiting(page));
		const met = await waiting(page), warm = await edit(page, program, digits[1]);
		said.push(`${met ? "a compiler waiting" : "NO compiler waiting"} ${warm.ms} ms by ${warm.by}`);
		await until(EDIT_MS, () => waiting(page));
		await inWorkers(page, "waitingCompilerDropped()");
		const cold = await edit(page, program, digits[2]);
		said.push(`cold ${cold.ms} ms by ${cold.by}`);
		console.log(`${program.name} ${build} round ${round}: ${said.join("; ")}`);
		times[build].push([first, warm.ms, cold.ms]);
		await context.close();
	}
	const median = values => values.sort((a, b) => a - b)[values.length >> 1];
	for (const [build, timed] of Object.entries(times)) console.log(`${program.name} ${build} medians of ${timed.length}: ${["at once", "waiting", "cold"].map((name, at) => `${name} ${median(timed.map(each => each[at]))} ms`).join(", ")}`);
}
await browser.close();
