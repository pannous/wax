// The time from opening a sample to its first picture or text, split into its stages, on a live or served playground:
// `node start.mjs chromium|webkit [<site>]`, env SAMPLES, ROUNDS. Needs Playwright.
import * as playwright from "playwright";

const SITE = process.argv[3] ?? "https://wax.pannous.com";
const SAMPLES = (process.env.SAMPLES ?? "lava_lamp shader_trails fizzbuzz").split(" ");
const ROUNDS = Number(process.env.ROUNDS ?? 2);
const SETTLED = (process.env.SETTLED ?? "20000").split(" ").map(Number);
// EDITED: only an edited value is measured, "<sample>|<text>|<its first replacement>|<its second>"
const EDITED = process.env.EDITED?.split("|");
const EDITS_APART_MS = 5000;
const SHOWN_MS = 40_000;
const MARK = "start-watch ";
const engine = process.argv[2];
const browser = await playwright[engine].launch(engine === "chromium" ? { channel: "chromium", args: ["--enable-unsafe-webgpu"] } : {});
console.log(`${engine} ${browser.version()} on ${process.platform}, ${SITE}`);

// in the page, before its scripts: each stage, the compiler's last chunk and the first picture or text, by the clock
const PAGE_WATCH = mark => {
	const tell = (name, more = {}) => console.log(mark + JSON.stringify({ name, at: performance.timeOrigin + performance.now(), ...more }));
	tell("page opened");
	const PageWorker = self.Worker;
	self.Worker = class extends PageWorker {
		constructor(...values) {
			super(...values);
			this.addEventListener("message", ({ data }) => {
				if (data?.type === "stage") tell(data.stage);
				else if (data?.type === "loading") tell("chunk", { loaded: data.loaded });
				else if (["ready", "report", "module"].includes(data?.type)) tell(`(${data.type})`, data.type === "module" ? { size: data.bytes.length } : data.type === "report" ? { report: JSON.stringify(data.report).slice(0, 1500) } : {});
				else if (["paint", "print", "listening", "gpu canvas"].includes(data?.type)) tell(`shows ${data.type}`, { text: data.text?.slice(0, 40) });
			});
		}
	};
};

const rows = [];
async function opened(context, scene, sample, act, settled = 20_000, edits = []) {
	const page = await context.newPage();
	let events = [];
	page.on("pageerror", error => console.log("PAGE ERROR " + error + " " + error.stack));
	page.on("console", message => { if (!message.text().startsWith(MARK)) console.log("CONSOLE " + message.text().slice(0, 3000)); });
	page.on("console", message => { if (message.text().startsWith(MARK)) events.push(JSON.parse(message.text().slice(MARK.length))); });
	await page.addInitScript(PAGE_WATCH, MARK);
	let began = Date.now();
	const url = `${SITE}/#${sample}`;
	if (act) {
		await page.goto(`${SITE}/`);
		await page.waitForFunction(() => self.playground?.state().ready === "ready", undefined, { timeout: SHOWN_MS });
		await page.waitForTimeout(settled);
		events = [];
		began = await page.evaluate(sample => { const at = performance.timeOrigin + performance.now(); playground.chooseExample(sample); return at; }, sample);
	} else await page.goto(url);
	const first = () => events.find(({ name, at }) => name.startsWith("shows ") && events.some(run => run.name === "running the compiled program" && run.at <= at));
	const until = Date.now() + SHOWN_MS;
	while (!first() && Date.now() < until) await page.waitForTimeout(100);
	await page.waitForTimeout(1500);
	const shown = first();
	const last = (name, before = shown?.at ?? Infinity) => events.filter(event => event.name === name && event.at <= before).at(-1)?.at;
	const span = (from, to) => from === undefined || to === undefined ? "-" : Math.round(to - from);
	const running = last("running the compiled program"), warming = last("warming up the compiler"), chunk = last("chunk"), ready = last("(ready)"), evaluating = events.findLast(({ name, at }) => name.startsWith("evaluating run") && at <= running)?.at;
	const row = { scene, sample, total: span(began, shown?.at), "page to worker": span(began, last("loading its scripts")), "worker scripts": span(last("loading its scripts"), last(events.find(({ name }) => name.startsWith("downloading"))?.name)),
		download: span(last(events.find(({ name }) => name.startsWith("downloading"))?.name), chunk), "prepare compiler": span(chunk, warming ?? ready), "compile before ready": span(warming, ready), "ready to run": span(ready ?? began, evaluating), "compile in run": span(evaluating, running), "start to shown": span(running, shown?.at), shows: shown?.name, module: events.findLast(({ name }) => name === "(module)")?.size, pages: events.filter(({ name }) => name === "page opened").length };
	rows.push(row);
	for (const { report } of events) if (report) console.log("REPORT " + report);
	console.log(JSON.stringify(row));
	if (act) console.log(`   version asked: ${JSON.stringify(await page.evaluate(began => performance.getEntriesByType("resource").filter(({ name, startTime }) => /version\.js/.test(name) && performance.timeOrigin + startTime >= began - 5).map(({ startTime, duration }) => [Math.round(performance.timeOrigin + startTime - began), Math.round(duration)]), began))}`);
	console.log(`   ${events.filter(({ name, at }) => name !== "chunk" && at <= (shown?.at ?? Infinity) + 1).map(({ name, at }) => `${Math.round(at - began)} ${name}`).join(" | ")}`);
	for (const edit of edits) {
		await page.waitForTimeout(EDITS_APART_MS);
		events = [];
		const at = await page.evaluate(([sample, from, to]) => {
			const source = playground.exampleSource(sample);
			if (!source.includes(from)) throw new Error(`no ${from} in ${sample}`);
			const at = performance.timeOrigin + performance.now();
			playground.runCode(source.replace(from, to));
			return at;
		}, [sample, edits.from, edit]);
		const until = Date.now() + SHOWN_MS;
		while (!first() && Date.now() < until) await page.waitForTimeout(50);
		for (const { report } of events) if (report) console.log("REPORT AFTER EDIT " + report);
		const shown = first(), running = events.find(({ name }) => name === "running the compiled program");
		rows.push({ scene: `edited to ${edit}`, sample, total: shown ? Math.round(shown.at - at) : "-", "until it runs": running ? Math.round(running.at - at) : "-" });
		console.log(JSON.stringify(rows.at(-1)));
		await page.waitForTimeout(1000);
		await page.screenshot({ path: `pictures/${new URL(SITE).port}-${sample}-${edits.indexOf(edit) + 1}.png` });
	}
	await page.close();
}
const only = process.env.ONLY_CHOSEN;
if (EDITED) for (let round = 0; round < ROUNDS; round++) {
	const context = await browser.newContext({ viewport: { width: 1280, height: 800 } });
	const [sample, from, ...edits] = EDITED;
	await opened(context, "first visit", sample, false, 0, Object.assign(edits, { from }));
	await context.close();
} else for (let round = 0; round < ROUNDS; round++) for (const sample of SAMPLES) {
	let context = await browser.newContext({ viewport: { width: 1280, height: 800 } });
	if (!only) await opened(context, "first visit", sample);
	if (!only) await opened(context, "second visit, same sample", sample);
	await context.close();
	context = await browser.newContext({ viewport: { width: 1280, height: 800 } });
	for (const settled of SETTLED) await opened(context, `chosen ${settled} ms after the page is ready`, sample, true, settled);
	if (!only) await opened(context, "later visit, another sample", SAMPLES[(SAMPLES.indexOf(sample) + 1) % SAMPLES.length]);
	await context.close();
}
const names = Object.keys(rows[0]);
const table = [names, names.map(() => "---"), ...rows.map(row => names.map(name => row[name]))].map(cells => `| ${cells.join(" | ")} |`).join("\n");
console.log(table);
await browser.close();
