// The time between painted frames of the same programs on the Warp page and on Wax's, in Chromium, Firefox and WebKit, with
// each suspect switched off in turn: `node measure.mjs chromium|firefox|webkit`. Both live sites are read through a server
// here, which isolates them by headers and patches their scripts. Needs Playwright
import { createServer } from "node:http";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import * as playwright from "playwright";

const SITES = { warp: "https://warp.pannous.com", wax: "https://wax.pannous.com" };
const FIRST_PORT = 8100;
const WARM_UP_MS = 4000;
const MEASURED_MS = Number(process.env.MEASURED_MS ?? 25_000);
const START_MS = 90_000;
const SOFTWARE_GPU = ["--enable-unsafe-webgpu", "--enable-unsafe-swiftshader", "--use-webgpu-adapter=swiftshader", "--enable-features=Vulkan", "--use-vulkan=swiftshader", "--use-angle=swiftshader", "--disable-vulkan-surface"];
const LAUNCH = {
	chromium: { channel: "chromium", args: process.platform === "linux" ? SOFTWARE_GPU : ["--enable-unsafe-webgpu"] },
	firefox: { firefoxUserPrefs: { "dom.webgpu.enabled": true, "dom.webgpu.workers.enabled": true, "gfx.webgpu.ignore-blocklist": true } },
	webkit: {},
};

const CHEAP_SHADER = `use shaders
cheap = shader {
	@fragment fn main(@builtin(position) at: vec4f) -> @location(0) vec4f { return vec4f(fract($time), at.x / 320.0, 0.2, 1.0); }
}
`;
// a program's code, or the name of a sample of the page
const PROGRAMS = {
	cheap_on_frame: CHEAP_SHADER + "on frame { paint(cheap, 320, 240) }\n",
	cheap_unpaced: CHEAP_SHADER + "for i in 1..1000000 { paint(cheap, 320, 240) }\n",
	pixels_on_frame: "step = 0\non frame {\n\tglobal step\n\tstep += 1\n\tpaint([1..64 .* step, 1..64 .* 3])\n}\n",
	trails: { sample: "shader_trails" },
	lava_lamp: { sample: "lava_lamp" },
	function_fields: { sample: "function_fields" },
	ocean: { sample: "ocean" },
	growing: CHEAP_SHADER + "row: list<float> = []\nfor i in 1 to 100000 { row += i * 1.5 }\nglobal rows: list<list<float>> = []\non frame {\n\trows += row + [rows.count * 1.0]\n\tpaint(cheap, 320, 240)\n}\n",
	growing_asleep: "use units\nrow: list<float> = []\nfor i in 1 to 100000 { row += i * 1.5 }\nrows: list<list<float>> = []\nwhile yes {\n\trows += row + [rows.count * 1.0]\n\tsleep(40ms)\n}",
	reacting: "use keys\nuse mouse\n" + CHEAP_SHADER + "on frame {\n\tpaint(cheap, 320, 240)\n\tif held_key == \"w\" { print(\"the key w\") }\n\tif mouse_down { print(\"the mouse down\") }\n}\n",
};
const GROWING_LIMIT_MB = 200;
const GROWING_WAIT_MS = 120_000;
const NO_MEMORY_WATCH = [[/const measuresMemory = [^;]*;/, "const measuresMemory = false;"]];
const NO_FRAME_PAUSE = [[/holder\.framePainted = \(\) => \{/, "$& return;"]];
const NO_SUSPENDING = [[/const JSPI = [^;]*;/, "const JSPI = false;"]];
// a run's sleep gives the thread back at most each so many milliseconds; else it spins, or waits on a cell nobody wakes
const SPINS = "while (Date.now() < until) {}";
const WAITS = "const cell = new Int32Array(new SharedArrayBuffer(4)); while (Date.now() < until) Atomics.wait(cell, 0, 0, Math.min(until - Date.now(), 10));";
const pausingEach = (milliseconds, waits = SPINS) => [
	[/holder\.pause = async milliseconds => \{/, `let nextPause = 0;
	holder.pause = async milliseconds => {
		const until = Date.now() + milliseconds;
		if (Date.now() >= nextPause) {
			holder.suspendable = false;
			await new Promise(done => setTimeout(done, 0));
			checkPoint();
			holder.suspendable = true;
			nextPause = Date.now() + ${milliseconds};
		}
		${waits}
		checkPoint();
	};
	holder.pausedBefore = async milliseconds => {`],
	[/const FRAME_PAUSE_MILLISECONDS = 100/, `const FRAME_PAUSE_MILLISECONDS = ${milliseconds}`],
];
// a script of the page as origin/main holds it, which the live bundle holds word for word, as this tree has it
const ofTree = file => [execFileSync("git", ["show", `origin/main:web/playground/${file}`], { cwd: "../.." }).toString(), readFileSync(`../../web/playground/${file}`, "utf8")];
const VARIANTS = {
	"fixed": { site: "wax", patches: [ofTree("host.js"), ofTree("driver.js")] },
	"warp": { site: "warp" },
	"wax": { site: "wax" },
	"wax, no memory watch": { site: "wax", patches: NO_MEMORY_WATCH },
	"wax, no pause after a frame": { site: "wax", patches: NO_FRAME_PAUSE },
	"wax, no suspending (busy wait)": { site: "wax", patches: NO_SUSPENDING },
	"wax, busy wait and no memory watch": { site: "wax", patches: [...NO_SUSPENDING, ...NO_MEMORY_WATCH] },
	"pause each 100 ms, else spin": { site: "wax", patches: pausingEach(100) },
	"pause each 100 ms, else wait": { site: "wax", patches: pausingEach(100, WAITS) },
	"pause each 500 ms, else wait": { site: "wax", patches: pausingEach(500, WAITS) },
	"pause each 2000 ms, else wait": { site: "wax", patches: pausingEach(2000, WAITS) },
	"pause each 500 ms, else wait, asked each 60 s": { site: "wax", patches: [...pausingEach(500, WAITS), [/const MEMORY_PAUSE_MS = 2000/, "const MEMORY_PAUSE_MS = 60000"]] },
};
const wantedVariants = process.env.VARIANTS?.split(";");
const EVERY_VARIANT = new Set(["cheap_on_frame", "lava_lamp"]);

// each GPU job and each painting told to the page: when it ended, how long it took, the shader's text
const JOB_TOLD = `
const jobsTold = new BroadcastChannel("measured frames");
const shaderTexts = new Map();
function gpuJob(word, job, ...rest) {
	const started = performance.now();
	try { return measuredGpuJob(word, job, ...rest); }
	finally {
		const text = job?.shader ?? "";
		if (!shaderTexts.has(text)) shaderTexts.set(text, shaderTexts.size);
		jobsTold.postMessage({ word, at: performance.timeOrigin + performance.now(), took: performance.now() - started, shader: shaderTexts.get(text), length: text.length });
	}
}
`;
const PATCHED_ALWAYS = [[/canvasFailure = failure\.message;/g, "$& jobsTold.postMessage({ failed: canvasFailure });"], [/function gpuJob\(/, JOB_TOLD + "function measuredGpuJob("]];

const fetched = new Map();
const original = url => {
	if (!fetched.has(url)) fetched.set(url, fetch(url).then(async answer => ({ status: answer.status, type: answer.headers.get("content-type"), body: Buffer.from(await answer.arrayBuffer()) })));
	return fetched.get(url);
};
const applied = new Set();
function serve(site, patches, port) {
	return createServer(async (request, response) => {
		const { status, type, body } = await original(SITES[site] + request.url);
		let sent = body;
		if (/\.js(\?|$)/.test(request.url)) {
			const text = body.toString();
			sent = [...PATCHED_ALWAYS, ...patches].reduce((code, [pattern, changed]) => {
				if (code.search(pattern.source ?? pattern.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")) >= 0) applied.add(`${port} ${String(pattern).slice(0, 60).replaceAll("\n", " ")}`);
				return typeof pattern === "string" ? code.replace(pattern, () => changed) : code.replace(pattern, changed);
			}, text);
		}
		response.writeHead(status, { "content-type": type ?? "application/octet-stream", "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp", "cross-origin-resource-policy": "cross-origin" });
		response.end(sent);
	}).listen(port);
}

// in the page, before its scripts: the times of the jobs, of the paintings, of its own frames and of the memory questions
const PAGE_WATCH = () => {
	self.PLAYGROUND_NO_STALE_RELOAD = true;
	const seen = self.seen = { jobs: [], paintings: [], page: [], memory: [] }; self.asking = undefined;
	new BroadcastChannel("measured frames").onmessage = ({ data }) => data.failed ? console.log(`CANVAS FAILED: ${data.failed}`) : seen.jobs.push(data);
	const PageWorker = self.Worker;
	self.Worker = class extends PageWorker {
		constructor(...values) {
			super(...values);
			this.addEventListener("message", ({ data }) => data?.type === "print" ? (self.saidText = (self.saidText ?? "") + data.text) : data?.type === "paint" && seen.paintings.push({ at: performance.timeOrigin + performance.now(), canvas: data.canvas !== undefined }));
		}
	};
	const ticked = () => { seen.page.push(performance.timeOrigin + performance.now()); requestAnimationFrame(ticked); };
	requestAnimationFrame(ticked);
	const measure = performance.measureUserAgentSpecificMemory?.bind(performance);
	if (measure) performance.measureUserAgentSpecificMemory = async () => {
		const asked = self.asking = performance.timeOrigin + performance.now();
		try { return await measure(); } finally { self.asking = undefined; seen.memory.push([asked, performance.timeOrigin + performance.now()]); }
	};
};

const rounded = value => value === undefined || Number.isNaN(value) ? "-" : Math.round(value * 10) / 10;
function gaps(times) {
	const between = times.slice(1).map((at, index) => at - times[index]).sort((a, b) => a - b);
	const part = share => rounded(between[Math.min(between.length - 1, Math.floor(between.length * share))]);
	return { frames: times.length, perSecond: rounded(1000 * between.length / (times.at(-1) - times[0])), median: part(0.5), p95: part(0.95), p99: part(0.99), slowest: rounded(between.at(-1)) };
}

const engine = process.argv[2];
const browser = await playwright[engine].launch(LAUNCH[engine]);
console.log(`${engine} ${browser.version()} on ${process.platform}`);
const rows = [];
const only = process.env.PROGRAMS?.split(" ");
let port = FIRST_PORT;
const ports = Object.fromEntries(Object.entries(VARIANTS).map(([variant, { site, patches = [] }]) => (serve(site, patches, ++port), [variant, port])));

async function measured(program, variant) {
	const context = await browser.newContext({ viewport: { width: 1280, height: 800 } });
	const page = await context.newPage();
	const said = [];
	page.on("console", message => said.push(message.text()));
	page.on("pageerror", error => said.push(error.message));
	try {
		await page.addInitScript(PAGE_WATCH);
		await page.goto(`http://localhost:${ports[variant]}/?no_stale_reload${program.startsWith("growing") ? `&memory_limit=${GROWING_LIMIT_MB}` : ""}`);
		await page.waitForFunction(() => self.playground?.state().ready, undefined, { timeout: START_MS });
		await page.mouse.click(5, 5); // a page nobody touched shows no window
		await page.evaluate(given => {
			const code = given.sample ? playground.exampleSource(given.sample) : given;
			if (code === undefined) throw new Error(`no sample ${given.sample}`);
			seen.jobs.length = seen.paintings.length = 0;
			playground.runCode(code);
		}, PROGRAMS[program]);
		if (program !== "growing_asleep") await page.waitForFunction(() => seen.paintings.length > 2, undefined, { timeout: START_MS });
		if (program.startsWith("growing")) {
			const started = Date.now();
			await page.waitForFunction(() => /over the limit/.test(document.body.innerText), undefined, { timeout: GROWING_WAIT_MS });
			const said = await page.evaluate(() => `${document.body.innerText.match(/stopped: .*/)?.[0]}, ${seen.paintings.length} frames`);
			console.log(`growing, ${variant}: stopped after ${(Date.now() - started) / 1000} s: ${said}`);
			return;
		}
		await page.waitForTimeout(WARM_UP_MS);
		if (program === "reacting") {
			const said = async (text, act) => {
				await page.evaluate(() => { self.saidText = ""; });
				const started = Date.now();
				await act();
				await page.waitForFunction(text => self.saidText.includes(text), text, { timeout: 10_000, polling: 5 });
				return `${text} after ${Date.now() - started} ms`;
			};
			const canvas = page.locator("#paintings canvas").last();
			await canvas.hover();
			console.log(`reacting, ${variant}: ${await said("the mouse down", () => page.mouse.down())}`);
			await page.mouse.up();
			console.log(`reacting, ${variant}: ${await said("the key w", () => page.keyboard.down("w"))}`);
			await page.keyboard.up("w");
			const started = Date.now();
			await page.click("#run");
			await page.waitForFunction(() => /Run/.test(document.querySelector("#run").textContent), undefined, { timeout: 10_000, polling: 5 });
			const stopped = Date.now() - started;
			await page.waitForTimeout(300);
			const before = await page.evaluate(() => seen.paintings.length);
			await page.waitForTimeout(1000);
			console.log(`reacting, ${variant}: Stop shown as stopped after ${stopped} ms, ${await page.evaluate(() => seen.paintings.length) - before} frames in the second after`);
			return;
		}
		await page.evaluate(() => { for (const times of Object.values(seen)) times.length = 0; });
		await page.waitForTimeout(MEASURED_MS);
		const { seen, asking, shown, isolated, gpu } = await page.evaluate(async () => ({ seen: self.seen, asking: self.asking, shown: document.querySelector("#output")?.innerText.slice(0, 300), isolated: crossOriginIsolated, gpu: navigator.gpu ? String((await navigator.gpu.requestAdapter())?.info?.description ?? "no adapter") : "none" }));
		const paints = seen.jobs.filter(({ word }) => /paint|render/.test(word));
		const waits = paints.map(({ took }) => took).sort((a, b) => a - b);
		const row = { program, variant, ...gaps(seen.paintings.map(({ at }) => at)), gpuMedian: rounded(waits[waits.length >> 1]), gpuSlowest: rounded(waits.at(-1)),
			toCanvas: seen.paintings.filter(({ canvas }) => canvas).length, pixels: seen.paintings.filter(({ canvas }) => !canvas).length,
			words: [...new Set(seen.jobs.map(({ word }) => word))].join(" "), shaders: new Set(paints.map(({ shader }) => shader)).size, shaderLength: Math.max(0, ...paints.map(({ length }) => length)),
			pageSlowest: gaps(seen.page).slowest, pagePerSecond: gaps(seen.page).perSecond, memoryAsked: seen.memory.map(([from, to]) => Math.round(to - from)).join(" ") };
		rows.push(row);
		console.log(JSON.stringify(row));
		if (process.env.SAY) console.log(`   isolated ${isolated}, gpu ${gpu}; shown: ${shown}`);
		// the frames of each second, `?` where a memory question was open
		const from = Math.min(...seen.paintings.map(({ at }) => at));
		const open = at => (asking && at >= asking) || seen.memory.some(([asked, answered]) => at >= asked && at <= answered);
		const seconds = Array.from({ length: MEASURED_MS / 1000 }, (_, second) => `${seen.paintings.filter(({ at }) => Math.floor((at - from) / 1000) === second).length}${open(from + second * 1000 + 500) ? "?" : ""}`);
		console.log(`   each second: ${seconds.join(" ")}`);
		said.filter(text => text.startsWith("CANVAS")).slice(0, 2).forEach(text => console.log(`   ${text}`));
	} catch (failure) {
		const shown = await page.evaluate(() => document.querySelector("#output")?.innerText.slice(0, 500)).catch(() => "");
		console.log(`✗ ${program}, ${variant}: ${failure.message.split("\n")[0]}; shown: ${shown}; said: ${said.slice(-5).join(" | ").slice(0, 600)}`);
	}
	finally { await context.close(); }
}

for (const program of Object.keys(PROGRAMS)) {
	if (only && !only.includes(program)) continue;
	for (const variant of wantedVariants ?? Object.keys(VARIANTS)) if (wantedVariants || EVERY_VARIANT.has(program) || ["warp", "wax", "wax, no suspending (busy wait)"].includes(variant)) await measured(program, variant);
}
const COLUMNS = ["program", "variant", "perSecond", "median", "p95", "p99", "slowest", "gpuMedian", "gpuSlowest", "toCanvas", "pixels", "shaders", "shaderLength", "pageSlowest", "memoryAsked"];
const table = [COLUMNS, COLUMNS.map(() => "---"), ...rows.map(row => COLUMNS.map(name => row[name]))].map(cells => `| ${cells.join(" | ")} |`).join("\n");
console.log(`patches applied:\n${[...applied].sort().join("\n")}\n${table}`);
if (process.env.GITHUB_STEP_SUMMARY) (await import("node:fs")).appendFileSync(process.env.GITHUB_STEP_SUMMARY, `## ${engine} ${process.platform}\n\n${table}\n`);
process.exit(0);
