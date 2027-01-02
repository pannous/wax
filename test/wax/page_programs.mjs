// Programs run by the playground's own worker code, in node, without a browser: compiled, answered and printed as the page
// does. A program that paints ends after its first FRAMES_SEEN frames; a GPU, sound and task Workers are not there.
// node test/wax/page_programs.mjs <repository root, its page built> <samples folder> <program.wax or samples/x/y.wax>…
// node test/wax/page_programs.mjs --waiting <the same words>: each program compiled by a compiler that waited while
// the page held the program before it, as the page compiles an edit
// node test/wax/page_programs.mjs --site <folder of a built site> [event…]: its own worker, each page it shows printed: the
// first, then the one after each event of an element (click·1)
import vm from "node:vm";
import { readFileSync, existsSync, statSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { execFileSync } from "node:child_process";
import { webcrypto } from "node:crypto";
const siteAsked = process.argv[2] === "--site";
const waits = process.argv[2] === "--waiting";
const [root, samples, ...programs] = siteAsked ? [process.argv[3], "", ...process.argv.slice(4)] : process.argv.slice(waits ? 3 : 2);
const FRAMES_SEEN = 6, PAINTING_MS = 20000;
const ORIGIN = "http://page.test/";
const diskPath = url => {
	const path = decodeURIComponent(new URL(url, ORIGIN + "web/playground/").pathname.slice(1));
	return path.startsWith("samples/") ? join(samples, path.slice(8)) : join(root, path);
};
class XMLHttpRequest {
	open(method, url) { this.method = method; this.url = url; }
	overrideMimeType() { this.binary = true; }
	setRequestHeader() {}
	getResponseHeader() { return null; }
	send() {
		if (!this.url.startsWith(ORIGIN) && /^https?:/.test(this.url)) { this.status = 200; this.responseText = execFileSync("curl", ["-sfL", this.url], { maxBuffer: 1 << 28 }).toString("latin1"); return; }
		const path = diskPath(this.url);
		if (!existsSync(path)) { this.status = 404; this.responseText = ""; return; }
		this.status = 200;
		if (statSync(path).isDirectory()) this.responseText = readdirSync(path, { withFileTypes: true }).map(e => `<a href="${e.name}${e.isDirectory() ? "/" : ""}">`).join("\n");
		else this.responseText = this.method === "HEAD" ? "" : readFileSync(path).toString(this.binary ? "latin1" : "utf8");
	}
}
// just enough of a canvas for a C window's frames
let drawn = 0;
class OffscreenCanvas {
	constructor(width, height) { this.width = width; this.height = height; }
	getContext() {
		const canvas = this;
		return new Proxy({ canvas, measureText: t => ({ width: t.length * 10, actualBoundingBoxAscent: 8, actualBoundingBoxDescent: 2, fontBoundingBoxAscent: 8, fontBoundingBoxDescent: 2 }), getImageData: (x, y, w, h) => ({ data: new Uint8ClampedArray(w * h * 4) }), createImageData: (w, h) => ({ data: new Uint8ClampedArray(w * h * 4) }) },
			{ get: (own, name) => own[name] ?? (() => { drawn++; }), set: () => true });
	}
}
const page = Object.assign(Object.create(null), {
	console, TextEncoder, TextDecoder, URL, URLSearchParams, WebAssembly, XMLHttpRequest, OffscreenCanvas, performance, crypto: webcrypto, setTimeout, clearTimeout, setInterval, clearInterval, queueMicrotask, atob, btoa, structuredClone, Response, Blob,
	navigator: { userAgent: "node", hardwareConcurrency: 4 }, postMessage() {}, addEventListener() {}, fetch: async url => { const p = diskPath(url); return existsSync(p) ? new Response(readFileSync(p)) : new Response("", { status: 404 }); },
	location: { href: ORIGIN + "web/playground/worker.js", search: "", host: "page.test", protocol: "http:", origin: ORIGIN.slice(0, -1), pathname: "/web/playground/worker.js" },
	GPUShaderStage: { VERTEX: 1, FRAGMENT: 2, COMPUTE: 4 }, GPUBufferUsage: {}, GPUTextureUsage: {}, GPUMapMode: {}, OfflineAudioContext: undefined,
	importScripts() {}, indexedDB: undefined, Worker: class { postMessage() {} addEventListener() {} terminate() {} },
});
page.self = page.globalThis = page;
// the pointer and keys the page shares with its worker (canvas.js), at rest
const canvasSource = readFileSync(join(root, "web/playground/canvas.js"), "utf8");
const KEPT = Number(canvasSource.match(/KEYS_HELD_KEPT = (\d+)/)[1]);
const names = Function("KEYS_HELD_KEPT", "VIEW_NAMES", `return ${canvasSource.match(/POINTER_NAMES = (.*);/)[1]}`)(KEPT, ["view_width", "view_height"]);
page.pagePointer = { values: new Int32Array(names.length), names };
vm.createContext(page);
const load = file => vm.runInContext(readFileSync(join(root, "web/playground", file.split("?")[0]), "utf8"), page, { filename: file });
if (siteAsked) await siteRan(programs);
["imports.js", "js-members.js", "std.js", "host.js"].forEach(load);
vm.runInContext("HOST_PART_FILES", page).forEach(load);
["components.js", "served-files.js", "wasi.js", "driver.js"].filter(f => f !== "served-files.js").forEach(load);
page.frames = 0;
await vm.runInContext("loadDriverCompiler(async r => new Uint8Array(await r.arrayBuffer()))", page);
let failed = 0;
page.codeBefore = "";
for (const program of programs) {
	let printed = "", frames = 0;
	const stop = Date.now() + PAINTING_MS;
	const hooks = { print: t => { printed += t; }, paint: () => { if (++frames >= FRAMES_SEEN || Date.now() > stop) throw new Error("ENOUGH FRAMES"); }, resizeWindow() {}, fullScreen() {}, sound() {}, sleeping() {}, notify() {}, dispatch() {}, listen() {}, savePicture() {}, gpuCanvas() {}, waits: true };
	page.hooksNow = hooks; page.codeNow = readFileSync(existsSync(program) ? program : diskPath(ORIGIN + program), "utf8"); page.fileNow = program.startsWith("samples/") ? program : undefined;
	if (waits && !vm.runInContext("compilerPrepared(codeBefore, fileNow ?? TYPED_FILE), waitingCompiler", page)) throw new Error(`no compiler waits for ${program}`);
	let told;
	try { told = await vm.runInContext("evaluatedNatively(codeNow, fileNow, hooksNow)", page); } catch (e) { told = { error: true, value: "crashed: " + e.stack }; }
	if (waits && vm.runInContext("waitingCompiler", page)) throw new Error(`${program} was compiled by another compiler than the waiting one`);
	page.codeBefore = page.codeNow;
	const bad = told.error && !String(told.value).includes("ENOUGH FRAMES");
	failed += bad ? 1 : 0;
	console.log(`${bad ? "FAIL" : "ok  "} ${program}  frames ${frames}\n  value: ${String(told.value).slice(0, 700)}  served: ${String(told.served ?? told.html ?? "").slice(0, 200)}\n  printed: ${printed.slice(-600).replaceAll("\n", "\n    ")}`);
}
process.exit(failed ? 1 : 0);

// the built site's worker started as its page (site.js) starts it, then told each event; ends the run
async function siteRan(events) {
	let answered;
	page.postMessage = message => {
		if (message.print) return console.log(message.print.text.trimEnd());
		if (message.html !== undefined || message.served !== undefined || message.failure) answered(message);
	};
	page.importScripts = (...files) => files.forEach(load);
	const told = data => new Promise(resolve => { answered = resolve; page.onmessage({ data }); });
	load("site-worker.js");
	const start = { module: ORIGIN + "app.wasm", stored: {}, session: {}, kept: { values: [], files: [] }, request: { method: "GET", path: "/", query: "", headers: {}, body: "" } };
	for (const message of [{ start }, ...events.map(event => ({ event, detail: {} }))]) {
		const { html, served, failure } = await told(message);
		console.log(failure ?? html ?? served);
		if (failure) process.exit(1);
	}
	process.exit(0);
}
