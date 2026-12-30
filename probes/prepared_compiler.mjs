/* probes/prepared_compiler.mjs <seed folder> <program>…: compiles made by a waiting compiler instance (--waiting, then
   given_compiled) against those of a fresh one, in the page's own file system and compiler host (web/playground): the
   same bytes, status and messages, also after a failed compile and after a change in a file the program uses; and the
   memory one waiting instance takes. Run with node --expose-gc --stack-size=60000. */
import vm from "node:vm";
import { readFileSync, existsSync, statSync, readdirSync } from "node:fs";
import { basename, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { webcrypto } from "node:crypto";

const [seed, ...programs] = process.argv.slice(2);
const ROOT = fileURLToPath(new URL("..", import.meta.url));
const ORIGIN = "http://page.test/", SEED_FOLDER = "web/playground/wax-lib";
const diskPath = url => {
	const path = decodeURIComponent(new URL(url, `${ORIGIN}web/playground/`).pathname.slice(1));
	return path.startsWith(SEED_FOLDER) ? join(seed, path.slice(SEED_FOLDER.length)) : join(ROOT, path);
};
class XMLHttpRequest {
	open(method, url) { this.method = method; this.url = url; }
	overrideMimeType() {}
	getResponseHeader() { return this.length; }
	send() {
		const path = diskPath(this.url), there = existsSync(path) && statSync(path);
		this.status = there ? 200 : 404;
		if (!there) return;
		this.length = String(there.size);
		if (there.isDirectory()) {
			const names = readdirSync(path, { withFileTypes: true }).map(entry => entry.isDirectory() ? `${entry.name}/` : entry.name);
			if (join(path, "/") === join(ROOT, dirname(SEED_FOLDER), "/")) names.push(`${basename(SEED_FOLDER)}/`); // where build.sh puts the seed
			this.responseText = names.map(name => `<a href="${name}">`).join("\n");
		}
		else this.responseText = this.method === "HEAD" ? "" : readFileSync(path).toString("latin1");
	}
}
const page = { console, TextEncoder, TextDecoder, URL, URLSearchParams, WebAssembly, XMLHttpRequest, performance, crypto: webcrypto, setTimeout, clearTimeout, queueMicrotask, navigator: { userAgent: "node" }, postMessage() {}, addEventListener() {}, importScripts() {},
	location: { href: `${ORIGIN}web/playground/worker.js`, search: "", origin: ORIGIN.slice(0, -1) } };
page.self = page.globalThis = page;
vm.createContext(page);
const load = file => vm.runInContext(readFileSync(join(ROOT, "web/playground", file.split("?")[0]), "utf8"), page, { filename: file });
["imports.js", "js-members.js", "std.js", "host.js"].forEach(load);
vm.runInContext("HOST_PART_FILES", page).forEach(load);
["components.js", "wasi.js", "driver.js"].forEach(load);
page.compilerModule_ = new WebAssembly.Module(readFileSync(join(seed, "wax.wasm")));
// compilerRan (driver.js) in two halves: the instance started with its words, then the compile it waits with
vm.runInContext(`
	compilerModule = compilerModule_;
	function compilerStarted(words) {
		let exports, wrote = "";
		const saying = text => { wrote += text; };
		const wasi = wasiImports(() => exports.memory, [COMPILER_LIBRARY + "/wax.wasm", ...words], saying, programFiles, ENVIRONMENT);
		const imports = withWasi(compilerHostWords(() => exports, () => imports, new Map()), wasi);
		exports = new WebAssembly.Instance(compilerModule, imports).exports;
		const status = ranToEnd(exports, saying);
		return { exports, status, saying, said: () => wrote };
	}
	// a raise leaving the export is written and ends the program as main does it
	function givenCompiled(exports) {
		try { exports.given_compiled(); } catch (failure) {
			if (!(failure instanceof WebAssembly.Exception && failure.is(exports.raised))) throw failure;
			exports["wax/uncaught"](failure.getArg(exports.raised, 0));
		}
	}
	function wentOn({ exports, status, saying, said }) {
		return { exports, status: status || ranToEnd({ ...exports, main: undefined, _start: () => givenCompiled(exports) }, saying), said };
	}
	const written = programFiles.written, COMPILED = COMPILED_PATH, encoded = text => utf8.encode(text);
	this.host = { compilerStarted, wentOn, written, COMPILED, encoded };
`, page);
const { compilerStarted, wentOn, written, COMPILED, encoded } = page.host;

const result = ({ status, said }) => {
	const made = Buffer.from(written.get(COMPILED) ?? []).toString("base64");
	written.delete(COMPILED);
	return { made, status, said: said() };
};
const same = (one, other) => JSON.stringify(one) === JSON.stringify(other);
const waiting = program => compilerStarted(["--waiting", program, COMPILED]);
let red = 0;
function check(name, holds) { console.log(`${holds ? "✓" : "✗"} ${name}`); if (!holds) red++; }
function sameAsFresh(name, program, change = () => {}) {
	const instance = waiting(program);
	change(); // the edit comes while the instance waits
	const prepared = result(wentOn(instance)), fresh = result(compilerStarted([program, COMPILED]));
	const outcome = ({ made, status, said }) => `${Buffer.from(made, "base64").length} bytes, status ${status}${said && `: ${said.trim().slice(0, 160)}`}`;
	check(`${name}: ${outcome(fresh)}`, same(prepared, fresh));
	if (!same(prepared, fresh)) console.log(`  waiting: ${outcome(prepared)}`);
	return prepared;
}
const write = (name, code) => written.set(name, encoded(code));

for (const program of programs) {
	write(basename(program), readFileSync(program, "utf8"));
	sameAsFresh(basename(program), basename(program));
}
write("edited.wax", "print 1\n");
const before = sameAsFresh("an edit made while the instance waits", "edited.wax", () => write("edited.wax", "print 2 + 40\n"));
sameAsFresh("a program that is refused", "edited.wax", () => write("edited.wax", "x: int = \"no\"\n"));
check("the compile after a refused one is as before", same(before, sameAsFresh("the compile after it", "edited.wax", () => write("edited.wax", "print 2 + 40\n"))));
write("other.wax", "answer() := 41\n");
write("using.wax", "use other\nprint answer()\n");
const first = sameAsFresh("a program using another file", "using.wax");
check("a change in the other file is seen", !same(first, sameAsFresh("the other file changed while the instance waits", "using.wax", () => write("other.wax", "answer() := 42\n"))));
sameAsFresh("a file made while the instance waits", "edited.wax", () => { write("added.wax", "more() := 7\n"); write("edited.wax", "use added\nprint more()\n"); });

const used = () => { gc(); gc(); return process.memoryUsage().heapUsed; };
const none = used(), held = waiting("edited.wax"), one = used();
const megabytes = bytes => (bytes / 2 ** 20).toFixed(1);
console.log(`one waiting instance holds ${megabytes(one - none)} MB of heap and ${megabytes(held.exports.memory.buffer.byteLength)} MB of linear memory`);
process.exit(red ? 1 : 0);
