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
vm.runInContext(`
	compilerModule = compilerModule_;
	const waits = file => waitingCompiler?.file === file;
	const encoded = text => utf8.encode(text);
	this.host = { compilerPrepared, waitingCompilerDropped, waits, compiledProgram, encoded, written: programFiles.written };
`, page);
const { compilerPrepared, waitingCompilerDropped, waits, compiledProgram, encoded, written } = page.host;

// a compile as the page makes it: its module, what it printed and what it said when it failed
function compiled(program) {
	let printed = "";
	const { module, failure, overflowed } = compiledProgram(program, text => printed += text);
	return { made: Buffer.from(module ?? []).toString("base64"), printed, failure, overflowed };
}
// a name numbers its file by the order files were first read, which a waiting compiler reads otherwise: `222#4 julia`, `Todo 222 9:7`
const unnumbered = ({ made, ...rest }) => JSON.stringify({ made: Buffer.from(made, "base64").toString("latin1").replace(/\b\d+(?=#\d+ | \d+:\d+)/g, ""), ...rest });
const same = (one, other) => unnumbered(one) === unnumbered(other);
let red = 0;
function check(name, holds) { console.log(`${holds ? "✓" : "✗"} ${name}`); if (!holds) red++; }
function sameAsFresh(name, program, change = () => {}) {
	compilerPrepared(program);
	check(`a compiler waits for ${program}`, waits(program));
	change(); // the edit comes while the compiler waits
	const prepared = compiled(program), used = !waits(program), fresh = compiled(program);
	check("it is used once", used);
	const outcome = ({ made, printed, failure }) => `${Buffer.from(made, "base64").length} bytes${printed && `, printed ${printed.trim().slice(0, 80)}`}${failure ? `: ${failure.trim().slice(0, 160)}` : ""}`;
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
check("a library's generic class is made of a parameter of any name", !sameAsFresh("a program with a signal", "edited.wax", () => write("edited.wax", "use signals\ncount = signal(3)\nprint count.value\n")).failure);
write("other.wax", "answer() := 41\n");
write("using.wax", "use other\nprint answer()\n");
const first = sameAsFresh("a program using another file", "using.wax");
check("a change in the other file is seen", !same(first, sameAsFresh("the other file changed while the instance waits", "using.wax", () => write("other.wax", "answer() := 42\n"))));
sameAsFresh("a file made while the instance waits", "edited.wax", () => { write("added.wax", "more() := 7\n"); write("edited.wax", "use added\nprint more()\n"); });

const used = () => { gc(); gc(); return process.memoryUsage().heapUsed; };
waitingCompilerDropped();
const none = used();
compilerPrepared("edited.wax");
const megabytes = bytes => (bytes / 2 ** 20).toFixed(1);
console.log(`one waiting compiler holds ${megabytes(used() - none)} MB of heap`);
compiled("other.wax");
check("another file's compile leaves it waiting", waits("edited.wax"));
compilerPrepared("other.wax");
check("only the last file's compiler waits", waits("other.wax") && !waits("edited.wax"));
process.exit(red ? 1 : 0);
