/* probes/prepared_compiler.mjs <seed folder> <program folder> <program>…: compiles made by a waiting compiler instance
   (--waiting, then given_compiled) against those of a fresh one: the same bytes and messages, also after a failed
   compile and after a change in a file the program uses; and the memory one waiting instance takes.
   Run with node --expose-gc --stack-size=60000. */
import { WASI } from "node:wasi";
import { readFileSync, writeFileSync, existsSync, rmSync, openSync, closeSync, mkdirSync } from "node:fs";
import { join, resolve } from "node:path";

const [seed, folder, ...programs] = process.argv.slice(2).map((word, at) => at < 2 ? resolve(word) : word);
const module = new WebAssembly.Module(readFileSync(join(seed, "wax.wasm")));
const said = join(folder, "said.txt"), out = join(folder, "out.wasm");

// a compiler instance whose start ran with these words
function started(...switches) {
	return program => {
		const errors = openSync(said, "w");
		const wasi = new WASI({ version: "preview1", args: ["/compiler/wax.wasm", ...switches, `/source/${program}`, "/source/out.wasm"], preopens: { "/compiler": seed, "/source": folder }, stderr: errors, returnOnExit: true });
		const { exports } = new WebAssembly.Instance(module, wasi.getImportObject());
		const failed = attempt(() => wasi.start({ exports: { memory: exports.memory, _start: exports.main } }));
		return { exports, errors, failed };
	};
}
function attempt(work) {
	try { work(); return ""; } catch (failure) { return `${failure.constructor.name}`; }
}
function result({ errors, failed }) {
	closeSync(errors);
	const made = existsSync(out) ? readFileSync(out).toString("base64") : "";
	rmSync(out, { force: true });
	return JSON.stringify({ made, failed, said: readFileSync(said, "utf8") });
}
const fresh = program => result(started()(program));
const waiting = started("--waiting");
const gone_on = instance => { instance.failed ||= attempt(() => instance.exports.given_compiled()); return result(instance); };

let red = 0;
function check(name, holds) { console.log(`${holds ? "✓" : "✗"} ${name}`); if (!holds) red++; }
const sameAsFresh = (name, program, change = () => {}) => {
	const instance = waiting(program);
	change(); // the edit comes while the instance waits
	const prepared = gone_on(instance), expected = fresh(program);
	const { made, said, failed } = JSON.parse(expected);
	check(`${name}: ${made ? `${Buffer.from(made, "base64").length} bytes` : `refused, ${failed || "no module"}: ${said.trim().split("\n")[0].slice(0, 90)}`}`, prepared === expected);
	return prepared;
};
const write = (name, code) => writeFileSync(join(folder, name), code);

for (const program of programs) sameAsFresh(program, program);
write("edited.wax", "print 1\n");
const before = sameAsFresh("an edit made while the instance waits", "edited.wax", () => write("edited.wax", "print 2 + 40\n"));
sameAsFresh("a program that is refused", "edited.wax", () => write("edited.wax", "x: int = \"no\"\n"));
check("the compile after a refused one is as before", sameAsFresh("the compile after it", "edited.wax", () => write("edited.wax", "print 2 + 40\n")) === before);
write("other.wax", "answer() := 41\n");
write("using.wax", "use \"other.wax\"\nprint answer()\n");
const first = sameAsFresh("a program using another file", "using.wax");
check("a change in the other file is seen", sameAsFresh("the other file changed while the instance waits", "using.wax", () => write("other.wax", "answer() := 42\n")) !== first);
write("added.wax", "more() := 7\n");
rmSync(join(folder, "added.wax"));
sameAsFresh("a file made while the instance waits", "edited.wax", () => { write("added.wax", "more() := 7\n"); write("edited.wax", "use added\nprint more()\n"); });

const used = () => { gc(); gc(); return process.memoryUsage(); };
const none = used(), held = waiting("edited.wax"), one = used();
const megabytes = bytes => (bytes / 2 ** 20).toFixed(1);
console.log(`one waiting instance holds ${megabytes(one.heapUsed - none.heapUsed)} MB of heap and ${megabytes(held.exports.memory.buffer.byteLength)} MB of linear memory`);
for (const name of ["edited.wax", "using.wax", "other.wax", "added.wax", "said.txt", "out.wasm"]) rmSync(join(folder, name), { force: true });
process.exit(red ? 1 : 0);
