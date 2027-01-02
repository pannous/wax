// node [--cpu-prof …] edit.mjs <folder> <compiler.wasm> <program.wax> <out.wasm> [<runs>], each in the folder: the compiler waits for
// the program, then compiles it, as the page's does (web/playground/driver.js compilerPrepared); says both times in V8, in ms
import { readFileSync } from "node:fs";
import { WASI } from "node:wasi";
const [folder, compiler, program, out, runs = 4] = process.argv.slice(2);
const GUEST = "/made";
const args = [`${GUEST}/${compiler}`, "--waiting", `${GUEST}/${program}`, `${GUEST}/${out}`];
const module = new WebAssembly.Module(readFileSync(`${folder}/${compiler}`));
const times = [];
for (let run = 0; run < runs; run++) {
	// (a module's first folder is its current one)
	const wasi = new WASI({ version: "preview1", args, env: {}, preopens: { ".": folder, [GUEST]: folder }, returnOnExit: true });
	const instance = new WebAssembly.Instance(module, wasi.getImportObject());
	wasi.initialize({ exports: { memory: instance.exports.memory } });
	const begun = performance.now();
	instance.exports.main();
	const waiting = performance.now();
	instance.exports.given_compiled();
	times.push(`${(waiting - begun).toFixed(0)}+${(performance.now() - waiting).toFixed(0)}`);
}
console.log(`${program}: waiting+edit, ms: ${times.join("  ")}`);
