// node timed.mjs <program.wasm> <folder of its modules>: each export of no parameters whose name has a `_`, timed in V8
// (the page's engine): the median of nine runs after two warming ones, in ms
import { readFileSync, writeSync } from "node:fs";
const [program, folder] = process.argv.slice(2);
const WARMING = 2, RUNS = 9;
let memory;
const wasi = new Proxy({
	fd_write(file, vectors, count, written) {
		const view = new DataView(memory.buffer);
		let bytes = 0;
		for (let at = 0; at < count; at++) {
			const address = view.getUint32(vectors + 8 * at, true), length = view.getUint32(vectors + 8 * at + 4, true);
			writeSync(1, new Uint8Array(memory.buffer, address, length));
			bytes += length;
		}
		view.setUint32(written, bytes, true);
		return 0;
	},
}, { get: (given, name) => given[name] ?? (() => 0), has: () => true });
const linked = new Map();
function instance(path) {
	const module = new WebAssembly.Module(readFileSync(path));
	const imports = {};
	for (const { module: from } of WebAssembly.Module.imports(module)) {
		if (from === "wasi_snapshot_preview1") imports[from] = new Proxy({}, { get: (_, name) => wasi[name] });
		else {
			if (!linked.has(from)) linked.set(from, instance(from.startsWith("/") ? from : `${folder}/${from}`).exports);
			imports[from] = linked.get(from);
		}
	}
	const made = new WebAssembly.Instance(module, imports);
	memory ??= made.exports.memory;
	return made;
}
const { exports } = instance(program);
memory = exports.memory ?? [...linked.values()][0].memory;
exports.main();
for (const name of Object.keys(exports).filter(name => /^[a-z]+_[a-z_]+$/.test(name) && exports[name].length === 0)) {
	const times = [];
	for (let run = -WARMING; run < RUNS; run++) {
		const begun = performance.now();
		exports[name]();
		if (run >= 0) times.push(performance.now() - begun);
	}
	console.log(name.padEnd(20), times.sort((a, b) => a - b)[RUNS >> 1].toFixed(1));
}
