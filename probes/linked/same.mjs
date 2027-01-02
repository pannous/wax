// node same.mjs <folder> <compiler.wasm> <program.wax>…, the compiler in the folder: each program compiled by a compiler that
// waited for it, and by one that waited for the program before it in the list, gives the bytes of a compile from
// nothing, or a refusal as it does; it leaves same.wax and same.wasm in the folder
import { readFileSync, writeFileSync } from "node:fs";
import { WASI } from "node:wasi";
const [folder, compiler, ...programs] = process.argv.slice(2);
const GUEST = "/made", EDITED = "same.wax", OUT = "same.wasm";
const module = new WebAssembly.Module(readFileSync(`${folder}/${compiler}`));
// the bytes the code gives, compiled by a compiler that waited while the file held `before` (none: compiled at once)
function compiled(code, before) {
	writeFileSync(`${folder}/${OUT}`, "");
	writeFileSync(`${folder}/${EDITED}`, before ?? code);
	const args = [`${GUEST}/${compiler}`, ...(before === undefined ? [] : ["--waiting"]), `${GUEST}/${EDITED}`, `${GUEST}/${OUT}`];
	const wasi = new WASI({ version: "preview1", args, env: {}, preopens: { ".": folder, [GUEST]: folder }, returnOnExit: true });
	const { exports } = new WebAssembly.Instance(module, wasi.getImportObject());
	wasi.initialize({ exports: { memory: exports.memory } });
	try {
		exports.main();
		if (before !== undefined) { writeFileSync(`${folder}/${EDITED}`, code); exports.given_compiled(); }
	} catch { }
	return readFileSync(`${folder}/${OUT}`);
}
let previous, different = 0;
for (const program of programs) {
	const code = readFileSync(program);
	const fresh = compiled(code);
	for (const [name, before] of [["itself", code], ["the one before", previous ?? code]]) {
		const same = compiled(code, before).equals(fresh);
		if (!same) different++;
		console.log(`${same ? "same" : "DIFFERENT"}  ${program} waited for by ${name}, ${fresh.length} bytes`);
	}
	previous = code;
}
process.exit(different ? 1 : 0);
