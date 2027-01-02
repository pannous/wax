#!/usr/bin/env bash
# run.sh: a compiled library reaches the class of a program linked to it, beside it (V8, wasmtime) and merged into one
# module; then what a call through the joined head costs against today's chain of tests
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); made=$here/../../../data/linked/dispatch; mkdir -p "$made"; cd "$made"
for module in library program; do wasm-tools parse "$here/$module.wat" -o $module.wasm; wasm-tools validate $module.wasm; done
wasm-merge --all-features --disable-custom-descriptors library.wasm library program.wasm program -o merged.wasm
wasm-opt --all-features --disable-custom-descriptors -O3 merged.wasm -o optimized.wasm
cat >timed.mjs <<'J'
import { readFileSync } from "fs"
const instance = (file, imports) => new WebAssembly.Instance(new WebAssembly.Module(readFileSync(file)), imports).exports
const CALLS = 1e8, ROUNDS = CALLS / 1000
for (const [name, exports] of [["beside", instance("program.wasm", { library: instance("library.wasm") })], ["merged", instance("merged.wasm")], ["optimized", instance("optimized.wasm")]]) {
	const nanoseconds = way => { exports[way](ROUNDS / 10); const from = performance.now(); exports[way](ROUNDS); return ((performance.now() - from) * 1e6 / CALLS).toFixed(2) }
	console.log(`V8 ${name}: reached ${exports.reached()}, ns a call: ${["chain", "head", "slot"].map(way => `${way} ${nanoseconds(way)}`).join(", ")}`)
}
J
node timed.mjs
wasm="-W gc=y,function-references=y,tail-call=y"
echo "wasmtime beside: reached $(wasmtime run $wasm --preload library=library.wasm --invoke reached program.wasm 2>/dev/null)"
echo "wasmtime merged: reached $(wasmtime run $wasm --invoke reached merged.wasm 2>/dev/null)"
for way in chain head slot; do
	from=$(python3 -c 'import time;print(time.time())'); wasmtime run $wasm --preload library=library.wasm --invoke $way program.wasm 100000 >/dev/null 2>&1
	python3 -c "import time;print('wasmtime $way: %.2f ns a call, start included' % ((time.time()-$from)*10))"
done
