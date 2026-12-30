#!/usr/bin/env bash
# probes/border.sh <compiler folder> <folder>: a loop calling a small function of a compiled module, and of its source
cd "$2" || exit 1
wax "$1/wax1.wasm" small_lib.wax small_lib.wasm
for way in "" .source; do
	wax "$1/wax1.wasm" border$way.wax border$way.wasm && wax border$way.wasm >/dev/null
	echo "border$way"; /usr/bin/time -l wax border$way.wasm 2>&1 | grep -E "^[0-9.]+$|instructions|user"
done
