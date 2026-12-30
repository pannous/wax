#!/usr/bin/env bash
# probes/profiled_folder.sh <compiler folder> <new folder>: that folder cloned, its compiler merged with its types module
# into one file, which probes/profile_compile.sh can sample
set -e
cp -Rc "$1" "$2"; cd "$1"
types=$(wasm-objdump -j Import -x wax1.wasm 2>/dev/null | grep -oE 'types-[0-9]+\.wasm' | head -1); types=${types:-types-1607907546.wasm}
wasm-merge --all-features --disable-compact-imports --disable-custom-descriptors --skip-export-conflicts -g wax1.wasm main "$types" "$types" -o "$2/wax1.wasm"
