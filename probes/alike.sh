#!/usr/bin/env bash
# probes/alike.sh <compiler folder> <scratch folder>: the scratch folder's tree/wax/compiler.wax compiled to the
# wax1.wasm of its folder compiler, a clone of the given compiler folder
set -e
[ -d "$2/compiler" ] || cp -Rc "$1" "$2/compiler"
cp "$1/warm.packed" "$1/types.wasm" "$2/tree/wax/"
rm -f "$2/compiler/wax1.wasm"
wax --heap-mb 4095 "/Volumes/Worktrees/Build/wax-store/wax1-8b97a9be70c0ecfb/wax1.wasm" --sources --fast "$2/tree/wax/compiler.wax" "$2/compiler/wax1.wasm"
ls -l "$2/compiler/wax1.wasm"
