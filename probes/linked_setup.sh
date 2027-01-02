#!/usr/bin/env bash
# the compiler of this tree with the library's modules made ready, in data/linked/compiler
cd "$(dirname "$0")/.." || exit 1
source scripts/lib/wax-beside.sh
store=/Volumes/Worktrees/Build/wax-store/wax1-$(wax_compiler_key "$PWD" "$(wax_seed_found)")
mkdir -p data/linked && rm -rf data/linked/compiler
cp -c -R "$store/wax-seed" data/linked/compiler
time wax_library_ready "$PWD/data/linked/compiler/wax.wasm"
