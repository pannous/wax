#!/usr/bin/env bash
# edited.sh <program> [<compiler>]: as counted.sh, of the edit alone: the compiler waits for the program first, as the page's does
cd "$(dirname "$0")/../../data/linked" || exit 1
../../scripts/job-slot.sh --measure ./waiting "compiler/${2:-counting.wasm}" /made="$PWD" /programs="$PWD/programs" /compiler="$PWD/compiler" -- /compiler/wax.wasm --waiting --stage-costs "/programs/$1.wax" "$1.wasm" >"$1.edit" 2>&1
grep -v '^F' "$1.edit"
