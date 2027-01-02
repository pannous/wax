#!/usr/bin/env bash
# counted.sh <program>: the operators the counting compiler (probes/linked_counting.sh) runs for a program of
# data/linked/programs, by stage and by function, into data/linked/<program>.costs
cd "$(dirname "$0")/../../data/linked" || exit 1
../../scripts/job-slot.sh --measure ./fuel compiler/counting.wasm /made="$PWD" /programs="$PWD/programs" /compiler="$PWD/compiler" -- /compiler/wax.wasm --stage-costs "/programs/$1.wax" "$1.wasm" >"$1.costs" 2>&1
grep -v '^F' "$1.costs"
