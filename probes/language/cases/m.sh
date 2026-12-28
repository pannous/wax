#!/usr/bin/env bash
# compiles the drafts of the wasm half: m.sh <module>...
cd "$(dirname "$0")/wasm"
for m; do echo "-- $m"; LEAN_PATH=/Volumes/Worktrees/language-proof/data/lean/wasmpi/.lake/build/lib/lean:. lean -R . -o $m.olean $m.lean 2>&1; done
