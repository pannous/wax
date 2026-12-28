#!/usr/bin/env bash
# what Lean says of a draft module of knot/: l.sh <module> [longest]
export LEAN_PATH=/Volumes/Worktrees/language-proof/data/lean/wasmpi/.lake/build/lib/lean:.
cd "$(dirname "$0")/knot" || exit 1
{ nice timeout 1500 lean -R . -o "$1.olean" "$1.lean" 2>&1 || echo "$1.olean is not made: exit $?"; } | grep -v "^$" | cut -c1-400 | head -c "${2:-4000}"
