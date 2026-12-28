#!/usr/bin/env bash
# the drafts beside the tracked files: how many lines differ
cd "$(dirname "$0")/wasm"; tree=/Volumes/Worktrees/language-proof/wax/proofs/language
for f in *.lean; do for d in . wasm kernel; do t="$tree/$d/$f"; [ -f "$t" ] && ! cmp -s "$f" "$t" && echo "$d/$f $(diff "$f" "$t" | grep -c '^[<>]')"; done; done
echo "tracked without a draft:"; (cd "$tree" && find . -name '*.lean') | while read -r t; do [ -f "$(basename "$t")" ] || echo "$t"; done
