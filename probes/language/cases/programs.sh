#!/usr/bin/env bash
# recompiles the program modules in the newest test folder from the tree's sources: programs.sh <module or program>...
tree=/Volumes/Worktrees/language-proof; folder=$(ls -td $tree/data/wax-tests/language_proof.*/ | head -1); m=$folder/modules; l=$tree/wax/proofs/language
cd $m
for p; do echo "-- $p"
	case $p in
	factorial) { printf 'import %s\n' decoded factorial_forms; cat ../factorial.export.lean $l/integers.lean $l/factorial.lean $l/wasm/factorial.lean; } >factorial.lean;;
	accounts|terms) { printf 'import %s\n' decoded ${p}_forms; cat $l/wasm/$p.lean; } >$p.lean;;
	*) cp $l/{,kernel/,wasm/}$p.lean . 2>/dev/null;;
	esac
	LEAN_PATH=$tree/data/lean/wasmpi/.lake/build/lib/lean:. lean -R . -o $p.olean $p.lean 2>&1 | grep -v '^  ' | grep -A25 'error\|rests' | cut -c1-260 | head -40
done
