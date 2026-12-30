#!/usr/bin/env bash
# The self-build: the compiler wax makes of itself compiles programs, is a fixed point, and is as fast as main.
# Each of wax's own files is checked by that build, which refuses a file using a word of a file it does not use.
# Source: warp-lead's self-build plan, 2026-11-18. Run it with bash test/wax/test_self.sh; its modules run on the native wax on PATH
source "$(dirname "$0")/compile.sh"
root="$(cd -P "$(dirname "$0")/../.." && pwd -P)"
# the wasm operators wax1 may run compiling the seed's source (scripts/fuel.sh), one number on every run and under any
# load, and how many percent more a change may take: lower the ceiling when a landing counts less, raise it only with
# the user's OK
SELF_COMPILE_OPERATORS=268640000000
SLOWER_PERCENT=1
# the system time's options: on macOS (-l) it counts the instructions retired
[ "$(uname)" = Darwin ] && TIME_OPTIONS=-lp || TIME_OPTIONS=-p
# the mark of a line run.sh counts as skipped
SKIPPED="⊘"

# the module wax makes of its own compiler, wax1, compiles programs, and they run; wax1's build of the
# compiler, wax2, is the same bytes, a fixed point; both are built once, their types beside them (compile.sh
# compiler_built)
wax2=$(compiler_built "$stage/self" 2)
wax1=${wax2%2.wasm}1.wasm
# wax1 built, or why not
wax1_built() { [ -f "$wax1" ] || { echo "$wax2"; return 1; }; }
# what a program compiled by wax1 prints, or the error of either
self_built_ran() {
	wax1_built || return
	printf '%s\n' "$2" >"$stage/$1.wax"
	$wax "$wax1" "$stage/$1.wax" "$stage/$1.wasm" 2>&1 && $wax "$stage/$1.wasm" 2>&1
}
check "the compiler wax makes of itself compiles a program that runs" "$(self_built_ran hello 'print "hello from wax"')" "hello from wax"
check "wax built by itself is a fixed point: wax2 is wax1's bytes" "$(wax1_built && { cmp -s "$wax1" "$wax2" && echo same || echo differs; })" "same"
# seed_source: the compiler's source as it stood when wax-seed.lock last changed, one fixed program between two seeds, so
# the count changes only with the compiler that compiles it, never with the source's own growth; the library and the warm
# state it embeds are this tree's; prints its compiler.wax
seed_source() {
	local folder="$stage/seed-source"
	mkdir -p "$folder" && git -C "$tree" archive "$(git -C "$tree" log -1 --format=%H -- wax-seed.lock)" wax lib | tar -x -C "$folder" &&
		cp "$warm_state" "$folder/$WAX_WARM" && cp "$library_module" "$folder/$WAX_LIBRARY_MODULE" && echo "$folder/wax/compiler.wax"
}
# wax1 compiling the seed's source once, its instructions counted by the system's time, each stage's beside them
# (wax/core/stage.wax costed), in any job slot: they are printed only, as the load and the collector move them
measured="$stage/self/measured.txt"
self_compiled() {
	local source
	wax1_built && source=$(seed_source) || return
	"$tree/scripts/job-slot.sh" /usr/bin/time $TIME_OPTIONS $wax "${WAX_COMPILE_HEAP[@]}" "$wax1" "$source" "$stage/self/compiled.wasm" --stage-costs >"$stage/self/compiled.txt" 2>"$measured" || { cat "$stage/self/compiled.txt" "$measured"; return 1; }
}
failed=$(self_compiled) || { check "wax1 compiles the seed's source" "$failed" "compiled"; exit 1; }
# the instructions it retires and each stage's share, so a rise names its stage, then the operators, at most the ceiling
# and the slack; they hold no work of the collector, which the instructions show
retired=$(awk '$2 == "instructions" && $3 == "retired" { print $1 }' "$measured")
echo "— wax1 retired ${retired:-no} instructions compiling the seed's source"
grep -E '^[a-z ]+: [0-9]+$|^stage costs:' "$measured" | sed 's/^/— /'
within="wax1 compiles the seed's source within $((SELF_COMPILE_OPERATORS / 1000000000)) G operators and $SLOWER_PERCENT%"
counted=$("$tree/scripts/fuel.sh" "$(dirname "$wax1")":seed 2>&1)
operators=$(sed -n 's/^\(.*[^0-9.]\)*\([0-9.]*\) G operators$/\2/p' <<<"$counted" | awk '{ printf "%.0f", $1 * 1000000000 }')
if [ -z "$operators" ] && [ "$(uname)" != Darwin ]; then echo "$SKIPPED no operators counted on this machine: $within"; else
check "$within" "$([ -n "$operators" ] && [ $((operators * 100)) -le $((SELF_COMPILE_OPERATORS * (100 + SLOWER_PERCENT))) ] && echo within || echo "${operators:-$counted}")" "within"
echo "— wax1 ran ${operators:-no} operators compiling the seed's source"
fi
exit $((failures > 0))
