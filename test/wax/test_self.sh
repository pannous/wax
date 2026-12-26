#!/usr/bin/env bash
# The self-build: the compiler wax makes of itself compiles programs, is a fixed point, and is as fast as main.
# Each of wax's own files is checked by that build, which refuses a file using a word of a file it does not use.
# Source: warp-lead's self-build plan, 2026-11-18. Run it with bash test/wax/test_self.sh; its modules run on the native wax on PATH
source "$(dirname "$0")/compile.sh"
root="$(cd -P "$(dirname "$0")/../.." && pwd -P)"
# the instructions wax1 may retire compiling the seed's source, and how many percent more a change may take: lower the
# ceiling when a landing measures less, raise it only with the user's OK
SELF_COMPILE_INSTRUCTIONS=610000000000
SLOWER_PERCENT=1
# the machine's load from which the count is only printed: a busy machine adds up to 6.5% to it, so the ceiling is
# compared on a quiet machine, at night, and a count read under load gates and blames nothing
BUSY_LOAD=2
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
# wax1 compiling the seed's source once, measured by the system's time, each stage's cost beside it (wax/core/stage.wax
# costed), in any job slot: a measure holds up no other run
measured="$stage/self/measured.txt"
self_compiled() {
	local source
	wax1_built && source=$(seed_source) || return
	"$tree/scripts/job-slot.sh" /usr/bin/time $TIME_OPTIONS $wax "${WAX_COMPILE_HEAP[@]}" "$wax1" "$source" "$stage/self/compiled.wasm" --stage-costs >"$stage/self/compiled.txt" 2>"$measured" || { cat "$stage/self/compiled.txt" "$measured"; return 1; }
}
# compared <check> <got> <expected> <measure>: a measure is compared where the machine is quiet, off the Mac always; read
# under load on the Mac it is a skipped line, neither green nor red
compared() {
	local load=$(uptime | sed 's/.*load averages*: *//; s/[.,].*//')
	[ "$(uname)" != Darwin ] || [ "$load" -lt $BUSY_LOAD ] && check "$1" "$2" "$3" || echo "$SKIPPED busy (load $load): $4, not compared with the ceiling"
}
failed=$(self_compiled) || { check "wax1 compiles the seed's source" "$failed" "compiled"; exit 1; }
# the instructions it retires, at most the ceiling and the slack (a machine whose time counts none says so), the count and each
# stage's share beside the check, so a landing reads its speed off this run and a rise names its stage
retired=$(awk '$2 == "instructions" && $3 == "retired" { print $1 }' "$measured")
echo "— wax1 retired ${retired:-no} instructions compiling the seed's source"
grep -E '^[a-z ]+: [0-9]+$|^stage costs:' "$measured" | sed 's/^/— /'
within="wax1 compiles the seed's source within $((SELF_COMPILE_INSTRUCTIONS / 1000000000)) G instructions and $SLOWER_PERCENT%"
if [ -z "$retired" ]; then echo "$SKIPPED this machine's time counts no instructions: $within"; else
compared "$within" "$([ $((retired * 100)) -le $((SELF_COMPILE_INSTRUCTIONS * (100 + SLOWER_PERCENT))) ] && echo within || echo "$retired instructions")" "within" "$((retired / 1000000000)) G"
fi
exit $((failures > 0))
