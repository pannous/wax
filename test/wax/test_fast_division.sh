#!/usr/bin/env bash
# division by zero in fast code beyond what a program can say of itself (wiki/fast.md, test/test_fast_division.wax): a
# whole quotient by zero stops the program, which try cannot catch, and a `wax fast` build has it with no use written
source "$(dirname "$0")/compile.sh"
source "$(dirname "$0")/../native/checks.sh"
# ran <compiler option or nothing> <program>: what the program prints, or why the machine stopped it
ran() {
	printf '%s\n' "$2" >"$stage/dividing.wax"
	$wax "$compiler" $1 "$stage/dividing.wax" "$stage/dividing.wasm" && $wax "$stage/dividing.wasm" 2>&1 | grep -oE 'integer (divide by zero|overflow)|^[^ ]+ ?[^ ]*$' | tail -1
}
for division in '÷' '%' rem; do
	check "7 $division 0 in a file that uses fast stops the program, past try" "$(ran "" "use fast
zero = 0
print(\"\${try 7 $division zero else 9}\")")" "integer divide by zero"
	check "so it does in a fast build with no use" "$(ran --fast "zero = 0
print(\"\${try 7 $division zero else 9}\")")" "integer divide by zero"
	check "and in other code try catches it" "$(ran "" "zero = 0
print(\"\${try 7 $division zero else 9}\")")" 9
done
check "an int over zero is ∞ or NaN in a fast build" "$(ran --fast 'zero = 0
print("${7 / zero} ${0 / zero}")')" "∞ NaN"
check "a root of an int is a float in a fast build" "$(ran --fast 'print("${√2} ${√16}")')" "1.4142135623730951 4"
# one program run in both build modes in turn: the module it uses, kept from one run, is never taken by the other's
printf 'halved(n: int, by: int) as text := try "${n / by}" catch (e: text) { e }\n' >"$stage/halving.wax"
printf 'use halving\nprint(halved(7, 0))\n' >"$stage/halves.wax"
check "a module used by a normal, a fast and a normal run divides as each run's mode says" \
	"$(for mode in debug fast debug; do $wax $mode "$stage/halves.wax" 2>&1 | tail -1; done | paste -sd, -)" "divide by zero,∞,divide by zero"
exit $((failures > 0))
