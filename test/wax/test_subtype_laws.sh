#!/usr/bin/env bash
# A call whose argument must meet a subtype's condition runs without that test when a law the used module proved has
# the condition as its conclusion (wiki/subtype.md): `wax build --wasm` carries each law it proved as a theorem, and an
# app built with --certificates proves its conditions by them (wiki/cli.md).
source "$(dirname "$0")/compile.sh"
wax=$(tools_built) || exit 1

# the library with its law, a program of its own for certify.sh --check; the plain library is the same without the law
library_with_law="$(dirname "$0")/subtype_laws_lib.wax"
program='use "lib.wasm"
f(k: int) as int := positive(bump(k))
print f(7)'

mkdir -p "$stage/plain" "$stage/proved"
grep -v '^law ' "$library_with_law" >"$stage/plain/lib.wax"
cp "$library_with_law" "$stage/proved/lib.wax"
for kind in plain proved; do
	(cd "$stage/$kind" && "$wax" build --wasm --certificates lib.wax >/dev/null 2>&1) || { echo "the $kind library did not build"; exit 1; }
	printf '%s\n' "$program" >"$stage/$kind/app.wax"
	# the proving build's module of the program, app.mod.wasm, and the program compiled to run, app.ran.wasm
	(cd "$stage/$kind" && "$wax" build --wasm --certificates app.wax >/dev/null 2>&1)
	$wax "$compiler" "$stage/$kind/app.wax" "$stage/$kind/app.ran.wasm" >/dev/null 2>&1
done
check "a call proved by the module's law runs" "$($wax "$stage/proved/app.ran.wasm" 2>&1)" "50"
check "a call without a proved law runs" "$($wax "$stage/plain/app.ran.wasm" 2>&1)" "50"
# the condition a module's call tests as it runs, named in it once
tests_carried() { grep -ao "it > 0, wanted at" "$stage/$1/app.mod.wasm" | wc -l | tr -d " "; }
check "the proved call carries no test" "$(tests_carried plain) $(tests_carried proved)" "1 0"
exit $((failures > 0))
