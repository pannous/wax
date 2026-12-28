#!/usr/bin/env bash
# `wax verify app.wax app.wasm` builds the program it checked (wiki/cli.md): it runs as the program does.
source "$(dirname "$0")/compile.sh"
wax=$(tools_built) || exit 1

cat >"$stage/app.wax" <<'E2'
twice(f: (int) -> int, y: int) as int := f(f(y))
added(n: int) as int := {
	one = (k: int) => n + k
	told = (y: int) => one(1) + y
	twice(told, 3)
}
print added(2)
E2
(cd "$stage" && "$wax" verify app.wax app.wasm >verified.txt 2>&1)
check "a function value that calls another local function runs in the verified build" "$("$wax" "$stage/app.wasm" 2>&1)" "9"
# a law of a built module that its search proved from an axiom: what rests on the law rests on the axiom (wiki/proof.md)
cubes='(a: int, b: int, c: int): a * a * a + b * b * b + c * c * c != 114'
printf '%s\n' "axiom cubes$cubes" "law searched$cubes" >"$stage/cubes.wax"
printf '%s\n' 'use "cubes.wasm"' "law again$cubes" >"$stage/again.wax"
told=$(cd "$stage" && "$wax" verify cubes.wax cubes.wasm >cubes.txt 2>&1; "$wax" verify again.wax 2>&1 | grep '^again:')
check "a law resting on a built module's law names the axiom under it" "$told" "again: Proved, rests on cubes"
# and a program asking for the axioms of a used file's law, axiom or theorem is told them, from source and from a module
printf '%s\n' "theorem written$cubes := cubes(a, b, c)" >>"$stage/cubes.wax"
asked() { printf '%s\n' "use \"$1\"" 'axioms of cubes' 'axioms of searched' 'axioms of written' >"$stage/asked.wax"; (cd "$stage" && echo $("$wax" verify asked.wax 2>&1 | grep '^\[\|^axioms of')); }
check "wax verify says the axioms of a used file's laws" "$(asked cubes.wax)" "[cubes] [cubes] [cubes]"
check "wax verify says the axioms of a built module's laws" "$(cd "$stage" && "$wax" verify cubes.wax cubes.wasm >cubes.txt 2>&1; asked cubes.wasm)" "[cubes] [cubes] [cubes]"
exit $((failures > 0))
