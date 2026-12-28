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
exit $((failures > 0))
