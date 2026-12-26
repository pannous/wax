#!/bin/bash
# the samples main's compiler compiles and this branch's does not: one ✗ line each (only on a land-cloud branch)
here=$(cd "$(dirname "$0")/../.." && pwd); out="$here/data/samples_lost"; mkdir -p "$out"
# store_of <tree>: the folder of the compiler built from that tree; inside a test run the wax under test leads PATH and
# would answer for every tree, so the folders of PATH holding a built compiler (wax1.wasm beside them) are left out
store_of() {
	local folder path=
	while IFS= read -r folder; do [ -f "$(dirname "$folder")/wax1.wasm" ] || path="$path${path:+:}$folder"; done < <(tr ':' '\n' <<<"$PATH")
	(cd "$1" && PATH=$path bash -c 'source test/wax/compile.sh >/dev/null 2>&1; dirname "$(dirname "$wax")"')
}
git -C "$here" fetch -q origin main
[ -e "$out/main/wax" ] || git -C "$here" worktree add -q --detach "$out/main" FETCH_HEAD
mkdir -p "$out/samples"; cp -R "$here/samples/." "$out/samples/"
new=$(store_of "$here"); old=$(store_of "$out/main")
[ -x "$new/bin/wax" ] && [ -x "$old/bin/wax" ] && [ "$new" != "$old" ] || { echo "✗ two compilers build: new $new, old $old"; exit 1; }
compiles() { (cd "$(dirname "$2")" && timeout 240 "$1/bin/wax" "$1/wax1.wasm" "$(basename "$2")" "$3" 2>&1); }
one() { local wasm said; wasm=$(mktemp); said=$(compiles "$2" "$1" "$wasm") && { echo "kept $1"; return; }
	if compiles "$3" "$1" "$wasm" >/dev/null; then echo "✗ sample $1: $(echo "$said" | grep -v '^hint' | tail -1 | cut -c1-220)"; else echo "red on both $1"; fi; }
export -f compiles one
find "$out/samples" -name '*.wax' | sort | xargs -P 2 -I{} bash -c 'one "$@"' _ {} "$new" "$old" >"$out/said.txt"
grep -E '^(✗|red)' "$out/said.txt"
echo "✓ $(grep -c '^kept' "$out/said.txt") samples compile, $(grep -c '^red' "$out/said.txt") red with both, $(grep -c '^✗' "$out/said.txt") lost"
