#!/bin/bash
# reads_part.sh <name> <git file pattern>...: the wax files of these patterns read by this tree's compiler and by the one
# of the commit it starts from; ✗ for a file that reads differently or ran out of time, ✓ for the count of the others
name=$1; shift
here=$(cd "$(dirname "$0")/../.." && pwd); out="$here/data/reads_$name"; mkdir -p "$out"
# store_of <tree>: the folder of the compiler built from that tree; inside a test run the wax under test leads PATH and
# would answer for every tree, so the folders of PATH holding a built compiler (wax1.wasm beside them) are left out
store_of() {
	local folder path=
	while IFS= read -r folder; do [ -f "$(dirname "$folder")/wax1.wasm" ] || path="$path${path:+:}$folder"; done < <(tr ':' '\n' <<<"$PATH")
	(cd "$1" && PATH=$path bash -c 'source test/wax/compile.sh >/dev/null 2>&1; dirname "$(dirname "$wax")"')
}
git -C "$here" fetch -q origin main
base=$(git -C "$here" merge-base HEAD FETCH_HEAD)
[ -e "$out/base/wax" ] || git -C "$here" worktree add -q --detach "$out/base" "$base" || { echo "✗ no tree of $base"; exit 1; }
new=$(store_of "$here"); old=$(store_of "$out/base")
[ -x "$new/bin/wax" ] && [ -x "$old/bin/wax" ] && [ "$new" != "$old" ] || { echo "✗ two compilers build: new $new, old $old"; exit 1; }
git -C "$here" ls-files -- "$@" | sed "s|^|$here/|" >"$out/list.txt"
printf 'f(a: int) := {\n\tx =\n\t\ta + 1\n\tx\n}\nprint(f(2))\n' >"$out/planted.wax"
echo "$out/planted.wax" >>"$out/list.txt"
bash "$here/test/wax/reads_compared.sh" "$out/list.txt" "$new" "$old" "$out/modules" >"$out/said.txt"
grep -q "^DIFFERS $out/planted.wax" "$out/said.txt" && echo "✓ $name: the planted difference is found" || echo "✗ $name: the planted difference is not found"
grep -v "planted.wax" "$out/said.txt" | grep -E '^(DIFFERS|late)' | sed "s|$here/||g; s/^/✗ /"
echo "✓ $name: of $(($(wc -l <"$out/list.txt") - 1)) files $(grep -c '^same /' "$out/said.txt") one module, $(grep -c '^same error' "$out/said.txt") one error, $(grep -v planted "$out/said.txt" | grep -c '^DIFFERS') differ, $(grep -c '^late' "$out/said.txt") late"
