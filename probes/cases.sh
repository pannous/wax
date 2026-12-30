#!/usr/bin/env bash
# probes/cases.sh <compiler folder> <folder>: what each program p_*.wax there prints from its modules' sources, with every
# module compiled beside its source, with the first alone, and after an empty line joined the first one's source
export LC_ALL=C
compiler=$(cd "$1" && pwd -P)/wax1.wasm; cd "$2" || exit 1
libs=$(ls *.wax | grep -v '^[a-z]_\|^img\|^w[0-9]'); first=
said() { local out; out=$(wax "$compiler" "p_$1.wax" "p_$1.wasm" 2>&1 && wax --seconds 20 "p_$1.wasm" 2>&1); echo "$1 $2: $(echo "$out" | cut -c1-260 | tr '\n' '|')"; }
unready() { local lib; for lib in $libs; do rm -f "${lib%.wax}.wasm"; done; }
for program in p_*.wax; do
	name=${program#p_}; name=${name%.wax}
	used=$(sed -nE 's/^use "(.*)\.wax"/\1/p' "$program"); first=$(echo "$used" | head -1)
	unready; said "$name" source
	for lib in $libs; do wax "$compiler" --ready "$lib" "${lib%.wax}.wasm" 2>&1 | head -2; done
	said "$name" ready
	cp "$first.wax" "$first.kept"; echo >>"$first.wax"; said "$name" edited; mv "$first.kept" "$first.wax"
	unready; wax "$compiler" --ready "$first.wax" "$first.wasm"; said "$name" mixed
done
unready
