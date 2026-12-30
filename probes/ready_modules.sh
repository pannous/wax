#!/usr/bin/env bash
# probes/ready_modules.sh <compiler folder> <root module> <program>…: every module the root one uses compiled in that
# folder's lib, dependencies first, its source then moved away so a use finds the compiled one, and each program counted
folder=$(cd "$1" && pwd -P); root=$2; shift 2
kept=$folder/../kept; seen=" "
found() { local p=${1//.//} c; for c in lib/$p.wax $p.wax lib/*/$p.wax; do [ -f "$folder/$c" ] && { echo "$c"; return; }; done; }
walked() {
	local file=$1 used
	case "$seen" in *" $file "*) return;; esac
	seen="$seen$file "
	for used in $(grep -hE '^use [a-z]' "$folder/$file" | sed -E 's/#.*//; s/^use //; s/,/ /g'); do
		used=$(found "$used"); [ -z "$used" ] || walked "$used"
	done
	order+=("$file")
}
order=(); walked "$root"; printf '%s\n' "${order[@]}" >"$kept/order.txt"
for file in "${order[@]}"; do
	if wax "$folder/wax1.wasm" "$folder/$file" "$folder/${file%.wax}.wasm" >"$kept/said.txt" 2>&1; then
		mkdir -p "$kept/$(dirname "$file")" && mv "$folder/$file" "$kept/$file"; echo "ready $file $(stat -f %z "$folder/${file%.wax}.wasm")"
	else echo "FAILS $file: $(head -c 400 "$kept/said.txt")"; rm -f "$folder/${file%.wax}.wasm"; fi
done
for program in "$@"; do
	name=$(basename "$program" .wax)
	wax "$folder/wax1.wasm" --stage-costs "$program" "$kept/$name.wasm" >"$kept/$name.costs" 2>&1
	echo "$name: exit $?, $(stat -f %z "$kept/$name.wasm")"; head -14 "$kept/$name.costs"
done
