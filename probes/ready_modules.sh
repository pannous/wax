#!/usr/bin/env bash
# probes/ready_modules.sh <compiler folder> <root module> <program>…: every module the root one uses compiled beside its
# source in that folder's lib, dependencies first, and each program counted from the sources, then with the modules
export LC_ALL=C
folder=$(cd "$1" && pwd -P); root=$2; shift 2
kept=$folder/../kept; mkdir -p "$kept"; seen=" "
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
counted() {
	local program name way=$1; shift
	for program in "$@"; do
		name=$(basename "$program" .wax)
		wax "$folder/wax1.wasm" --stage-costs "$program" "$kept/$name.$way.wasm" >"$kept/$name.$way.costs" 2>&1
		echo "$way $name: exit $?, $(stat -f %z "$kept/$name.$way.wasm") bytes, $(awk '/^[a-z ]+: [0-9]+$/ { sum += $NF } END { printf "%.2f G", sum / 1e9 }' "$kept/$name.$way.costs")"
		head -14 "$kept/$name.$way.costs" | cut -c1-300
	done
}
order=(); walked "$root"; printf '%s\n' "${order[@]}" >"$kept/order.txt"
for file in "${order[@]}"; do rm -f "$folder/${file%.wax}.wasm"; done
counted source "$@"
for file in "${order[@]}"; do
	if wax "$folder/wax1.wasm" --ready "$folder/$file" "$folder/${file%.wax}.wasm" >"$kept/said.txt" 2>&1; then echo "ready $file $(stat -f %z "$folder/${file%.wax}.wasm")"
	else echo "FAILS $file: $(head -c 400 "$kept/said.txt")"; rm -f "$folder/${file%.wax}.wasm"; fi
done
counted ready "$@"
