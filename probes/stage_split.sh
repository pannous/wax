#!/usr/bin/env bash
# probes/stage_split.sh <compiler folder> <out folder> [shaped] <program>…: each program's compile split by stage in
# instructions retired (--stage-costs); shaped: the used modules kept shaped, the second compile counted
store=$1 out=$2; shift 2
shaped=(); [ "$1" != shaped ] || { shaped=(--shaped "$out/kept"); shift; }
mkdir -p "$out"
for program in "$@"; do
	name=$(basename "$program" .wax)${shaped:+.shaped}
	[ -z "$shaped" ] || wax "$store/wax1.wasm" "$program" "$out/$name.wasm" "${shaped[@]}" >/dev/null 2>&1
	wax "$store/wax1.wasm" --stage-costs "$program" "$out/$name.wasm" "${shaped[@]}" >"$out/$name.costs" 2>&1
	echo "$name: exit $?, $(stat -f %z "$out/$name.wasm" 2>/dev/null) bytes"
	cat "$out/$name.costs"
done
