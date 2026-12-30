#!/usr/bin/env bash
# probes/page_trial.sh <scratch folder> <page folder> <program>…: the programs counted with the scratch compiler and the
# page's library, first from its sources, then against its modules compiled ready
scratch=$1 page=$2; shift 2
cp "$scratch"/compiler/{wax1.wasm,warm.packed,types.wasm} "$page/compiler/"
mkdir -p "$page/sources"
for program in "$@"; do
	name=$(basename "$program" .wax)
	wax "$page/compiler/wax1.wasm" --stage-costs "$program" "$page/sources/$name.wasm" >"$page/sources/$name.costs" 2>&1
	echo "from source $name: exit $?, $(stat -f %z "$page/sources/$name.wasm")"; head -14 "$page/sources/$name.costs"
done
bash "$(dirname "$0")/ready_modules.sh" "$page/compiler" lib/wgsl.wax "$@"
