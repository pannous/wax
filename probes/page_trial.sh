#!/usr/bin/env bash
# probes/page_trial.sh <scratch folder> <page folder> <program>…: the programs counted with the scratch compiler and the
# page's library
cp "$1"/compiler/{wax1.wasm,warm.packed,types.wasm} "$2/compiler/"
bash "$(dirname "$0")/ready_modules.sh" "$2/compiler" lib/wgsl.wax "${@:3}"
