#!/usr/bin/env bash
# probes/ledger.sh <compiler folder> <ledger folder> <program>…: the instrumented compiler built, then what typing each
# module's functions costs, those of fixed types and generic ones apart
store=$1 ledger=$2; shift 2
wax --heap-mb 4095 "$store/wax1.wasm" "$ledger/tree/wax/compiler.wax" "$ledger/compiler/wax1.wasm" || exit 1
for program in "$@"; do
	name=$(basename "$program" .wax)
	wax "$ledger/compiler/wax1.wasm" --stage-costs "$program" "$ledger/$name.wasm" >"$ledger/$name.costs" 2>&1
	echo "$name: exit $?"
done
