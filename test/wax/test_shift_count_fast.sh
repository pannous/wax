#!/usr/bin/env bash
# the shifts of test/test_shift_count.wax built as `wax fast` builds a program, every int a 64-bit word (wiki/fast.md)
source "$(dirname "$0")/compile.sh"
$wax "$compiler" --fast "$tree/test/test_shift_count.wax" "$stage/shift_count.wasm" && $wax "$stage/shift_count.wasm"
