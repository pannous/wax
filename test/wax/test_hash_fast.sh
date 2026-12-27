#!/usr/bin/env bash
# the hashes of test/test_hash.wax built as `wax fast` builds a program, every int a 64-bit word (wiki/fast.md)
source "$(dirname "$0")/compile.sh"
$wax "$compiler" --fast "$tree/test/test_hash.wax" "$stage/hash.wasm" && $wax "$stage/hash.wasm"
