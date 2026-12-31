#!/usr/bin/env bash
# The shipped `wax verify` itself (notes/language-proof.md): each function of its emitted module is what the function's forms
# compile to, checked by Lean's kernel for all of them.
# one at a time: lean
# seconds: 7200
proof=tool_proof
source "$(dirname "$0")/lean_modules.sh"
LEAN_JOBS=2 READ_AT_ONCE=8  # two of the eight at a time: what one holds grows with each part it reads
wasm_needed
forms_module ../../prove/verify terms_forms
shipped_read 384 || check "the shipped tool's module and forms" "missing" "read"
large=(terms_forms) alone=(terms_forms)  # the tool's forms take 6 GB; the parts are read beside each other
cp "$language"/tool/tool_read.lean "$modules/"
shared_modules
modules_built
check "Lean takes every module about the tool, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "each function of the shipped wax verify that is read is what its forms compile to" "$(theorems_said tool_read)" "shipped_compiles rests on Classical.choice, Quot.sound, propext"
unread=$(/usr/bin/grep "^  not " "$modules/shipped_code.said")
echo "$unread"  # which these are
check "all but a few of its functions are read" "$(($(/usr/bin/grep -c . <<<"$unread") <= 20))" "1"
exit "$failures"
