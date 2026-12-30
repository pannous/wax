#!/usr/bin/env bash
# The shipped `wax verify` itself (notes/language-proof.md): each function of its emitted module is what the function's forms
# compile to, checked by Lean's kernel for all of them.
# one at a time: lean
# seconds: 7200
proof=tool_proof
source "$(dirname "$0")/lean_modules.sh"
READ_AT_ONCE=3  # each takes 4 GB
wasm_needed
forms_module ../../prove/verify terms_forms
shipped_read 384 || check "the shipped tool's module and forms" "missing" "read"
large=()  # the parts are read beside each other
cp "$language/wasm/tool_read.lean" "$modules/"
shared_modules
modules_built
check "Lean takes every module about the tool, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "each function of the shipped wax verify that is read is what its forms compile to" "$(theorems_said tool_read)" "shipped_compiles rests on Classical.choice, Quot.sound, propext"
/usr/bin/grep "^compiled right" "$modules/shipped_code.said"
unread=$(/usr/bin/grep "^  not " "$modules/shipped_code.said")
check "and at most ten of its functions are not read" "$(($(printf '%s' "$unread" | /usr/bin/grep -c .) <= 10))" "1"
exit "$failures"
