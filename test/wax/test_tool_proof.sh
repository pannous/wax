#!/usr/bin/env bash
# The shipped `wax verify` itself (notes/language-proof.md): each function of its emitted module is what the function's forms
# compile to, checked by Lean's kernel for all of them.
# one at a time: lean
# seconds: 18000
proof=tool_proof
source "$(dirname "$0")/lean_modules.sh"
READ_AT_ONCE=8  # what one of them holds grows with each part it reads
wasm_needed
forms_module ../../prove/verify terms_forms
shipped_read 384 || check "the shipped tool's module and forms" "missing" "read"
large+=(terms_forms) alone=("${large[@]}")  # the tool's forms and each reader of parts take about 6 GB
cp "$language"/tool/tool_read.lean "$modules/"
shared_modules
modules_built
check "Lean takes every module about the tool, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "each function of the shipped wax verify that is read is what its forms compile to" "$(theorems_said tool_read)" "shipped_compiles rests on Classical.choice, Quot.sound, propext"
unread=$(/usr/bin/grep "^  not " "$modules/shipped_code.said")
echo "$unread"  # which these are
/usr/bin/grep "in neither half:\|: itself$" "$modules/shipped_code.said" | cut -c1-160  # how many the theorem leaves out, and by which
check "all but a few of its functions are read" "$(($(/usr/bin/grep -c . <<<"$unread") <= 20))" "1"
exit "$failures"
