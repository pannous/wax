#!/usr/bin/env bash
# The shipped `wax verify` itself (notes/language-proof.md): each function of its emitted module is what the function's forms
# compile to, checked by Lean's kernel for all of them.
# one at a time: lean
# seconds: 7200
proof=tool_proof
source "$(dirname "$0")/lean_modules.sh"
LEAN_JOBS=2 READ_AT_ONCE=2  # each part takes 4 GB
wasm_needed
forms_module ../../prove/verify terms_forms
shipped_read 384 || check "the shipped tool's module and forms" "missing" "read"
large=(terms_forms library_loaded tool_whole tool_loaded tool_joined tool_home tool_store) alone=(terms_forms)  # the tool's forms take 6 GB; the parts are read beside each other
cp "$language"/wasm/{tool_read,tool_store}.lean "$modules/"
(cd "$modules" && cp types-*.wasm library.wasm)  # the name its theorems read it by
shared_modules
modules_built
check "Lean takes every module about the tool, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "each function of the shipped wax verify that is read is what its forms compile to" "$(theorems_said tool_read)" "shipped_compiles rests on Classical.choice, Quot.sound, propext"
check "the library and then the tool are loaded, each start run to its end" "$(theorems_said library_loaded tool_loaded | /usr/bin/grep "_left_is ")" "library_left_is rests on Classical.choice, Quot.sound, propext
tool_left_is rests on Classical.choice, Quot.sound, propext"
check "both loaded are one module in one store" "$(theorems_said tool_home tool_store)" "tool_joins rests on Classical.choice, Quot.sound, propext
tool_stored rests on Classical.choice, Quot.sound, propext"
unread=$(/usr/bin/grep "^  not " "$modules/shipped_code.said")
echo "$unread"  # which these are
check "all but a few of its functions are read" "$(($(/usr/bin/grep -c . <<<"$unread") <= 20))" "1"
exit "$failures"
