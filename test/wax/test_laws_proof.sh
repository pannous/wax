#!/usr/bin/env bash
# What the kernel proves of a program's functions, said of their runs and of their emitted wasm (notes/language-proof.md
# "Both ways at once"): the definitions and laws `wax verify --lean` writes beside the forms the emitter takes.
# one at a time: lean
# seconds: 1800
proof=laws_proof
source "$(dirname "$0")/lean_modules.sh"
LEAN_JOBS=2
large=(checks sound laws_in_wasm)

forms_module laws terms_forms
meanings_asked laws terms_forms
functions_exported laws
{ echo 'import names'; cat "$folder/laws.export.lean"; } >"$modules/laws_export.lean"
{ echo 'import laws_export'; cat "$language/integers.lean"; } >"$modules/integers.lean"
cp "$language"/laws/*.lean "$modules/"
if [ "$wasm_checked" ]; then module_emitted laws; else rm "$modules/laws_in_wasm.lean"; fi
shared_modules
modules_built
check "Lean takes every module, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "no function but makers of texts and messages comes to an operation without a meaning, of whose runs a theorem would say nothing" "$(without_meaning laws)" ""
check "each run that ends gives the value of the kernel's own function, so a proven law holds of any two runs" "$(theorems_said laws)" \
"mirrored_back rests on Classical.choice, Quot.sound, propext"
wasm_needed
check "so do the finished calls of the emitted wasm: mirrored twice, a tree is the one it was" "$(theorems_said laws_in_wasm)" \
"Agrees.answers rests on Classical.choice, Quot.sound, propext
laws_compile rests on Classical.choice, Quot.sound, propext
mirrored_back_in_wasm rests on Classical.choice, Quot.sound, propext"
exit "$failures"
