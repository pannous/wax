#!/usr/bin/env bash
# The theorems about wax's own source (notes/language-proof.md): `wax verify --lean` exports the functions a program of
# wax/proofs/language names, and Lean checks the theorems beside it about those exported definitions.
source "$(dirname "$0")/compile.sh"
language="$tree/wax/proofs/language"
command -v lean >/dev/null || { skipped "the theorems about wax's own source" "no lean on PATH"; exit "$failures"; }
wax=$(tools_built) || exit 1
folder="$data/language_proof.$$"
mkdir -p "$folder"

# the program's own forms, as the emitter takes them, written as Lean's Program (wax/proofs/language/forms_exported.wax)
forms_exported() {
	local seed_folder="$(dirname "$wax")/wax-seed"
	[ -f "$folder/forms_exported.wasm" ] || (cd "$seed_folder" && "$wax" --heap-mb 4096 wax.wasm "$language/forms_exported.wax" "$folder/forms_exported.wasm") >&2 || return 1
	"$wax" --heap-mb 4096 "$folder/forms_exported.wasm" "$tree/wax/" "$language/$1.wax"
}
# what Lean says of the theorems of this name about this program's export, read after the other files given: each theorem and the axioms it rests on, or its errors
theorems_said() {
	local export="$folder/$1.export.lean" checked="$folder/$1.lean"
	"$wax" verify --lean "$export" "$language/$1.wax" >"$folder/$1.said" 2>&1 || { cat "$folder/$1.said"; return; }
	{ echo 'import Lean'; cat "$export" "$language/names.lean" "${@:2}" "$language/$1.lean"; } >"$checked"
	lean "$checked" 2>&1
}

check "the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels" "$(theorems_said levels)" \
"isZero_sound rests on propext
neverZero_sound rests on Quot.sound, propext
simplified_value rests on Quot.sound, propext
imaxLevel_value rests on Quot.sound, propext
lastStep_sound rests on + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> int, propext, λ (fn λ<LevelPart>, LevelPart) -> bool
levelAtMost_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> int, level_at_most (Level, Level) -> bool, propext, λ (fn λ<LevelPart>, LevelPart) -> bool
levelsEqual_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> int, level_at_most (Level, Level) -> bool, propext, λ (fn λ<LevelPart>, LevelPart) -> bool"
# Source: wiki/certificate.md (`--again`), wiki/proof.md "A second opinion"
check "a Lean file proves the types library's laws itself, none taken from its certificates" "$(/usr/bin/grep -ac '·certified' "$folder/levels.export.lean")" "0"
forms_exported factorial >"$folder/factorial.forms.lean" || exit 1
check "the forms the compiler makes of factorial run to the kernel's own factorial, for every int" "$(theorems_said factorial "$language/integers.lean" "$language/forms.lean" "$folder/factorial.forms.lean")" \
"factorial_runs rests on Classical.choice, Quot.sound, propext"
check "where the guards of an int row hold, the machine's words give the exact int" "$({ echo 'import Lean'; cat "$language/names.lean" "$language/words.lean"; } >"$folder/words.lean"; lean "$folder/words.lean" 2>&1)" \
"factors_size rests on Classical.choice, Quot.sound, propext
sum_exact rests on Quot.sound, propext
difference_exact rests on Quot.sound, propext
product_exact rests on Classical.choice, Quot.sound, propext
quotient_exact rests on Classical.choice, Quot.sound, propext
remainder_exact rests on Classical.choice, Quot.sound, propext
below_exact rests on nothing
at_most_exact rests on nothing"

# a folder's modules compiled for the ones after them to import: <folder> <LEAN_PATH> <module>...; what Lean says of them
lean_modules() {
	local module
	for module in "${@:3}"; do (cd "$1" && LEAN_PATH="$2" lean -R . -o "$module.olean" "$module.lean" 2>&1); done
}
forms_exported terms >"$folder/terms.forms.lean" || exit 1
mkdir -p "$folder/kernel"
cp "$language"/kernel/*.lean "$language/forms.lean" "$language/forms_meet.lean" "$folder/kernel/"
{ echo 'import Lean'; cat "$language/names.lean"; } >"$folder/kernel/names.lean"
{ echo 'import forms'; cat "$folder/terms.forms.lean"; } >"$folder/kernel/terms_forms.lean"
check "the compiled kernel puts values into a term, takes names out of it and compares terms as the calculus says" \
"$(lean_modules "$folder/kernel" . forms forms_meet names terms_forms named trees placed loops lists every compared same)" \
"placed_all_is rests on Classical.choice, Quot.sound, propext
bound_from_is rests on Classical.choice, Quot.sound, propext
same_is rests on Classical.choice, Quot.sound, propext"

# The emitted wasm: its semantics is WasmPi's (notes/language-proof.md "What is reused"), built beside this tree's data
wasmpi="$tree/data/lean/wasmpi/.lake/build/lib/lean"
[ -f "$wasmpi/WasmPi/Execution/Modules.olean" ] || { skipped "the theorems about the emitted wasm" "no built WasmPi at $wasmpi"; exit "$failures"; }
lean_module() { lean_modules "$folder/wasm" "$wasmpi:." "$@"; }
mkdir -p "$folder/wasm"
cp "$language"/wasm/*.lean "$language/forms.lean" "$folder/wasm/"
cp "$folder/words.lean" "$folder/wasm/words.lean"
# a program's own module read beside its forms: <program> <Lean file>..., the files put between the two; what Lean says of it
module_read() {
	local name=$1; shift
	{ echo 'import forms'; cat "$folder/$name.forms.lean"; } >"$folder/wasm/${name}_forms.lean"
	{ printf 'import %s\n' decoded "${name}_forms"; [ $# = 0 ] || cat "$@"; cat "$language/wasm/$name.lean"; } >"$folder/wasm/$name.lean"
	cp "$language/$name.wax" "$folder/wasm/"
	(cd "$folder/wasm" && "$wax" build --wasm "$name.wax") >"$folder/$name.built" 2>&1 || { cat "$folder/$name.built"; return; }
	lean_module "${name}_forms"
	lean_module "$name" >"$folder/$name.checked"
	/usr/bin/grep "rests on\|error" "$folder/$name.checked"
}
# the functions of the module just read whose code is what their forms compile to
compiled_functions() { /usr/bin/grep "^  .*(" "$folder/$1.checked" | /usr/bin/grep -v "^  not "; }

lean_module runs within instructions straight forms words guards calls rows compiled >"$folder/modules.said"
check "a finished call of code that stands for forms ends as the forms mean: a value, a raise or a trap" "$(lean_module sound)" \
"compiled_right rests on Classical.choice, Quot.sound, propext"
check "code that the checker accepts stands for its forms" "$(lean_module checks)" \
"compiles_carries rests on Classical.choice, Quot.sound, propext"
lean_module decoded
check "a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int" \
"$(module_read factorial "$folder/factorial.export.lean" "$language/integers.lean" "$language/factorial.lean")" \
"factorial_runs rests on Classical.choice, Quot.sound, propext
factorial_compiles rests on propext
factorial_in_wasm rests on Classical.choice, Quot.sound, propext"
check "the emitted wasm of these functions, the library's own among them, is what their forms compile to" "$(compiled_functions factorial)" \
"  -(int) → int
  abs(int) → int
  ÷(int, int) → int
  %(int, int) → int
  euclidean(int, int, int, int, int) → int
  !=(bool, bool) → bool
  not(bool) → bool
  ==(bool, bool) → bool
  position_of_index(int) → int
  min(int, int) → int
  max(int, int) → int
  factorial(int) → int
  greatest(int, int) → int"
forms_exported loops >"$folder/loops.forms.lean" || exit 1
check "loops, break, continue, early returns, raises and % are compiled to what their forms mean" "$(module_read loops; compiled_functions loops | tail -4)" \
"loops_compile rests on propext
  summed(int) → int
  first_square_above(int) → int
  power(int, int) → int
  greatest_divisor(int, int) → int"
exit "$failures"
