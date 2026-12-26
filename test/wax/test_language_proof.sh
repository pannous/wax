#!/usr/bin/env bash
# The theorems about wax's own source (notes/language-proof.md): `wax verify --lean` exports the functions a program of
# wax/proofs/language names, and Lean checks the theorems beside it about those exported definitions.
source "$(dirname "$0")/compile.sh"
language="$tree/wax/proofs/language"
command -v lean >/dev/null || { skipped "the theorems about wax's own source" "no lean on PATH"; exit "$failures"; }
wax=$(tools_built) || exit 1
folder="$data/language_proof.$$"
mkdir -p "$folder"

# the program's own forms, as the emitter takes them, written as Lean's Program (wax/prove/forms_exported.wax)
forms_exported() {
	local seed_folder="$(dirname "$wax")/wax-seed"
	[ -f "$folder/forms_exported.wasm" ] || (cd "$seed_folder" && "$wax" --heap-mb 4096 wax.wasm "$tree/wax/prove/forms_exported.wax" "$folder/forms_exported.wasm") >&2 || return 1
	"$wax" --heap-mb 4096 "$folder/forms_exported.wasm" "$tree/wax/" "$language/$1.wax"
}
# what Lean says of the theorems of this name about this program's export, read after the other files given: each theorem and the axioms it rests on, or its errors
theorems_said() {
	local export="$folder/$1.export.lean" checked="$folder/$1.lean"
	"$wax" verify --lean "$export" "$language/$1.wax" >"$folder/$1.said" 2>&1 || { cat "$folder/$1.said"; return; }
	{ echo 'import Lean'; cat "$export" "$language/names.lean" "${@:2}" "$language/$1.lean" | sed '/^import /d'; } >"$checked"
	lean "$checked" 2>&1
}

# The Lean modules, one folder of them: the forms, the kernel's own functions, and the emitted wasm, whose semantics is
# WasmPi's (notes/language-proof.md "What is reused"), built beside this tree's data, or in a cloud box's
# toolchain (notes/cloud-toolchain.md)
wasmpi="$tree/data/lean/wasmpi/.lake/build/lib/lean"
[ -d "$wasmpi" ] || wasmpi=/opt/wax-toolchain/wasmpi
modules="$folder/modules"
mkdir -p "$modules"
cp "$language"/kernel/*.lean "$language"/wasm/*.lean "$language"/{host,forms,forms_apart,unset,forms_meet,keys}.lean "$modules/"
{ echo 'import Lean'; cat "$language/names.lean"; } >"$modules/names.lean"
{ echo 'import names'; cat "$language/words.lean"; } >"$modules/words.lean"
# modules compiled for the ones after them to import; what Lean says of them
lean_modules() {
	local module
	for module; do (cd "$modules" && LEAN_PATH="$wasmpi:." lean -R . -o "$module.olean" "$module.lean" 2>&1); done
}
# a program's exported forms as the module <program>_forms
forms_module() {
	forms_exported "$1" >"$folder/$1.forms.lean" || return 1
	{ echo 'import forms'; cat "$folder/$1.forms.lean"; } >"$modules/$1_forms.lean"
	lean_modules "$1_forms"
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
check "the forms the compiler makes of factorial run to the kernel's own factorial, for every int" "$(theorems_said factorial "$language/integers.lean" "$language/host.lean" "$language/forms.lean" "$folder/factorial.forms.lean")" \
"factorial_runs rests on Classical.choice, Quot.sound, propext"
check "where the guards of an int row hold, the machine's words give the exact int" "$(lean_modules names words)" \
"factors_size rests on Classical.choice, Quot.sound, propext
sum_exact rests on Quot.sound, propext
difference_exact rests on Quot.sound, propext
product_exact rests on Classical.choice, Quot.sound, propext
quotient_exact rests on Classical.choice, Quot.sound, propext
remainder_exact rests on Classical.choice, Quot.sound, propext
below_exact rests on nothing
at_most_exact rests on nothing"

lean_modules host forms forms_apart unset forms_meet keys
forms_module terms || exit 1
check "the compiled kernel puts values into a term, takes names out of it and compares terms as the calculus says" \
"$(lean_modules named trees placed ranges lists every compared same)" \
"placed_all_is rests on Classical.choice, Quot.sound, propext
bound_from_is rests on Classical.choice, Quot.sound, propext
same_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel makes, adds, subtracts, multiplies and compares numbers of any size exactly, by the machine's own instructions alone" \
"$(lean_modules limbs sums counts addition maps product comparing sizes)" \
"sum_is rests on Classical.choice, Quot.sound, propext
difference_is rests on Classical.choice, Quot.sound, propext
product_is rests on Classical.choice, Quot.sound, propext
sizes_compared rests on Classical.choice, Quot.sound, propext
magnitude_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel divides numbers of any size exactly, and the big ints add, multiply, divide toward zero and compare as ints do" \
"$(lean_modules dividing quotient bigs keeping folding)" \
"divided_is rests on Classical.choice, Quot.sound, propext
added_is rests on Classical.choice, Quot.sound, propext
multiplied_is rests on Classical.choice, Quot.sound, propext
truncated_is rests on Classical.choice, Quot.sound, propext
order_is rests on Classical.choice, Quot.sound, propext
big_is rests on Classical.choice, Quot.sound, propext
folded rests on Classical.choice, Quot.sound, propext
found rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel keeps each int past the small ones once, at a place that stands for it" \
"$(lean_modules kept hashing handles)" \
"small_int_is rests on Classical.choice, Quot.sound, propext
small_size_is rests on Classical.choice, Quot.sound, propext
hash_is rests on Classical.choice, Quot.sound, propext
int_of_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel's functions for ints past the machine's words add, multiply, divide and compare as ints" "$(lean_modules carried)" \
"carried_sum_is rests on Classical.choice, Quot.sound, propext
carried_difference_is rests on Classical.choice, Quot.sound, propext
carried_product_is rests on Classical.choice, Quot.sound, propext
carried_quotient_is rests on Classical.choice, Quot.sound, propext
carried_remainder_is rests on Classical.choice, Quot.sound, propext
carried_below_is rests on Classical.choice, Quot.sound, propext
carried_not_above_is rests on Classical.choice, Quot.sound, propext
carried_above_is rests on Classical.choice, Quot.sound, propext
carried_not_below_is rests on Classical.choice, Quot.sound, propext"

[ -f "$wasmpi/WasmPi/Execution/Modules.olean" ] || { check "the theorems about the emitted wasm" "NOT CHECKED: no built WasmPi at $wasmpi" "checked"; exit "$failures"; }
# a program's own module read beside its forms: <program> <Lean file>..., the files put between the two; what Lean says of it
module_read() {
	local name=$1; shift
	{ printf 'import %s\n' decoded "${name}_forms"; [ $# = 0 ] || cat "$@"; cat "$language/wasm/$name.lean"; } >"$modules/$name.lean"
	# the kernel files it uses are the ones beside the compiler, so the types module and the program share one copy of them, as in the export
	sed "s|\"\.\./\.\./|\"$(dirname "$wax")/wax-seed/|" "$language/$name.wax" >"$modules/$name.wax"
	(cd "$modules" && "$wax" build --wasm "$name.wax") >"$folder/$name.built" 2>&1 || { cat "$folder/$name.built"; return; }
	lean_modules "$name" >"$folder/$name.checked"
	/usr/bin/grep "rests on\|error" "$folder/$name.checked"
}
# the functions of the module just read whose code is what their forms compile to, each named once; more of them may come, none may go
compiled_functions() { /usr/bin/grep "^  .*(" "$folder/$1.checked" | /usr/bin/grep -v "^  not " | awk '!named[$0]++'; }
check_compiled() { check "$1" "$(compiled_functions "$2" | /usr/bin/grep -Fx "$3")" "$3"; }
# a program read whole: <what it shows> <program> <its theorems, each with its axioms> <functions compiled as their forms mean>
check_read() { check "$1" "$(module_read "$2"; compiled_functions "$2" | /usr/bin/grep -Fx "$4")" "$3"$'\n'"$4"; }

lean_modules hosted >"$folder/modules.said"
check "a host that takes every byte keeps what the proofs ask of one, and a write changes the program's memory only where its count goes" "$(lean_modules a_host)" \
"willing_answers rests on Quot.sound, propext
Language.Host.World.write_keeps rests on Quot.sound, propext"
lean_modules bits runs instructions straight guards arrays calls memory rows standing patterns crossing compiled records spans closures helpers slices texts copying held >>"$folder/modules.said"
check "a finished call of code that stands for forms ends as the forms mean: a value, a raise or a trap" "$(lean_modules sound)" \
"compiled_right rests on Classical.choice, Quot.sound, propext
compiled_whole rests on Classical.choice, Quot.sound, propext"
check "code that the checker accepts stands for its forms" "$(lean_modules checks)" \
"compiles_carries rests on Classical.choice, Quot.sound, propext"
lean_modules decoded layout types starting whole shaping >>"$folder/modules.said"
check "the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them" "$(lean_modules equality runtime equating joining loaded)" \
"comparing_is rests on Classical.choice, Quot.sound, propext
slow_is rests on Classical.choice, Quot.sound, propext
equates rests on Classical.choice, Quot.sound, propext
joins rests on Classical.choice, Quot.sound, propext
named rests on Quot.sound, propext
program_serves rests on Classical.choice, Quot.sound, propext"
check "print passes a text's bytes and a line's end on to the host, all of them or the first ones and the program ends, whatever the host answers" \
"$(lean_modules written printing saying)" \
"prints rests on Classical.choice, Quot.sound, propext
prints_answer rests on Classical.choice, Quot.sound, propext"
lean_modules started halves >>"$folder/modules.said"
forms_module factorial || exit 1
check "a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int" \
"$(module_read factorial "$folder/factorial.export.lean" "$language/integers.lean" "$language/factorial.lean")" \
"factorial_runs rests on Classical.choice, Quot.sound, propext
factorial_compiles rests on propext
factorial_in_wasm rests on Classical.choice, Quot.sound, propext"
check_compiled "the emitted wasm of these functions, the library's own among them, is what their forms compile to" factorial \
"  -(int) → int
  abs(int) → int
  ÷(int, int) → int
  %(int, int) → int
  euclidean(int, int, int, int, int) → int
  !=(bool, bool) → bool
  not(bool) → bool
  Range(int, int) → Range
  #(Range) → int
  #(Range, int) → int
  ==(bool, bool) → bool
  position_of_index(int) → int
  walked(Range) → Range
  min(int, int) → int
  max(int, int) → int
  factorial(int) → int
  greatest(int, int) → int"
forms_module loops || exit 1
check_read "loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean" loops \
"loops_compile rests on propext" \
"  summed(int) → int
  first_square_above(int) → int
  triangle(int) → int
  power(int, int) → int
  greatest_divisor(int, int) → int"
check "a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels" "$(module_read terms)" \
"terms_compile rests on propext
runtime_compiles rests on propext
terms_answered rests on propext
terms_serve rests on Classical.choice, Quot.sound, propext
terms_refusing rests on propext
level_same_in_wasm rests on Classical.choice, Quot.sound, propext
placed_all_in_wasm rests on Classical.choice, Quot.sound, propext
bound_from_in_wasm rests on Classical.choice, Quot.sound, propext
same_in_wasm rests on Classical.choice, Quot.sound, propext"
check "the kernel's emitted module, once loaded and started, has the store those calls begin with" "$(lean_modules beginning)" \
"terms_loaded rests on Classical.choice, Quot.sound, propext
begins rests on Quot.sound, propext
program_installed rests on Quot.sound, propext
joins rests on Quot.sound, propext
compares rests on Classical.choice, Quot.sound, propext
loaded_serves rests on Classical.choice, Quot.sound, propext
statements_run rests on Classical.choice, Quot.sound, propext"
check "the kernel program's emitted main, called in the store its loading leaves, passes yes, yes and no on to the host, each on its line, or the first bytes of that and the program ends" "$(lean_modules printed wrapped program)" \
"program_says rests on Classical.choice, Quot.sound, propext
Goes.wrapped rests on Classical.choice, Quot.sound, propext
Goes.tried rests on Classical.choice, Quot.sound, propext
statements_say rests on Classical.choice, Quot.sound, propext
main_says rests on Classical.choice, Quot.sound, propext"
check_compiled "print and what it does with the memory it shares with the host are compiled to what their forms mean" terms \
"  bytes_placed(text) → int
  print(text)
  print(bool)
  write(text, int, bool)
  bytes_written(int, int, int)
  write_failed() → never"
check_compiled "the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean" terms \
"  hashed(text, int) → int
  level_hash(Level) → int
  universe(Level) → Term"
check_compiled "the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean" terms \
"  trimmed(list<int>) → Magnitude
  magnitude(int) → Magnitude
  compared(Magnitude, Magnitude) → int
  sum(Magnitude, Magnitude) → Magnitude
  difference(Magnitude, Magnitude) → Magnitude
  product(Magnitude, Magnitude) → Magnitude
  divided(Magnitude, Magnitude) → Division
  big(int) → Big
  int_of(Big) → int
  carried_sum(int, int) → int
  carried_difference(int, int) → int
  carried_product(int, int) → int
  carried_quotient(int, int) → int
  carried_remainder(int, int) → int
  carried_below(int, int) → bool"
forms_module cases || exit 1
check_read "functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean" cases \
"cases_compile rests on propext" \
"  value(Expression) → int
  negated(Expression) → Expression
  simplified(Expression) → Expression"
forms_module sentences || exit 1
check_read "functions that join texts are compiled to what their forms mean" sentences \
"sentences_compile rests on propext" \
"  greeting(text) → text
  repeated(text, int) → text
  framed(text, text) → text"
forms_module accounts || exit 1
check_read "a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object" accounts \
"accounts_compile rests on propext
deposit_in_wasm rests on Classical.choice, Quot.sound, propext" \
"  Account(text, int, bool) → Account
  deposit(Account, int) → int
  opened(text) → Account
  richer(Account, Account) → Account
  total(Account, Account) → int
  moved(Account, Account, int) → int"
forms_module squares || exit 1
check_read "lists that are made, read, grown and written are compiled to what their forms mean" squares \
"squares_compile rests on propext" \
"  squares(int) → list<int>
  summed(list<int>) → int
  middle(int, int, int) → int
  changed(int, int) → int"
forms_module shared || exit 1
check_read "a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean" shared \
"shared_compile rests on propext" \
"  raised() → int
  step_at(int) → int
  noted(int) → int
  byte_sum(text) → int
  greeting_sum() → int"
exit "$failures"
