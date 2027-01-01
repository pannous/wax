#!/usr/bin/env bash
# The theorems about wax's own source (notes/language-proof.md): `wax verify --lean` exports the functions a program of
# wax/proofs/language names, and Lean checks the theorems beside it about those exported definitions.
# one at a time: lean
# seconds: 7200
proof=language_proof
source "$(dirname "$0")/lean_modules.sh"
LEAN_JOBS=2  # a large module takes up to 7 GB, any other up to 2.6 GB
large=(shared program_read printed program_loaded)

cp "$language"/kernel/*.lean "$modules/"
[ -z "$wasm_checked" ] || cp "$language"/wasm/*.lean "$modules/"
# a program's own emitted module read beside its forms: <program> <Lean file>..., the files put between the two
module_read() {
	local name=$1; shift
	forms_module "$name"
	meanings_asked "$name"
	{ printf 'import %s\n' decoded "${name}_forms"; [ $# = 0 ] || cat "$@"; cat "$language/wasm/$name.lean"; } >"$modules/$name.lean"
	module_emitted "$name" || { rm "$modules/$name.lean"; return; }
	large=("$name" "${large[@]}")
}
# the functions of a program's module whose code is what their forms compile to, each named once; more of them may come, none may go
compiled_functions() { /usr/bin/grep "^  .*(" "$modules/$1.said" | /usr/bin/grep -v "^  not " | awk '!named[$0]++'; }
check_compiled() { check "$1" "$(compiled_functions "$2" | /usr/bin/grep -Fx "$3")" "$3"; }
# a program read whole: <what it shows> <program> <its theorems, each with its axioms> <functions compiled as their forms mean>
check_read() { check "$1" "$(theorems_said "$2"; compiled_functions "$2" | /usr/bin/grep -Fx "$4")" "$3"$'\n'"$4"; }

# Source: notes/language-proof.md, "A count has one literal"
check "the kernel takes a count only as its one literal: none below zero, none with a limb out of range, no Large for a small one" "$("$wax" "$language/examples/literals.wax" 2>&1)" \
"a count
a count
a count
refused
refused
refused
refused
refused
refused"

check "a name promised twice is one promise: a declaration made between the two is not declared again with another value" "$("$wax" "$language/examples/promises.wax" 2>&1)" "declared once"

functions_exported levels && { echo 'import Lean'; cat "$folder/levels.export.lean" "$language/names.lean" "$language/integers.lean" "$language/levels.lean" | sed '/^import /d'; } >"$modules/levels.lean"
if [ "$wasm_checked" ]; then
	functions_exported factorial
	module_read factorial "$folder/factorial.export.lean" "$language/integers.lean" "$language/factorial.lean"
	for program in loops cases matched sentences accounts squares shared; do module_read "$program"; done
fi
program_read terms
meanings_asked terms terms_forms
modules_built
check "Lean takes every module, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "no function but makers of texts and messages comes to an operation without a meaning, of whose runs a theorem would say nothing" "$(without_meaning terms ${wasm_checked:+factorial loops cases matched sentences accounts squares shared})" ""

check "the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels" "$(theorems_said levels)" \
"isZero_sound rests on propext
neverZero_sound rests on Quot.sound, propext
simplified_value rests on Quot.sound, propext
imaxLevel_value rests on Quot.sound, propext
lastStep_sound rests on Fail, Quot.sound, propext
levelAtMost_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, Fail, Quot.sound, level_at_most (Level, Level) -> bool, propext
levelsEqual_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, Fail, Quot.sound, level_at_most (Level, Level) -> bool, propext"
# Source: wiki/certificate.md (`--again`), wiki/proof.md "A second opinion"
check "a Lean file proves the types library's laws itself, none taken from its certificates" "$(/usr/bin/grep -ac '·certified' "$folder/levels.export.lean")" "0"
check "where the guards of an int row hold, the machine's words give the exact int" "$(theorems_said names words)" \
"factors_size rests on Classical.choice, Quot.sound, propext
sum_exact rests on Quot.sound, propext
difference_exact rests on Quot.sound, propext
product_exact rests on Classical.choice, Quot.sound, propext
quotient_exact rests on Classical.choice, Quot.sound, propext
remainder_exact rests on Classical.choice, Quot.sound, propext
below_exact rests on nothing
at_most_exact rests on nothing"

check "the compiled kernel puts values into a term, takes names out of it and compares terms as the calculus says" \
"$(theorems_said named trees placed ranges lists every compared rounds same)" \
"placed_all_is rests on Classical.choice, Quot.sound, propext
bound_from_is rests on Classical.choice, Quot.sound, propext
same_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel gives a term its levels, a function type its first arguments and a free variable its value as the calculus says" \
"$(theorems_said hashes levels_lists leveled opened)" \
"with_levels_is rests on Classical.choice, Quot.sound, propext
instantiated_is rests on Classical.choice, Quot.sound, propext
instantiated_all_is rests on Classical.choice, Quot.sound, propext
body_under_is rests on Classical.choice, Quot.sound, propext
after_arguments_is rests on Classical.choice, Quot.sound, propext
abstracted_is rests on Classical.choice, Quot.sound, propext
replaced_by_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel makes, adds, subtracts, multiplies and compares numbers of any size exactly, by the machine's own instructions alone" \
"$(theorems_said limbs sums counts addition maps product comparing sizes)" \
"sum_is rests on Classical.choice, Quot.sound, propext
difference_is rests on Classical.choice, Quot.sound, propext
product_is rests on Classical.choice, Quot.sound, propext
sizes_compared rests on Classical.choice, Quot.sound, propext
magnitude_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel divides numbers of any size exactly, and the big ints add, multiply, divide toward zero and compare as ints do" \
"$(theorems_said dividing quotient bigs keeping folding)" \
"divided_is rests on Classical.choice, Quot.sound, propext
added_is rests on Classical.choice, Quot.sound, propext
multiplied_is rests on Classical.choice, Quot.sound, propext
truncated_is rests on Classical.choice, Quot.sound, propext
order_is rests on Classical.choice, Quot.sound, propext
big_is rests on Classical.choice, Quot.sound, propext
folded rests on Classical.choice, Quot.sound, propext
found rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel keeps each int past the small ones once, at a place that stands for it" \
"$(theorems_said kept hashing spreading handles told_digits)" \
"small_int_is rests on Classical.choice, Quot.sound, propext
small_size_is rests on Classical.choice, Quot.sound, propext
hash_is rests on Classical.choice, Quot.sound, propext
hash_of_is rests on Classical.choice, Quot.sound, propext
spread_out_is rests on Classical.choice, Quot.sound, propext
int_of_is rests on Classical.choice, Quot.sound, propext
int_of_digits_is rests on Classical.choice, Quot.sound, propext"
check "the compiled kernel's functions for ints past the machine's words add, multiply, divide and compare as ints" "$(theorems_said carried)" \
"carried_sum_is rests on Classical.choice, Quot.sound, propext
carried_difference_is rests on Classical.choice, Quot.sound, propext
carried_product_is rests on Classical.choice, Quot.sound, propext
carried_quotient_is rests on Classical.choice, Quot.sound, propext
carried_remainder_is rests on Classical.choice, Quot.sound, propext
carried_below_is rests on Classical.choice, Quot.sound, propext
carried_not_above_is rests on Classical.choice, Quot.sound, propext
carried_above_is rests on Classical.choice, Quot.sound, propext
carried_not_below_is rests on Classical.choice, Quot.sound, propext"

wasm_needed
check "a host that takes every byte keeps what the proofs ask of one, and a write changes the program's memory only where its count goes" "$(theorems_said a_host)" \
"willing_answers rests on Quot.sound, propext
Language.Host.World.write_keeps rests on Quot.sound, propext"
check "a finished call of code that stands for forms ends as the forms mean: a value, a raise or a trap" "$(theorems_said sound)" \
"compiled_right rests on Classical.choice, Quot.sound, propext
compiled_whole rests on Classical.choice, Quot.sound, propext"
check "code that the checker accepts stands for its forms" "$(theorems_said checks)" \
"compiles_carries rests on Classical.choice, Quot.sound, propext"
check "the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them, and spells its ints" "$(theorems_said equality runtime equating joining spelling_numbers loaded)" \
"comparing_is rests on Classical.choice, Quot.sound, propext
slow_is rests on Classical.choice, Quot.sound, propext
digits_are rests on Classical.choice, Quot.sound, propext
equates rests on Classical.choice, Quot.sound, propext
joins rests on Classical.choice, Quot.sound, propext
Telling.tells rests on Classical.choice, Quot.sound, propext
named rests on Quot.sound, propext
program_serves rests on Classical.choice, Quot.sound, propext"
check "print passes a text's bytes and a line's end on to the host, all of them or the first ones and the program ends, whatever the host answers" \
"$(theorems_said written printing saying)" \
"prints rests on Classical.choice, Quot.sound, propext
prints_answer rests on Classical.choice, Quot.sound, propext"
check "a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int" \
"$(theorems_said factorial)" \
"factorial_runs rests on Classical.choice, Quot.sound, propext
factorial_compiles rests on Classical.choice, Quot.sound, propext
factorial_in_wasm rests on Classical.choice, Quot.sound, propext"
check_compiled "the emitted wasm of these functions, the library's own among them, is what their forms compile to" factorial \
"  -(int) → int
  abs(int) → int
  ÷(int, int) → int
  %(int, int) → int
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
check_read "loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean" loops \
"loops_compile rests on Classical.choice, Quot.sound, propext" \
"  summed(int) → int
  first_square_above(int) → int
  triangle(int) → int
  power(int, int) → int
  greatest_divisor(int, int) → int"
check "the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap" "$(theorems_said program_read)" \
"program_compiles rests on Classical.choice, Quot.sound, propext
runtime_compiles rests on Classical.choice, Quot.sound, propext"
check "a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels" "$(theorems_said terms)" \
"level_same_in_wasm rests on Classical.choice, Quot.sound, propext
placed_all_in_wasm rests on Classical.choice, Quot.sound, propext
bound_from_in_wasm rests on Classical.choice, Quot.sound, propext
same_in_wasm rests on Classical.choice, Quot.sound, propext
with_levels_in_wasm rests on Classical.choice, Quot.sound, propext
after_arguments_in_wasm rests on Classical.choice, Quot.sound, propext
replaced_by_in_wasm rests on Classical.choice, Quot.sound, propext"
check "the kernel's emitted module, once loaded and started, has the store those calls begin with" "$(theorems_said program_loaded beginning)" \
"program_loaded rests on Classical.choice, Quot.sound, propext
begins rests on Classical.choice, Quot.sound, propext
program_installed rests on Classical.choice, Quot.sound, propext
program_comparer rests on Classical.choice, Quot.sound, propext
loaded_serves rests on Classical.choice, Quot.sound, propext
hosting_own rests on Classical.choice, Quot.sound, propext
called_finished rests on Classical.choice, Quot.sound, propext
statements_run rests on Classical.choice, Quot.sound, propext"
check "the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends" "$(theorems_said printed wrapped program)" \
"program_says rests on Classical.choice, Quot.sound, propext
Goes.wrapped rests on Classical.choice, Quot.sound, propext
Goes.tried rests on Classical.choice, Quot.sound, propext
statements_say rests on Classical.choice, Quot.sound, propext
main_says rests on Classical.choice, Quot.sound, propext"
check_compiled "print and what it does with the memory it shares with the host are compiled to what their forms mean" program_code \
"  bytes_placed(text) → int
  print(text)
  print(bool)
  write(text, int, bool)
  bytes_written(int, int, int)
  write_failed() → never"
check_compiled "the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean" program_code \
"  hashed(text, int) → int
  level_hash(Level) → int
  level_with(Level, list<text>, list<Level>) → Level
  universe(Level) → Term
  after_arguments(Term, list<Term>) → Term
  replaced_by(Term, int, Term) → Term
  with_levels(Term, list<text>, list<Level>) → Term"
check_compiled "the library's big ints, which do the int operations past the machine's words, are compiled to what their forms mean" program_code \
"  trimmed(list<int>) → Magnitude
  magnitude(int) → Magnitude
  compared(Magnitude, Magnitude) → int
  sum(Magnitude, Magnitude) → Magnitude
  difference(Magnitude, Magnitude) → Magnitude
  product(Magnitude, Magnitude) → Magnitude
  divided(Magnitude, Magnitude) → Division
  magnitude_of_digits(text) → Magnitude
  big(int) → Big
  int_of(Big) → int
  carried_sum(int, int) → int
  carried_difference(int, int) → int
  carried_product(int, int) → int
  carried_quotient(int, int) → int
  carried_remainder(int, int) → int
  carried_below(int, int) → bool
  int_of_digits(text) → int"
check_read "functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean" cases \
"cases_compile rests on Classical.choice, Quot.sound, propext" \
"  value(Expression) → int
  negated(Expression) → Expression
  simplified(Expression) → Expression"
check_read "functions that match lists by their first and last items, with what is between them, and cases and nodes by the lists, texts and nodes in them are compiled to what their forms mean" matched \
"matched_compile rests on Classical.choice, Quot.sound, propext" \
"  total(list<int>) → int
  ends(Shape) → int
  spoken(Node) → text"
check_read "functions that join texts are compiled to what their forms mean" sentences \
"sentences_compile rests on Classical.choice, Quot.sound, propext" \
"  greeting(text) → text
  repeated(text, int) → text
  framed(text, text) → text"
check_read "a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object" accounts \
"accounts_compile rests on Classical.choice, Quot.sound, propext
deposit_in_wasm rests on Classical.choice, Quot.sound, propext" \
"  Account(text, int, bool) → Account
  deposit(Account, int) → int
  opened(text) → Account
  richer(Account, Account) → Account
  total(Account, Account) → int
  moved(Account, Account, int) → int"
check_read "lists that are made, read, grown and written are compiled to what their forms mean" squares \
"squares_compile rests on Classical.choice, Quot.sound, propext" \
"  squares(int) → list<int>
  summed(list<int>) → int
  middle(int, int, int) → int
  changed(int, int) → int"
check_read "a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean" shared \
"shared_compile rests on Classical.choice, Quot.sound, propext" \
"  raised() → int
  step_at(int) → int
  noted(int) → int
  byte_sum(text) → int
  greeting_sum() → int"
exit "$failures"
