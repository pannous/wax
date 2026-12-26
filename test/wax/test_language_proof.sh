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
# a program's functions as Lean's definitions (`wax verify --lean`)
functions_exported() { "$wax" verify --lean "$folder/$1.export.lean" "$language/$1.wax" >"$modules/$1.said" 2>&1; }

# The Lean modules, one folder of them: the forms, the kernel's own functions, and the emitted wasm, whose semantics is
# WasmPi's (notes/language-proof.md "What is reused"), built beside this tree's data, or in a cloud box's
# toolchain (notes/cloud-toolchain.md)
LEAN_JOBS=2  # modules Lean reads at once: at most one large one (6 GB) beside another (3 GB), within a job slot's memory
large=(printed beginning)  # the modules that queue one behind another: those that compute long, and each that reads a program's emitted wasm whole
wasmpi="$tree/data/lean/wasmpi/.lake/build/lib/lean"
[ -d "$wasmpi" ] || wasmpi=/opt/wax-toolchain/wasmpi
wasm_checked=$([ -f "$wasmpi/WasmPi/Execution/Modules.olean" ] && echo yes)
modules="$folder/modules"
mkdir -p "$modules"
cp "$language"/kernel/*.lean "$language"/{host,forms,forms_apart,unset,forms_meet,keys}.lean "$modules/"
[ -z "$wasm_checked" ] || cp "$language"/wasm/*.lean "$modules/"
{ echo 'import Lean'; cat "$language/names.lean"; } >"$modules/names.lean"
{ echo 'import names'; cat "$language/words.lean"; } >"$modules/words.lean"
# a program's exported forms as the module <program>_forms
forms_module() {
	forms_exported "$1" >"$folder/$1.forms.lean" || exit 1
	{ echo 'import forms'; cat "$folder/$1.forms.lean"; } >"$modules/$1_forms.lean"
}
# a program's own emitted module read beside its forms: <program> <Lean file>..., the files put between the two
module_read() {
	local name=$1; shift
	forms_module "$name"
	{ printf 'import %s\n' decoded "${name}_forms"; [ $# = 0 ] || cat "$@"; cat "$language/wasm/$name.lean"; } >"$modules/$name.lean"
	# the kernel files it uses are the ones beside the compiler, so the types module and the program share one copy of them, as in the export
	sed "s|\"\.\./\.\./|\"$(dirname "$wax")/wax-seed/|" "$language/$name.wax" >"$modules/$name.wax"
	(cd "$modules" && "$wax" build --wasm "$name.wax") >"$modules/$name.said" 2>&1 || { rm "$modules/$name.lean"; return; }
	large=("$name" "${large[@]}")
}
# every module of the folder built after those it imports; what Lean says of one is in <module>.said
modules_built() (
	cd "$modules" || exit 1
	local module imported before=
	{
		echo "all: $(printf '%s ' *.lean | sed 's/\.lean /.olean /g')"
		printf '%%.olean: %%.lean\n\t@LEAN_PATH="%s:." lean -R . -o $@ $< >$*.said 2>&1\n' "$wasmpi"
		for module in *.lean; do
			for imported in $(sed -nE 's/^(public )?import //p' "$module"); do
				[ ! -f "$imported.lean" ] || echo "${module%.lean}.olean: $imported.olean"
			done
		done
		for module in "${large[@]}"; do
			[ -f "$module.lean" ] || continue
			[ -z "$before" ] || echo "$module.olean: | $before.olean"
			before=$module
		done
	} >Makefile
	make --keep-going --jobs "$LEAN_JOBS" all >"$folder/make.said" 2>&1
)
# what Lean says of these modules' theorems: the axioms each rests on, or its errors
theorems_said() {
	local module
	for module; do
		[ -f "$modules/$module.said" ] || { echo "$module is not checked: one before it failed"; continue; }
		[ -f "$modules/$module.lean" ] || { cat "$modules/$module.said"; continue; }
		/usr/bin/grep "rests on\|error" "$modules/$module.said"
	done
}
# the functions of a program's module whose code is what their forms compile to, each named once; more of them may come, none may go
compiled_functions() { /usr/bin/grep "^  .*(" "$modules/$1.said" | /usr/bin/grep -v "^  not " | awk '!named[$0]++'; }
check_compiled() { check "$1" "$(compiled_functions "$2" | /usr/bin/grep -Fx "$3")" "$3"; }
# a program read whole: <what it shows> <program> <its theorems, each with its axioms> <functions compiled as their forms mean>
check_read() { check "$1" "$(theorems_said "$2"; compiled_functions "$2" | /usr/bin/grep -Fx "$4")" "$3"$'\n'"$4"; }

# Source: notes/language-proof.md, "A count has one literal"
check "the kernel takes a count only as its one literal: none below zero, none with a limb out of range, no Large for a small one" "$("$wax" "$language/literals.wax" 2>&1)" \
"a count
a count
a count
refused
refused
refused
refused
refused
refused"

functions_exported levels && { echo 'import Lean'; cat "$folder/levels.export.lean" "$language/names.lean" "$language/levels.lean" | sed '/^import /d'; } >"$modules/levels.lean"
if [ "$wasm_checked" ]; then
	functions_exported factorial
	module_read factorial "$folder/factorial.export.lean" "$language/integers.lean" "$language/factorial.lean"
	for program in terms loops cases sentences accounts squares shared; do module_read "$program"; done
else forms_module terms
fi
modules_built
check "Lean takes every module, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""

check "the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels" "$(theorems_said levels)" \
"isZero_sound rests on propext
neverZero_sound rests on Quot.sound, propext
simplified_value rests on Quot.sound, propext
imaxLevel_value rests on Quot.sound, propext
lastStep_sound rests on + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> position, propext, λ (fn λ<LevelPart>, LevelPart) -> bool
levelAtMost_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> position, level_at_most (Level, Level) -> bool, propext, λ (fn λ<LevelPart>, LevelPart) -> bool
levelsEqual_sound rests on # (list<Level>, int) -> Level, # (list<text>, int) -> text, + (list<LevelPart>, list<LevelPart>) -> list<LevelPart>, Classical.choice, Fail, Quot.sound, index_where (list<LevelPart>, (LevelPart) -> bool) -> position, level_at_most (Level, Level) -> bool, propext, λ (fn λ<LevelPart>, LevelPart) -> bool"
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
"$(theorems_said kept hashing handles)" \
"small_int_is rests on Classical.choice, Quot.sound, propext
small_size_is rests on Classical.choice, Quot.sound, propext
hash_is rests on Classical.choice, Quot.sound, propext
int_of_is rests on Classical.choice, Quot.sound, propext"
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

[ "$wasm_checked" ] || { check "the theorems about the emitted wasm" "NOT CHECKED: no built WasmPi at $wasmpi" "checked"; exit "$failures"; }
check "a host that takes every byte keeps what the proofs ask of one, and a write changes the program's memory only where its count goes" "$(theorems_said a_host)" \
"willing_answers rests on Quot.sound, propext
Language.Host.World.write_keeps rests on Quot.sound, propext"
check "a finished call of code that stands for forms ends as the forms mean: a value, a raise or a trap" "$(theorems_said sound)" \
"compiled_right rests on Classical.choice, Quot.sound, propext
compiled_whole rests on Classical.choice, Quot.sound, propext"
check "code that the checker accepts stands for its forms" "$(theorems_said checks)" \
"compiles_carries rests on Classical.choice, Quot.sound, propext"
check "the runtime's own code does the int operations past a word for the program that shares its store, compares its texts and joins them" "$(theorems_said equality runtime equating joining loaded)" \
"comparing_is rests on Classical.choice, Quot.sound, propext
slow_is rests on Classical.choice, Quot.sound, propext
equates rests on Classical.choice, Quot.sound, propext
joins rests on Classical.choice, Quot.sound, propext
named rests on Quot.sound, propext
program_serves rests on Classical.choice, Quot.sound, propext"
check "print passes a text's bytes and a line's end on to the host, all of them or the first ones and the program ends, whatever the host answers" \
"$(theorems_said written printing saying)" \
"prints rests on Classical.choice, Quot.sound, propext
prints_answer rests on Classical.choice, Quot.sound, propext"
check "a finished call of factorial's emitted wasm gives the kernel's own factorial, for every int" \
"$(theorems_said factorial)" \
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
check_read "loops, counted loops, break, continue, early returns, raises and % are compiled to what their forms mean" loops \
"loops_compile rests on propext" \
"  summed(int) → int
  first_square_above(int) → int
  triangle(int) → int
  power(int, int) → int
  greatest_divisor(int, int) → int"
check "a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels" "$(theorems_said terms)" \
"terms_compile rests on Classical.choice, Quot.sound, propext
runtime_compiles rests on propext
terms_answered rests on propext
terms_serve rests on Classical.choice, Quot.sound, propext
terms_refusing rests on propext
level_same_in_wasm rests on Classical.choice, Quot.sound, propext
placed_all_in_wasm rests on Classical.choice, Quot.sound, propext
bound_from_in_wasm rests on Classical.choice, Quot.sound, propext
same_in_wasm rests on Classical.choice, Quot.sound, propext
with_levels_in_wasm rests on Classical.choice, Quot.sound, propext
after_arguments_in_wasm rests on Classical.choice, Quot.sound, propext
replaced_by_in_wasm rests on Classical.choice, Quot.sound, propext"
check "the kernel's emitted module, once loaded and started, has the store those calls begin with" "$(theorems_said beginning)" \
"terms_loaded rests on Classical.choice, Quot.sound, propext
begins rests on Quot.sound, propext
program_installed rests on Quot.sound, propext
joins rests on Quot.sound, propext
compares rests on Classical.choice, Quot.sound, propext
loaded_serves rests on Classical.choice, Quot.sound, propext
statements_run rests on Classical.choice, Quot.sound, propext"
check "the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends" "$(theorems_said printed wrapped program)" \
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
  level_with(Level, list<text>, list<Level>) → Level
  universe(Level) → Term
  after_arguments(Term, list<Term>) → Term
  replaced_by(Term, int, Term) → Term
  with_levels(Term, list<text>, list<Level>) → Term"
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
check_read "functions that match an enum's cases, literals and cases inside cases, and build new ones are compiled to what their forms mean" cases \
"cases_compile rests on propext" \
"  value(Expression) → int
  negated(Expression) → Expression
  simplified(Expression) → Expression"
check_read "functions that join texts are compiled to what their forms mean" sentences \
"sentences_compile rests on propext" \
"  greeting(text) → text
  repeated(text, int) → text
  framed(text, text) → text"
check_read "a finished call of deposit's emitted wasm changes that account's balance by the amount and no other object" accounts \
"accounts_compile rests on propext
deposit_in_wasm rests on Classical.choice, Quot.sound, propext" \
"  Account(text, int, bool) → Account
  deposit(Account, int) → int
  opened(text) → Account
  richer(Account, Account) → Account
  total(Account, Account) → int
  moved(Account, Account, int) → int"
check_read "lists that are made, read, grown and written are compiled to what their forms mean" squares \
"squares_compile rests on propext" \
"  squares(int) → list<int>
  summed(list<int>) → int
  middle(int, int, int) → int
  changed(int, int) → int"
check_read "a variable all functions share, a constant kept from its first read and a text's bytes are compiled to what their forms mean" shared \
"shared_compile rests on propext" \
"  raised() → int
  step_at(int) → int
  noted(int) → int
  byte_sum(text) → int
  greeting_sum() → int"
exit "$failures"
