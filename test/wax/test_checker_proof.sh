#!/usr/bin/env bash
# The theorems about the kernel's own checker (notes/language-proof.md "Checker"): the compiled forms of wax/kernel/typing.wax
# exported as Lean's Program, and Lean checks that what `type_of` and `equal` answer follows from the kernel's rules.
# one at a time: lean
proof=checker_proof
source "$(dirname "$0")/lean_modules.sh"

cp "$language"/checker/*.lean "$modules/"
# the shared modules these stand on, read against this program's own forms
imported() { sed -nE 's/^import //p' "$modules"/*.lean | sort -u; }
added=yes
while [ "$added" ]; do
	added=
	for module in $(imported); do
		[ -f "$modules/$module.lean" ] || [ ! -f "$language/kernel/$module.lean" ] || { cp "$language/kernel/$module.lean" "$modules/"; added=yes; }
	done
done
forms_module checker terms_forms
modules_built
check "Lean takes every module about the checker, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them" "$(theorems_said knotted | /usr/bin/grep "_right ")" \
"type_of_right rests on Classical.choice, Quot.sound, propext
equal_right rests on Classical.choice, Quot.sound, propext"
check "a checked declaration takes an id that is free or holds its promise, and what was declared before stays" "$(theorems_said admitting | /usr/bin/grep "^added_is ")" \
"added_is rests on Classical.choice, Quot.sound, propext"
check "a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way" "$(theorems_said licensing | /usr/bin/grep "_right ")" \
"declared_right rests on Classical.choice, Quot.sound, propext
promise_right rests on Classical.choice, Quot.sound, propext"
check "types declared together, the recursor of each with them, are let in only where the rules license them" "$(theorems_said inductive_declared | /usr/bin/grep "^inductive_declared_goes ")" \
"inductive_declared_goes rests on Classical.choice, Quot.sound, propext"
check "the quotients are let in only where the rules license them" "$(theorems_said quotients_told | /usr/bin/grep "^quotients_declared_goes ")" \
"quotients_declared_goes rests on Classical.choice, Quot.sound, propext"
check "equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from" "$(theorems_said logic_made | /usr/bin/grep "rests on")" \
"equality_declared_made rests on Classical.choice, Quot.sound, propext
logic_declared_made rests on Classical.choice, Quot.sound, propext
fine_first rests on Classical.choice, Quot.sound, propext"
check "a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start" "$(theorems_said program_start | /usr/bin/grep "_started ")" \
"environment_started rests on Classical.choice, Quot.sound, propext
declared_started rests on Classical.choice, Quot.sound, propext
promise_started rests on Classical.choice, Quot.sound, propext
inductive_started rests on Classical.choice, Quot.sound, propext
quotients_started rests on Classical.choice, Quot.sound, propext"
check "a run that makes a constant at its first read ends as one that had it from the start" "$(theorems_said program_start | /usr/bin/grep "^runs_like ")" \
"runs_like rests on Classical.choice, Quot.sound, propext"
check "this program's first statements, evaluated, end in a state these theorems start from" "$(/usr/bin/grep "opens where" "$modules/first_statements.said")" \
"the program opens where the theorems start: true"
exit "$failures"
