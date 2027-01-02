#!/usr/bin/env bash
# The theorems about the kernel's own checker (notes/language-proof.md "Checker"): the compiled forms of wax/kernel/typing.wax
# exported as Lean's Program, and Lean checks that what `type_of` and `equal` answer follows from the kernel's rules.
# one at a time: lean
# seconds: 7200
proof=checker_proof
source "$(dirname "$0")/lean_modules.sh"
LEAN_JOBS=2  # a large module takes up to 6.7 GB, any other up to 2.3 GB
alone=(checker_constants program_part_{0..3} program_read tool_{loaded,joined_types,joined_library,joined,home,direct,store,begun,trees,sight} shipped_{began,helpers,installed,loaded,tool})  # these take 7 GB and more
large=(shapes checker_constants equating firing walking occurring matching opening same iota fresh_environment fixed_door quotients_told quotient_parts ints_declared found counts_declared licensing program_read program_loaded
	library_loaded tool_whole tool_loaded tool_joined_types tool_joined_library tool_joined tool_home tool_direct tool_store tool_begun tool_trees tool_sight shipped_began shipped_helpers shipped_installed shipped_loaded shipped_tool)

cp "$language"/checker/*.lean "$modules/"
[ "$wasm_checked" ] || rm "$modules"/{checker_in_wasm,calls_served,shipped_checker,shipped_tool}.lean
# what the model of the rules (wax/proofs/consistency) says of the rules themselves
consistency="$tree/wax/proofs/consistency"
model=(whole links parametric equated linked covered came_promises came_settled came_linked came_listed levels_still licensed_links licensed_patterns renamed closed_rows licensed_fields licensed_held licensed_fits licensed_recursors licensed_makings licensed_declared licensed_containers)
check "no module of the model has the name of one about the language, which would take its place" "$(cd "$language" && ls $(printf '*/%s.lean ' "${model[@]}") 2>/dev/null)" ""
for module in "${model[@]}"; do sed 's/^import rules_taken$/import history/' "$consistency/$module.lean" >"$modules/$module.lean"; done
program_read checker
meanings_asked checker terms_forms
[ -z "$wasm_checked" ] || shipped_read 32 || check "the shipped tool's module and forms" "missing" "read"
[ -z "$wasm_checked" ] || (cd "$modules" && cp types-*.wasm library.wasm)  # the name the theorems about the loaded tool read it by
shared_modules
modules_built
check "Lean takes every module about the checker, no theorem left open" "$(cd "$modules" && /usr/bin/grep -m1 "error\|sorry" ./*.said)" ""
check "no function but makers of texts and messages comes to an operation without a meaning, of whose runs a theorem would say nothing" "$(without_meaning checker)" ""
check "a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them" "$(theorems_said knotted | /usr/bin/grep "_right ")" \
"type_of_right rests on Classical.choice, Quot.sound, propext
equal_right rests on Classical.choice, Quot.sound, propext"
check "a checked declaration takes an id that is free or holds its promise, and what was declared before stays" "$(theorems_said admitting | /usr/bin/grep "^added_told ")" \
"added_told rests on Classical.choice, Quot.sound, propext"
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
check "so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits" "$(theorems_said laws_started | /usr/bin/grep "rests on")" \
"laws_ready_first rests on Classical.choice, Quot.sound, propext
equality_started rests on Classical.choice, Quot.sound, propext
logic_started rests on Classical.choice, Quot.sound, propext
count_started rests on Classical.choice, Quot.sound, propext
int_started rests on Classical.choice, Quot.sound, propext"
check "whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps" "$(theorems_said sessions | /usr/bin/grep "rests on")" \
"Serves.call rests on Classical.choice, Quot.sound, propext
Serves.session rests on Classical.choice, Quot.sound, propext
session_came rests on Classical.choice, Quot.sound, propext
session_opened rests on Classical.choice, Quot.sound, propext"
check "a run that makes a constant at its first read ends as one that had it from the start" "$(theorems_said program_start | /usr/bin/grep "^runs_like ")" \
"runs_like rests on Classical.choice, Quot.sound, propext"
check "this program's statements, evaluated, end in a state these theorems start from" "$(/usr/bin/grep "opens where" "$modules/first_statements.said")" \
"the program opens where the theorems start: true"
check "no declaration keeps a promise that its type or its value rests on" "$(theorems_said depending | /usr/bin/grep "^\(apart_from_is\) ")" \
"apart_from_is rests on Classical.choice, Quot.sound, propext"
check "what a declaration is said to rest on is each axiom reached from its type and its value, and no other" "$(theorems_said depending | /usr/bin/grep "^\(rests_on_is\) ")" \
"rests_on_is rests on Classical.choice, Quot.sound, propext"
check "the rules that the model in Lean's own logic speaks of are the checker's" "$(python3 "$consistency/take_rules.py" --check 2>&1)" ""
check "a world that came by the rules is as the proof of its consistency asks" "$(cat "$modules"/came_{promises,linked}.said | /usr/bin/grep "depends on")" \
"'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
'Language.Kernel.World.Came.linked' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "a world that came by the rules is settled, and its types with cases are listed in the order they came, each judged by the world it came into" "$(cat "$modules"/came_{settled,listed}.said | /usr/bin/grep "depends on")" \
"'Language.Kernel.World.Came.settled_counted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.listed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.stated_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.covered' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks" "$(/usr/bin/grep "depends on" "$modules/licensed_links.said")" \
"'Language.Kernel.LicensedBlock.links_right' depends on axioms: [propext, Quot.sound]"
check "a block the rules let in, of types with parameters and indices, one or several, is taken apart no further than its cases allow" "$(/usr/bin/grep "depends on" "$modules/licensed_patterns.said")" \
"'Language.Kernel.LicensedBlock.pattern_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Pattern.written_writes' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "a block the rules let in is typed with nothing supposed, all that it holds, at levels no higher than the block, and names only what is declared" "$(cat "$modules"/licensed_{fields,held,fits}.said | /usr/bin/grep "depends on")" \
"'Language.Kernel.LicensedBlock.headers_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fields_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.held_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.names_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fits' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "a recursor the rules license for such types is the one they are stated with, its type and what it computes to at each case" "$(/usr/bin/grep "depends on" "$modules/licensed_recursors.said")" \
"'Language.Kernel.Making.Right.rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Licenses.facts_are' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Licenses.type_is' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "the recursors made for a block the rules let in are those its types are stated with, and the world declares them so" "$(cat "$modules"/licensed_{makings,declared}.said | /usr/bin/grep "depends on")" \
"'Language.Kernel.Recursed.facts_are' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.any_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Inducts.computed' depends on axioms: [propext]
'Language.Kernel.World.Opens.pattern_declared' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "a block the rules let in with types added for containers says what it was written with, each of these its container again" "$(/usr/bin/grep "depends on" "$modules/licensed_containers.said")" \
"'Language.Kernel.Nesting.Says.equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Nesting.Says.fields_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Inducted.back' depends on axioms: [propext, Classical.choice, Quot.sound]"
check "the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license" "$(theorems_said numbers_made | /usr/bin/grep "^\(count_declared_made\|int_declared_made\) ")" \
"count_declared_made rests on Classical.choice, Quot.sound, propext
int_declared_made rests on Classical.choice, Quot.sound, propext"
check "the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other" "$(theorems_said axioms_told | /usr/bin/grep "^axioms_named_shown ")" \
"axioms_named_shown rests on Classical.choice, Quot.sound, propext"
wasm_needed
check "the checker's emitted module, once loaded and started, has the store its calls begin with" "$(theorems_said program_loaded | /usr/bin/grep "^program_loaded \|^loaded_serves \|^hosting_own \|^called_finished ")" \
"program_loaded rests on Classical.choice, Quot.sound, propext
loaded_serves rests on Classical.choice, Quot.sound, propext
hosting_own rests on Classical.choice, Quot.sound, propext
called_finished rests on Classical.choice, Quot.sound, propext"
check "a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it" "$(theorems_said program_read checker_in_wasm | /usr/bin/grep "_in_wasm \|_compiles ")" \
"program_compiles rests on Classical.choice, Quot.sound, propext
runtime_compiles rests on Classical.choice, Quot.sound, propext
declared_in_wasm rests on Classical.choice, Quot.sound, propext
promise_in_wasm rests on Classical.choice, Quot.sound, propext
inductive_in_wasm rests on Classical.choice, Quot.sound, propext
quotients_in_wasm rests on Classical.choice, Quot.sound, propext
equality_in_wasm rests on Classical.choice, Quot.sound, propext
logic_in_wasm rests on Classical.choice, Quot.sound, propext
count_in_wasm rests on Classical.choice, Quot.sound, propext
int_in_wasm rests on Classical.choice, Quot.sound, propext
session_in_wasm rests on Classical.choice, Quot.sound, propext
opened_in_wasm rests on Classical.choice, Quot.sound, propext
host_in_wasm rests on Classical.choice, Quot.sound, propext"
check "linked instances run as the one instance they are joined to" "$(theorems_said joined_runs | /usr/bin/grep "^call_moved ")" "call_moved rests on Classical.choice, Quot.sound, propext"
check "the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license" "$(theorems_said shipped_checker | /usr/bin/grep "^shipped_")" \
"shipped_compiles rests on Classical.choice, Quot.sound, propext
shipped_session rests on Classical.choice, Quot.sound, propext
shipped_doors rests on Classical.choice, Quot.sound, propext"
check "the library and then the tool are loaded, each start run to its end, and both are one module in one store" "$(theorems_said library_loaded tool_loaded tool_home tool_store | /usr/bin/grep "_left_is \|^tool_")" \
"library_left_is rests on Classical.choice, Quot.sound, propext
tool_left_is rests on Classical.choice, Quot.sound, propext
tool_joins rests on Classical.choice, Quot.sound, propext
tool_stored rests on Classical.choice, Quot.sound, propext"
check "that store serves the kernel in the tool, and whoever calls the kernel's functions in the loaded tool, in any order, lets into its environment only what the rules license" "$(theorems_said shipped_loaded shipped_tool)" \
"shipped_serving rests on Classical.choice, Quot.sound, propext
tool_session rests on Classical.choice, Quot.sound, propext"
exit "$failures"
