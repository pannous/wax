# The build of `wax/proofs/consistency`, from a clean folder

The files of the folder at commit `5adbbe1`, checked out fresh, without `.lake`; Lean 4.38.0-rc2 and 4.34.1 from their releases; MetaLean at `de4f46d81236ec78795c6b1ee953a30e05d3a25b`, built from source here, and Mathlib at the commit its manifest names; the modules of Mathlib and its packages come from Mathlib's cache (`https://cache.mathlib.org`), 9229 files.

| Command | Exit code |
|---|---|
| `lake build` (2529 jobs) | 0 |
| `python3 take_rules.py --check` | 0 |
| `lean` 4.34.1 on the modules of the list `model` in `test_checker_proof.sh`, `import history` in the place of `import rules_taken`, and on all these stand on, the checker's exported forms among them (242 modules, each built here) | 0 |

## What a search of the sources finds

`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, each as a word, in the folder's Lean files and in `rules.lean`, `growing.lean`, `blocks.lean`, `recursing.lean`, `history.lean`: no `sorry`, no `native_decide`, no declared axiom. The word `axiom` stands in `promised.lean:8`, in a comment, and in `built.lean:14` and `:15`, as MetaLean's own `Entry.axiom`: an environment of the modelled theory, not an axiom of Lean's.
In MetaLean, its `Checker/` included: one `axiom` of Lean's, `exists_inaccessibles` (`SetTheory/Cardinal/Inaccessible.lean:48`), no `sorry`, no `native_decide`.

## What `lake build` prints of the folder's files

Every `#print axioms` line (62) and every warning, as printed; modules built without a word are left out.

```
ℹ [2101/2177] Built whole (3.3s)
info: whole.lean:160:0: 'Language.Kernel.Typed.type_whole' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2261/2529] Built renamed (3.9s)
info: renamed.lean:208:0: 'Language.Kernel.Typed.called' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2403/2529] Built nested_recursors (7.0s)
info: nested_recursors.lean:136:0: 'Language.Kernel.Eliminates.added' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:137:0: 'Language.Kernel.Eliminates.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:138:0: 'Language.Kernel.tied_is' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:139:0: 'Language.Kernel.tied_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:140:0: 'Language.Kernel.tied_instL' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:141:0: 'Language.Kernel.tied_map' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2409/2529] Built sound (10s)
info: sound.lean:727:0: 'Language.Kernel.Typed.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2415/2529] Built shortcuts (3.4s)
info: shortcuts.lean:110:0: 'Language.Kernel.Stands.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2421/2529] Built chains (5.2s)
info: chains.lean:563:0: 'Language.Kernel.Chain.recursor_applied' depends on axioms: [propext, Classical.choice, Quot.sound]
info: chains.lean:592:0: 'Language.Kernel.Declarable.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2423/2529] Built promised (5.2s)
info: promised.lean:250:0: 'Language.Kernel.World.Grew.typed' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2425/2529] Built counts_computed (5.6s)
warning: counts_computed.lean:149:0: automatically included section variable(s) unused in theorem `Language.Kernel.Counts.given_counts`:
  has
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit has in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
info: counts_computed.lean:341:0: 'Language.Kernel.Counts.In.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2429/2529] Built texts (6.5s)
info: texts.lean:326:0: 'Language.Kernel.Chain.joining_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: texts.lean:327:0: 'Language.Kernel.Chain.comparing_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2431/2529] Built equals (4.6s)
info: equals.lean:253:0: 'Language.Kernel.Equals.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2433/2529] Built links_stand (4.8s)
warning: links_stand.lean:250:0: automatically included section variable(s) unused in theorem `Language.Kernel.Links.case_typed`:
  declared
  alone
  counted
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit declared alone counted in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: links_stand.lean:269:0: automatically included section variable(s) unused in theorem `Language.Kernel.Links.type_read`:
  at_
  sane
  right
  declared
  alone
  counted
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit at_ sane right declared alone counted in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: links_stand.lean:281:0: automatically included section variable(s) unused in theorem `Language.Kernel.Links.number_typed`:
  right
  declared
  alone
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit right declared alone in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: links_stand.lean:373:0: automatically included section variable(s) unused in theorem `Language.Kernel.Links.rule_read`:
  at_
  sane
  right
  declared
  alone
  counted
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit at_ sane right declared alone counted in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
info: links_stand.lean:485:0: 'Language.Kernel.Links.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2437/2529] Built equality_stands (4.3s)
info: equality_stands.lean:103:0: 'Language.Kernel.Equating.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2441/2529] Built quotients (5.7s)
info: quotients.lean:272:0: 'Language.Kernel.Quotiented.lifted_given' depends on axioms: [propext, Classical.choice, Quot.sound]
info: quotients.lean:273:0: 'Language.Kernel.Quotiented.induced_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2461/2529] Built normal_forms (7.4s)
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.sort`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.pi`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.lam`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.ind`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.ctor`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.quot`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:80:73: Tactic `constructor` applied constructor `WHNF.quotMk`, but `WHNF.ne` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:88:42: Tactic `constructor` applied constructor `Step.iota`, but `Step.transport` also matches the goal.

Hint: Use `constructor!` to apply the first matching constructor without this warning:
  [apply] constructor!
warning: normal_forms.lean:82:97: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
info: normal_forms.lean:116:0: 'Language.Kernel.Normalises_grown' depends on axioms: [propext, Classical.choice, Quot.sound]
info: normal_forms.lean:224:0: 'Language.Kernel.Built.lowers' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2469/2529] Built arranged (1.7s)
info: arranged.lean:40:0: 'Language.Kernel.Eliminates.computes_laid' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2471/2529] Built dropped (3.3s)
info: dropped.lean:106:0: 'Language.Kernel.Among.more' depends on axioms: [propext, Classical.choice, Quot.sound]
info: dropped.lean:107:0: 'Language.Kernel.dropped' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2473/2529] Built premises (2.7s)
info: premises.lean:125:0: 'Language.Kernel.Framed.given' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2475/2529] Built realised (4.9s)
info: realised.lean:698:0: 'Language.Kernel.Branching.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2477/2529] Built opened_types (4.7s)
warning: opened_types.lean: imports `Mathlib.Logic.Equiv.Fin.Basic` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: opened_types.lean:238:0: 'Language.Kernel.Branching.Opening.Said.block_right' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2483/2529] Built quotients_stand (4.5s)
info: quotients_stand.lean:117:0: 'Language.Kernel.Parting.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2487/2529] Built own_types (7.6s)
info: own_types.lean:855:0: 'Language.Kernel.Branching.itself_stays' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2489/2529] Built openings (3.1s)
warning: openings.lean: imports `Mathlib.Data.Fintype.Sort` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: openings.lean:263:0: 'Language.Kernel.Branching.Text.opening_said' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2491/2529] Built containers_example (4.0s)
info: containers_example.lean:120:0: 'Language.Kernel.Shelves.stands' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2493/2529] Built patterns_stand (7.8s)
info: patterns_stand.lean:582:0: 'Language.Kernel.Pattern.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2495/2529] Built lowered (3.2s)
info: lowered.lean:125:0: 'Language.Kernel.Branching.Text.Right.lowers' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2497/2529] Built contained (7.7s)
info: contained.lean:197:0: 'Language.Kernel.Branching.Contained.Right.made_at' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained.lean:224:0: 'Language.Kernel.Branching.Contained.Names.tells' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained.lean:244:0: 'Language.Kernel.Branching.contained_made' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2501/2529] Built contained_example (3.6s)
warning: contained_example.lean: imports `Mathlib.Algebra.BigOperators.Fin` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
ℹ [2505/2529] Built contained_taken (6.3s)
info: contained_taken.lean:86:0: 'Language.Kernel.Branching.Contained.Seats.premise_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained_taken.lean:134:0: 'Language.Kernel.Branching.Contained.Seats.Taken.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained_taken.lean:195:0: 'Language.Kernel.Branching.contained_stands' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2507/2529] Built patterns_example (11s)
warning: patterns_example.lean:84:57: This simp argument is unused:
  both

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:96:15: This simp argument is unused:
  both

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_singleton] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:101:49: This simp argument is unused:
  both

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:103:57: This simp argument is unused:
  either

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:115:15: This simp argument is unused:
  either

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:119:49: This simp argument is unused:
  either

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:132:68: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:135:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:136:12: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:154:68: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:157:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:158:0: 'Language.Kernel.some_of_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:160:57: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:172:15: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:177:49: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:178:0: 'Language.Kernel.list_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:180:57: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:192:15: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:197:49: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:198:0: 'Language.Kernel.tree_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:200:57: This simp argument is unused:
  pair

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:216:49: This simp argument is unused:
  pair

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:301:0: 'Language.Kernel.rose_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:427:0: 'Language.Kernel.founded_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:428:0: 'Language.Kernel.founded_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:429:0: 'Language.Kernel.spread_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:430:0: 'Language.Kernel.spread_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:501:0: 'Language.Kernel.alike_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:502:0: 'Language.Kernel.alike_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2509/2529] Built opened_patterns (3.6s)
info: opened_patterns.lean:170:0: 'Language.Kernel.Pattern.Opens.freed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: opened_patterns.lean:199:0: 'Language.Kernel.list_opens' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2511/2529] Built grove_stands (8.4s)
info: grove_stands.lean:414:0: 'Language.Kernel.Grove.groves_declared' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2513/2529] Built chained (11s)
info: chained.lean:746:0: 'Language.Kernel.World.Linked.grounded' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2517/2529] Built built (1.7s)
warning: built.lean:16:29: Variable name `sane` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _sane

Note: This linter can be disabled with `set_option linter.unusedVariables false`
⚠ [2519/2529] Built judged (2.9s)
warning: judged.lean:72:4: Variable name `count` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _count

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: judged.lean:124:0: 'Language.Kernel.Pattern.Judged.right' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2521/2529] Built placed (2.8s)
info: placed.lean:34:0: 'Language.Kernel.World.Linked.placed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2523/2529] Built world_consistent (6.5s)
info: world_consistent.lean:97:0: 'Language.Kernel.World.Grew.vouched_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: world_consistent.lean:222:0: 'Language.Kernel.consistent_world' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
info: world_consistent.lean:237:0: 'Language.Kernel.World.Covered.consistent' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
ℹ [2525/2529] Built vouched_example (3.9s)
info: vouched_example.lean:57:0: 'Language.Kernel.worded_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
⚠ [2527/2529] Built counted_example (12s)
warning: counted_example.lean:67:12: This simp argument is unused:
  counts_kept

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:78:57: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:111:17: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:113:49: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, count_]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:119:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:126:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:131:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:137:15: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:159:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:167:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:174:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:182:40: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, known (id := 5) (by decide) rfl]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:184:19: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:190:19: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:194:40: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, known (id := 6) (by decide) rfl, known (id := 7) (by decide) rfl]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:271:57: This simp argument is unused:
  tallied

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: counted_example.lean:441:0: 'Language.Kernel.counted_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
```

## What Lean 4.34.1 prints of the modules beside the rules

All that Lean says of the modules of the list `model`, as printed; a module without a word is left out. In what it says of the other modules these stand on there is no `error` and no `sorry`.

```
'Language.Kernel.Typed.type_whole' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
'Language.Kernel.World.Came.settled_counted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.listed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.stated_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.links_right' depends on axioms: [propext, Quot.sound]
'Language.Kernel.LicensedBlock.pattern_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Pattern.written_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Typed.called' depends on axioms: [propext, Quot.sound]
'Language.Kernel.InRow.function' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.longer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.headers_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fields_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.held_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.names_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Right.rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Licenses.facts_are' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Licenses.type_is' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Recursed.facts_are' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.any_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Inducts.computed' depends on axioms: [propext]
'Language.Kernel.World.Opens.pattern_declared' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## At commit `65ca5cb`

`lake build` (2539 jobs) on top of that build, exit code 0, no `sorry` in what it prints; `python3 take_rules.py --check`: exit code 0; the search of the sources finds the same. The modules that Lean 4.34.1 builds are the same there. Of what is new or changed since:

```
info: realised.lean:689:0: 'Language.Kernel.Branching.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:136:0: 'Language.Kernel.Aimed.added_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:137:0: 'Language.Kernel.Eliminates.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:138:0: 'Language.Kernel.tied_is' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:139:0: 'Language.Kernel.tied_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:140:0: 'Language.Kernel.tied_instL' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:141:0: 'Language.Kernel.tied_map' depends on axioms: [propext, Classical.choice, Quot.sound]
info: own_types.lean:855:0: 'Language.Kernel.Branching.itself_stays' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained.lean:197:0: 'Language.Kernel.Branching.Contained.Right.made_at' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained.lean:224:0: 'Language.Kernel.Branching.Contained.Names.tells' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained.lean:244:0: 'Language.Kernel.Branching.contained_made' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained_taken.lean:86:0: 'Language.Kernel.Branching.Contained.Seats.premise_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained_taken.lean:134:0: 'Language.Kernel.Branching.Contained.Seats.Taken.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: contained_taken.lean:195:0: 'Language.Kernel.Branching.contained_stands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: containers_example.lean:107:0: 'Language.Kernel.Shelves.stands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: framed_stand.lean:178:0: 'Language.Kernel.Branching.Frames.Right.stands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: named_fields.lean:171:0: 'Language.Kernel.Branching.shown_put' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nests.lean:278:0: 'Language.Kernel.Branching.Nest.Stated.says' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nests_written.lean:179:0: 'Language.Kernel.Branching.Nest.Stated.right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nests_typed.lean:368:0: 'Language.Kernel.Branching.Nest.Typed.stands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: grove_stands.lean:139:0: 'Language.Kernel.Grove.groves_declared' depends on axioms: [propext, Classical.choice, Quot.sound]
info: wood_stands.lean:322:0: 'Language.Kernel.Wood.wood_declared' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## At commit `0897bda`

A fresh checkout without `.lake`, MetaLean built from source here, Mathlib's modules from its cache: `lake build` (2539 jobs), exit code 0, no `error` and no `sorry` in what it prints; `python3 take_rules.py --check`: exit code 0.
With `put_back.lean` and the two definitions it takes of the checker (2541 jobs): the same, and

```
info: put_back.lean:49:0: 'Language.Kernel.Equal.put_back' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`licensed_containers.lean` is checked by Lean 4.34.1 against the definitions it uses, taken out of the checker's modules, with `Inducted.inside` (plain_closed.lean) assumed and the field `fits` of `Unwound` left out: exit code 0. Against the modules themselves it is not checked.

```
'Language.Kernel.Nesting.Says.equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Nesting.Says.fields_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Inducted.back' depends on axioms: [propext, Classical.choice, Quot.sound]
```
