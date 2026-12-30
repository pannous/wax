# The build of `wax/proofs/consistency`, from a clean folder

The files of the folder at commit `03f1845`, copied to an empty folder without `.lake`; Lean 4.38.0-rc2 from its release; MetaLean at `de4f46d81236ec78795c6b1ee953a30e05d3a25b`, built from source here, and Mathlib at the commit its manifest names; the modules of Mathlib and its packages come from Mathlib's cache (`https://cache.mathlib.org`).

| Command | Exit code |
|---|---|
| `lake build` (2459 jobs) | 0 |
| `python3 take_rules.py --check` | 0 |
| `lean` 4.34.1 on `came_linked.lean`, `came_promises.lean`, `closed_rows.lean`, `equated.lean`, `levels_still.lean`, `licensed_fields.lean`, `licensed_fits.lean`, `licensed_held.lean`, `licensed_links.lean`, `licensed_patterns.lean`, `licensed_recursors.lean`, `linked.lean`, `links.lean`, `parametric.lean`, `renamed.lean`, `whole.lean`, `import history` in the place of `import rules_taken`, and on the checker's modules all these stand on, its exported forms among them (216 modules in all, each built here) | 0 |

The exported forms are made by the tree's own compiler, built from the seed.

## What a search of the sources finds

`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, each as a word, in the folder's Lean files and in `rules.lean`, `growing.lean`, `blocks.lean`, `recursing.lean`, `history.lean`: no `sorry`, no `native_decide`, no declared axiom. The word `axiom` stands three times, in `promised.lean:8` and in `world_consistent.lean:17` and `:18`, in comments and as MetaLean's own `Entry.axiom`: an environment of the modelled theory, not an axiom of Lean's.
In MetaLean, its `Checker/` included: one `axiom` of Lean's, `exists_inaccessibles` (`SetTheory/Cardinal/Inaccessible.lean:48`), no `sorry`, no `native_decide`.

## What `lake build` prints of the folder's files

Every `#print axioms` line and every warning, as printed; modules built without a word are left out.

```
ℹ [2112/2199] Built whole (2.6s)
info: whole.lean:160:0: 'Language.Kernel.Typed.type_whole' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2209/2459] Built renamed (3.4s)
info: renamed.lean:208:0: 'Language.Kernel.Typed.called' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2351/2459] Built nested_recursors (3.6s)
info: nested_recursors.lean:74:0: 'Language.Kernel.Eliminates.added' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:75:0: 'Language.Kernel.Eliminates.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2355/2459] Built nested_example (5.4s)
info: nested_example.lean:270:0: 'Language.Kernel.Forest.tree_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_example.lean:271:0: 'Language.Kernel.Forest.row_computes_more' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_example.lean:272:0: 'Language.Kernel.Forest.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2359/2459] Built sound (9.4s)
info: sound.lean:727:0: 'Language.Kernel.Typed.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2365/2459] Built shortcuts (3.2s)
info: shortcuts.lean:110:0: 'Language.Kernel.Stands.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2370/2459] Built chains (5.6s)
info: chains.lean:563:0: 'Language.Kernel.Chain.recursor_applied' depends on axioms: [propext, Classical.choice, Quot.sound]
info: chains.lean:592:0: 'Language.Kernel.Declarable.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2373/2459] Built promised (5.4s)
info: promised.lean:250:0: 'Language.Kernel.World.Grew.typed' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2375/2459] Built counts_computed (5.6s)
warning: counts_computed.lean:149:0: automatically included section variable(s) unused in theorem `Language.Kernel.Counts.given_counts`:
  has
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit has in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
info: counts_computed.lean:341:0: 'Language.Kernel.Counts.In.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2379/2459] Built texts (5.0s)
info: texts.lean:326:0: 'Language.Kernel.Chain.joining_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: texts.lean:327:0: 'Language.Kernel.Chain.comparing_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2381/2459] Built equals (4.3s)
info: equals.lean:253:0: 'Language.Kernel.Equals.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2385/2459] Built links_stand (6.6s)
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
ℹ [2389/2459] Built equality_stands (2.8s)
info: equality_stands.lean:103:0: 'Language.Kernel.Equating.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2391/2459] Built quotients (5.1s)
info: quotients.lean:272:0: 'Language.Kernel.Quotiented.lifted_given' depends on axioms: [propext, Classical.choice, Quot.sound]
info: quotients.lean:273:0: 'Language.Kernel.Quotiented.induced_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2411/2459] Built normal_forms (6.7s)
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
ℹ [2419/2459] Built dropped (2.4s)
info: dropped.lean:106:0: 'Language.Kernel.Among.more' depends on axioms: [propext, Classical.choice, Quot.sound]
info: dropped.lean:107:0: 'Language.Kernel.dropped' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2421/2459] Built opened_types (3.2s)
warning: opened_types.lean: imports `Mathlib.Logic.Equiv.Fin.Basic` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: opened_types.lean:216:0: 'Language.Kernel.Branching.Opening.Said.block_right' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2423/2459] Built realised (3.7s)
info: realised.lean:686:0: 'Language.Kernel.Branching.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2429/2459] Built quotients_stand (4.7s)
info: quotients_stand.lean:117:0: 'Language.Kernel.Parting.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2433/2459] Built own_types (6.8s)
info: own_types.lean:810:0: 'Language.Kernel.Branching.itself_stays' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2435/2459] Built openings (2.4s)
warning: openings.lean: imports `Mathlib.Data.Fintype.Sort` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: openings.lean:263:0: 'Language.Kernel.Branching.Text.opening_said' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2437/2459] Built containers_example (2.9s)
info: containers_example.lean:119:0: 'Language.Kernel.Shelves.stands' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2439/2459] Built patterns_stand (5.2s)
info: patterns_stand.lean:582:0: 'Language.Kernel.Pattern.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2445/2459] Built patterns_example (7.2s)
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
ℹ [2447/2459] Built opened_patterns (2.6s)
info: opened_patterns.lean:170:0: 'Language.Kernel.Pattern.Opens.freed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: opened_patterns.lean:199:0: 'Language.Kernel.list_opens' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2449/2459] Built chained (7.9s)
info: chained.lean:745:0: 'Language.Kernel.World.Linked.grounded' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2451/2459] Built moved (2.7s)
info: moved.lean:137:0: 'Language.Kernel.World.Linked.placed' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2453/2459] Built world_consistent (5.6s)
warning: world_consistent.lean:19:29: Variable name `sane` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _sane

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: world_consistent.lean:182:0: 'Language.Kernel.World.Grew.vouched_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: world_consistent.lean:418:0: 'Language.Kernel.consistent_world' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
info: world_consistent.lean:433:0: 'Language.Kernel.consistent_world_plain' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
ℹ [2455/2459] Built vouched_example (3.2s)
info: vouched_example.lean:57:0: 'Language.Kernel.worded_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
⚠ [2457/2459] Built counted_example (9.5s)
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

```
came_linked:
'Language.Kernel.World.Came.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
came_promises:
'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
closed_rows:
'Language.Kernel.InRow.function' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.longer' depends on axioms: [propext, Classical.choice, Quot.sound]
licensed_fields:
'Language.Kernel.LicensedBlock.headers_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fields_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
licensed_fits:
'Language.Kernel.LicensedBlock.names_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.layer' depends on axioms: [propext, Classical.choice, Quot.sound]
licensed_held:
'Language.Kernel.LicensedBlock.held_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
licensed_links:
'Language.Kernel.LicensedBlock.links_right' depends on axioms: [propext, Quot.sound]
licensed_patterns:
'Language.Kernel.LicensedBlock.pattern_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Pattern.written_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
licensed_recursors:
'Language.Kernel.Making.Right.rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Licenses.facts_are' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Making.Licenses.type_is' depends on axioms: [propext, Classical.choice, Quot.sound]
renamed:
'Language.Kernel.Typed.called' depends on axioms: [propext, Quot.sound]
whole:
'Language.Kernel.Typed.type_whole' depends on axioms: [propext, Classical.choice, Quot.sound]
```
