# The build of `wax/proofs/consistency`, from a clean folder

The files of the folder at commit `6aabba4`, copied to an empty folder without `.lake`; Lean 4.38.0-rc2 from its release; MetaLean at `de4f46d81236ec78795c6b1ee953a30e05d3a25b` and Mathlib at the commit its manifest names. MetaLean is built from source, in the build of commit `8c531d1` from an empty folder, and used here as built there; the 1042 modules of Mathlib and its packages come from Mathlib's cache (`https://cache.mathlib.org`).

| Command | Exit code |
|---|---|
| `lake build` (2457 jobs) | 0 |
| `python3 take_rules.py --check` | 0 |
| `lean` 4.34.1 on `came_promises.lean`, `came_linked.lean`, `licensed_links.lean`, `licensed_patterns.lean` and `licensed_fields.lean`, `import history` in the place of `import rules_taken`, and on what they stand on in this folder | 0 |
| `lean` 4.34.1 on the checker's modules these stand on, its exported forms among them, and on the first four as they are at `8c531d1` (209 in all) | 0 |

## What a search of the sources finds

`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, each as a word, in the folder's Lean files and in `rules.lean`, `growing.lean`, `blocks.lean`, `recursing.lean`, `history.lean`: no `sorry`, no `native_decide`, no declared axiom. The word `axiom` stands three times, in `promised.lean:8` in a comment and in `world_consistent.lean:17` and `:18` as MetaLean's own `Entry.axiom`: an environment of the modelled theory, not an axiom of Lean's.
In MetaLean outside `Checker/`: one `axiom` of Lean's, `exists_inaccessibles` (`SetTheory/Cardinal/Inaccessible.lean:48`), no `sorry`, no `native_decide`. Its `ClassicalEnv.lean` has three of the modelled theory, as `Entry.axiom`: quotients' soundness, propositional extensionality and choice.

## What `lake build` prints of the folder's files

Every `#print axioms` line and every warning, as printed; lines of modules built without a word are left out.

```
ℹ [2357/2457] Built nested_recursors (2.5s)
info: nested_recursors.lean:74:0: 'Language.Kernel.Eliminates.added' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_recursors.lean:75:0: 'Language.Kernel.Eliminates.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2358/2457] Built dropped (3.4s)
info: dropped.lean:106:0: 'Language.Kernel.Among.more' depends on axioms: [propext, Classical.choice, Quot.sound]
info: dropped.lean:107:0: 'Language.Kernel.dropped' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2371/2457] Built renamed (3.5s)
info: renamed.lean:208:0: 'Language.Kernel.Typed.called' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2379/2457] Built normal_forms (9.0s)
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
ℹ [2381/2457] Built nested_example (4.8s)
info: nested_example.lean:270:0: 'Language.Kernel.Forest.tree_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_example.lean:271:0: 'Language.Kernel.Forest.row_computes_more' depends on axioms: [propext, Classical.choice, Quot.sound]
info: nested_example.lean:272:0: 'Language.Kernel.Forest.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2385/2457] Built sound (6.0s)
info: sound.lean:736:0: 'Language.Kernel.Typed.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2389/2457] Built shortcuts (1.9s)
info: shortcuts.lean:110:0: 'Language.Kernel.Stands.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2397/2457] Built chains (3.4s)
info: chains.lean:563:0: 'Language.Kernel.Chain.recursor_applied' depends on axioms: [propext, Classical.choice, Quot.sound]
info: chains.lean:592:0: 'Language.Kernel.Declarable.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2401/2457] Built counts_computed (3.7s)
warning: counts_computed.lean:149:0: automatically included section variable(s) unused in theorem `Language.Kernel.Counts.given_counts`:
  has
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit has in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
info: counts_computed.lean:341:0: 'Language.Kernel.Counts.In.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2402/2457] Built promised (3.1s)
info: promised.lean:250:0: 'Language.Kernel.World.Grew.typed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2407/2457] Built texts (4.7s)
info: texts.lean:326:0: 'Language.Kernel.Chain.joining_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: texts.lean:327:0: 'Language.Kernel.Chain.comparing_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2409/2457] Built links_stand (4.2s)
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
ℹ [2411/2457] Built equals (3.5s)
info: equals.lean:253:0: 'Language.Kernel.Equals.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2415/2457] Built equality_stands (2.9s)
info: equality_stands.lean:103:0: 'Language.Kernel.Equating.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2417/2457] Built quotients (4.6s)
info: quotients.lean:272:0: 'Language.Kernel.Quotiented.lifted_given' depends on axioms: [propext, Classical.choice, Quot.sound]
info: quotients.lean:273:0: 'Language.Kernel.Quotiented.induced_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2419/2457] Built opened_types (4.6s)
warning: opened_types.lean: imports `Mathlib.Logic.Equiv.Fin.Basic` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: opened_types.lean:216:0: 'Language.Kernel.Branching.Opening.Said.block_right' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2421/2457] Built realised (4.8s)
info: realised.lean:686:0: 'Language.Kernel.Branching.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2427/2457] Built quotients_stand (3.6s)
info: quotients_stand.lean:117:0: 'Language.Kernel.Parting.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2431/2457] Built own_types (5.9s)
info: own_types.lean:810:0: 'Language.Kernel.Branching.itself_stays' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2433/2457] Built openings (2.2s)
warning: openings.lean: imports `Mathlib.Data.Fintype.Sort` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: openings.lean:263:0: 'Language.Kernel.Branching.Text.opening_said' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2435/2457] Built containers_example (2.9s)
info: containers_example.lean:119:0: 'Language.Kernel.Shelves.stands' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2437/2457] Built patterns_stand (4.7s)
info: patterns_stand.lean:564:0: 'Language.Kernel.Pattern.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2443/2457] Built patterns_example (7.3s)
warning: patterns_example.lean:84:60: This simp argument is unused:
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
warning: patterns_example.lean:103:60: This simp argument is unused:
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
warning: patterns_example.lean:138:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:139:12: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:157:68: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:160:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:161:0: 'Language.Kernel.some_of_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:163:60: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:175:15: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:180:49: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:181:0: 'Language.Kernel.list_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:183:60: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:195:15: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:200:49: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:201:0: 'Language.Kernel.tree_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:203:60: This simp argument is unused:
  pair

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:219:49: This simp argument is unused:
  pair

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:305:0: 'Language.Kernel.rose_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:435:0: 'Language.Kernel.founded_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:436:0: 'Language.Kernel.founded_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:437:0: 'Language.Kernel.spread_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:438:0: 'Language.Kernel.spread_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:511:0: 'Language.Kernel.alike_right' depends on axioms: [propext, Classical.choice, Quot.sound]
info: patterns_example.lean:512:0: 'Language.Kernel.alike_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2445/2457] Built opened_patterns (2.2s)
info: opened_patterns.lean:170:0: 'Language.Kernel.Pattern.Opens.freed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: opened_patterns.lean:199:0: 'Language.Kernel.list_opens' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2447/2457] Built chained (7.1s)
info: chained.lean:745:0: 'Language.Kernel.World.Linked.grounded' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2449/2457] Built moved (3.0s)
info: moved.lean:137:0: 'Language.Kernel.World.Linked.placed' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2451/2457] Built world_consistent (7.1s)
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
ℹ [2453/2457] Built vouched_example (2.9s)
info: vouched_example.lean:57:0: 'Language.Kernel.worded_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
⚠ [2455/2457] Built counted_example (10s)
warning: counted_example.lean:67:12: This simp argument is unused:
  counts_kept

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:68:12: This simp argument is unused:
  counts_kept

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:79:60: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:112:17: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:114:49: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, count_]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:120:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:128:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:133:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:136:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:144:15: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:166:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:174:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:181:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:189:40: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, known (id := 5) (by decide) rfl]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:191:19: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:197:19: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:201:40: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, known (id := 6) (by decide) rfl, known (id := 7) (by decide) rfl]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:280:60: This simp argument is unused:
  tallied

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: counted_example.lean:452:0: 'Language.Kernel.counted_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
```

## What Lean 4.34.1 prints of the folder's files

No error and no `sorry` in any of the modules, the checker's among them. The folder's own files print no warning; 54 of the checker's modules do, which are left out here.

```
'Language.Kernel.World.Came.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
'Language.Kernel.InRow.function' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.InRow.ranked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.headers_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.fields_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Pattern.levelled_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.LicensedBlock.links_right' depends on axioms: [propext, Quot.sound]
'Language.Kernel.LicensedBlock.pattern_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Pattern.written_writes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.Typed.called' depends on axioms: [propext, Quot.sound]
```
