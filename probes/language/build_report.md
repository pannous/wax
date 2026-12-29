# The build of `wax/proofs/consistency`, from a clean folder

The files of the folder, copied to an empty folder without `.lake`; Lean 4.38.0-rc2 from its release; MetaLean at `de4f46d81236ec78795c6b1ee953a30e05d3a25b` and Mathlib at the commit its manifest names. MetaLean is built from source, the 1042 modules of Mathlib and its packages come from Mathlib's cache (`https://cache.mathlib.org`).

| Command | Exit code |
|---|---|
| `lake build` (2427 jobs) | 0 |
| `python3 take_rules.py --check` | 0 |

## What a search of the sources finds

`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, `implemented_by`, `extern`, `ofReduceBool`, `skipKernelTC`, each as a word, in the folder's Lean files and in `rules.lean`, `growing.lean`, `blocks.lean`, `recursing.lean`, `history.lean`: no `sorry`, no `native_decide`, no declared axiom. The word `axiom` stands three times, in `promised.lean:8` in a comment and in `world_consistent.lean:17` and `:18` as MetaLean's own `Entry.axiom`: an environment of the modelled theory, not an axiom of Lean's.
In MetaLean outside `Checker/`: one `axiom`, `exists_inaccessibles` (`SetTheory/Cardinal/Inaccessible.lean:48`), no `sorry`, no `native_decide`.

## What `lake build` prints of the folder's files

Every `#print axioms` line and every warning, as printed; lines of modules built without a word are left out.

```
ℹ [2343/2427] Built sound (7.8s)
info: sound.lean:736:0: 'Language.Kernel.Typed.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2347/2427] Built shortcuts (2.0s)
info: shortcuts.lean:110:0: 'Language.Kernel.Stands.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2355/2427] Built counts_computed (4.9s)
warning: counts_computed.lean:149:0: automatically included section variable(s) unused in theorem `Language.Kernel.Counts.given_counts`:
  has
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit has in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
info: counts_computed.lean:341:0: 'Language.Kernel.Counts.In.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2357/2427] Built chains (5.6s)
info: chains.lean:563:0: 'Language.Kernel.Chain.recursor_applied' depends on axioms: [propext, Classical.choice, Quot.sound]
info: chains.lean:592:0: 'Language.Kernel.Declarable.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2361/2427] Built promised (3.7s)
info: promised.lean:250:0: 'Language.Kernel.World.Grew.typed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2362/2427] Built texts (7.7s)
info: texts.lean:326:0: 'Language.Kernel.Chain.joining_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: texts.lean:327:0: 'Language.Kernel.Chain.comparing_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2365/2427] Built links_stand (5.8s)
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
ℹ [2367/2427] Built equals (5.0s)
info: equals.lean:253:0: 'Language.Kernel.Equals.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2371/2427] Built equality_stands (2.7s)
info: equality_stands.lean:103:0: 'Language.Kernel.Equating.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2373/2427] Built quotients (4.3s)
info: quotients.lean:272:0: 'Language.Kernel.Quotiented.lifted_given' depends on axioms: [propext, Classical.choice, Quot.sound]
info: quotients.lean:273:0: 'Language.Kernel.Quotiented.induced_given' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2395/2427] Built normal_forms (9.7s)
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
ℹ [2399/2427] Built branches (5.0s)
info: branches.lean:1055:0: 'Language.Kernel.Branching.recursor_given' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2405/2427] Built quotients_stand (2.4s)
info: quotients_stand.lean:117:0: 'Language.Kernel.Parting.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2409/2427] Built patterns_stand (4.6s)
info: patterns_stand.lean:614:0: 'Language.Kernel.Pattern.all_stand' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2415/2427] Built patterns_example (3.6s)
warning: patterns_example.lean:54:60: This simp argument is unused:
  both

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:64:15: This simp argument is unused:
  both

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_singleton] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:69:49: This simp argument is unused:
  both

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:71:60: This simp argument is unused:
  either

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:81:15: This simp argument is unused:
  either

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:85:49: This simp argument is unused:
  either

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:98:68: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:101:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:104:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:105:12: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:121:68: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:124:51: This simp argument is unused:
  some_of

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:125:0: 'Language.Kernel.some_of_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:127:60: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:137:15: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:142:49: This simp argument is unused:
  list

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:143:0: 'Language.Kernel.list_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:145:60: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:155:15: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:160:49: This simp argument is unused:
  tree

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:161:0: 'Language.Kernel.tree_right' depends on axioms: [propext, Classical.choice, Quot.sound]
warning: patterns_example.lean:163:60: This simp argument is unused:
  pair

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: patterns_example.lean:177:49: This simp argument is unused:
  pair

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: patterns_example.lean:258:0: 'Language.Kernel.rose_right' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2417/2427] Built chained (8.5s)
info: chained.lean:744:0: 'Language.Kernel.World.Linked.grounded' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [2419/2427] Built moved (3.0s)
info: moved.lean:134:0: 'Language.Kernel.World.Linked.placed' depends on axioms: [propext, Classical.choice, Quot.sound]
⚠ [2421/2427] Built world_consistent (6.8s)
warning: world_consistent.lean:19:29: Variable name `sane` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _sane

Note: This linter can be disabled with `set_option linter.unusedVariables false`
info: world_consistent.lean:182:0: 'Language.Kernel.World.Grew.vouched_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: world_consistent.lean:417:0: 'Language.Kernel.consistent_world' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
info: world_consistent.lean:432:0: 'Language.Kernel.consistent_world_plain' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
ℹ [2423/2427] Built vouched_example (3.3s)
info: vouched_example.lean:57:0: 'Language.Kernel.worded_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
⚠ [2425/2427] Built counted_example (8.1s)
warning: counted_example.lean:65:12: This simp argument is unused:
  counts_kept

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:66:12: This simp argument is unused:
  counts_kept

Hint: Omit it from the simp argument list.
  [apply] simp [Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:75:60: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:106:17: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:108:49: This simp argument is unused:
  int

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, count_]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:114:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:120:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:125:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:128:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:136:15: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:156:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:163:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:170:17: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:178:40: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, known (id := 5) (by decide) rfl]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:180:19: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:185:19: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons, List.not_mem_nil, or_false] at among

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:189:40: This simp argument is unused:
  row

Hint: Omit it from the simp argument list.
  [apply] simp [Term.uses, known (id := 6) (by decide) rfl, known (id := 7) (by decide) rfl]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
warning: counted_example.lean:262:60: This simp argument is unused:
  tallied

Hint: Omit it from the simp argument list.
  [apply] simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
info: counted_example.lean:376:0: 'Language.Kernel.counted_proves_no_falsehood' depends on axioms: [propext,
 Cardinal.exists_inaccessibles,
 Classical.choice,
 Quot.sound]
Build completed successfully (2427 jobs).
exit 0
```
