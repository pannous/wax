# The build of `wax/proofs/consistency`, from a clean folder

The files of the folder at commit `4e7e50e`, copied to an empty folder without `.lake`; Lean 4.38.0-rc2 from its release; MetaLean at `de4f46d81236ec78795c6b1ee953a30e05d3a25b` and Mathlib at the commit its manifest names. MetaLean is built from source, the 1042 modules of Mathlib and its packages come from Mathlib's cache (`https://cache.mathlib.org`).

| Command | Exit code |
|---|---|
| `lake build` (2427 jobs) | 0 |
| `python3 take_rules.py --check` | 0 |
| `lean` 4.34.1 on `came_promises.lean` and `came_linked.lean`, `import history` in the place of `import rules_taken`, and on the 204 modules they stand on | 0 each |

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

## What Lean 4.34.1 prints of the two modules of `World.Came`

`history.lean` and all it imports, from `wax/proofs/language`, with the forms of `checker.wax` exported by the compiler of this tree, and `links`, `parametric`, `equated`, `linked` beside them: 206 modules, each compiled, none with an error or a `sorry`. The two themselves, without a warning:

```
'Language.Kernel.World.Came.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Language.Kernel.World.Came.quotient_kept' depends on axioms: [propext]
```

The modules of `wax/proofs/language` give these warnings, which are no part of the folder built here:

```
adding.lean:79:394: warning: This simp argument is unused:
admitting.lean:38:143: warning: Variable name `there` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
belonging.lean:91:11: warning: `List.getElem_inj` has been deprecated: Use `List.Nodup.getElem_inj` instead
big_sizes.lean:151:316: warning: This simp argument is unused:
big_sizes.lean:156:316: warning: This simp argument is unused:
block_names.lean:14:0: warning: try 'simp' instead of 'simpa'
block_ready.lean:152:31: warning: Variable name `h` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
bound_locals.lean:112:161: warning: try 'simp' instead of 'simpa'
cased.lean:168:6: warning: try 'simp' instead of 'simpa'
cased.lean:168:6: warning: try 'simp' instead of 'simpa'
cased.lean:168:6: warning: try 'simp' instead of 'simpa'
cased.lean:168:6: warning: try 'simp' instead of 'simpa'
cased.lean:168:6: warning: try 'simp' instead of 'simpa'
cased.lean:170:6: warning: try 'simp' instead of 'simpa'
cased.lean:170:6: warning: try 'simp' instead of 'simpa'
cased.lean:170:6: warning: try 'simp' instead of 'simpa'
cased.lean:170:6: warning: try 'simp' instead of 'simpa'
cased.lean:170:6: warning: try 'simp' instead of 'simpa'
cased.lean:105:5: warning: Variable name `block_is` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
cased.lean:105:49: warning: Variable name `written` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
changing.lean:170:8: warning: Variable name `count` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
concluding.lean:396:8: warning: `List.take_succ` has been deprecated: Use `List.take_add_one` instead
counted.lean:146:202: warning: try 'simp' instead of 'simpa'
definitional.lean:427:28: warning: Variable name `whole` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
depending.lean:335:180: warning: `if_true` has been deprecated: Use `ite_true` instead
enrolled.lean:178:20: warning: `if_true` has been deprecated: Use `ite_true` instead
enrolled.lean:235:63: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
enrolled.lean:235:117: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
enrolled.lean:235:173: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
enrolled.lean:235:250: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
enrolled.lean:238:69: warning: try 'simp' instead of 'simpa'
enrolled.lean:240:69: warning: try 'simp' instead of 'simpa'
entering_blocks.lean:184:6: warning: try 'simp' instead of 'simpa'
equalled.lean:97:158: warning: try 'simp' instead of 'simpa'
equalled.lean:97:158: warning: try 'simp' instead of 'simpa'
equalled.lean:97:158: warning: try 'simp' instead of 'simpa'
equalled.lean:97:158: warning: try 'simp' instead of 'simpa'
equalled.lean:101:108: warning: try 'simp' instead of 'simpa'
equalled.lean:101:108: warning: try 'simp' instead of 'simpa'
equalled.lean:105:132: warning: try 'simp' instead of 'simpa'
equalled.lean:105:132: warning: try 'simp' instead of 'simpa'
expanding.lean:88:79: warning: Variable name `h` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
expanding.lean:378:30: warning: This simp argument is unused:
expanding.lean:379:75: warning: This simp argument is unused:
filling.lean:51:111: warning: try 'simp' instead of 'simpa'
filling.lean:113:96: warning: try 'simp' instead of 'simpa'
filling.lean:113:112: warning: try 'simp' instead of 'simpa'
filling.lean:113:128: warning: try 'simp' instead of 'simpa'
filling.lean:113:144: warning: try 'simp' instead of 'simpa'
filling.lean:113:160: warning: try 'simp' instead of 'simpa'
filling.lean:148:260: warning: try 'simp' instead of 'simpa'
filling.lean:161:88: warning: This simp argument is unused:
framed.lean:66:60: warning: This simp argument is unused:
gathering.lean:12:47: warning: Variable name `long` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
gathering.lean:113:0: warning: try 'simp' instead of 'simpa'
gathering.lean:114:0: warning: try 'simp' instead of 'simpa'
gathering.lean:233:216: warning: This simp argument is unused:
gathering.lean:249:243: warning: This simp argument is unused:
given_ids.lean:70:39: warning: This simp argument is unused:
given_ids.lean:70:54: warning: This simp argument is unused:
given_types.lean:135:27: warning: Variable name `types` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
headed_block.lean:44:20: warning: Variable name `easy` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
headed_block.lean:97:18: warning: Variable name `easy` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
heading.lean:207:292: warning: This simp argument is unused:
held_once.lean:48:99: warning: This simp argument is unused:
inducting.lean:44:57: warning: Variable name `type` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
inducting.lean:140:82: warning: try 'simp' instead of 'simpa'
inducting.lean:144:172: warning: try 'simp' instead of 'simpa'
inducting.lean:144:188: warning: try 'simp' instead of 'simpa'
inducting.lean:152:168: warning: try 'simp' instead of 'simpa'
inducting.lean:160:164: warning: try 'simp' instead of 'simpa'
inducting.lean:160:181: warning: try 'simp' instead of 'simpa'
inducting.lean:173:260: warning: try 'simp' instead of 'simpa'
inducting.lean:182:211: warning: try 'simp' instead of 'simpa'
inducting.lean:182:228: warning: try 'simp' instead of 'simpa'
inducting.lean:194:97: warning: try 'simp' instead of 'simpa'
inducting.lean:195:98: warning: try 'simp' instead of 'simpa'
inducting.lean:195:115: warning: try 'simp' instead of 'simpa'
inducting.lean:205:128: warning: try 'simp' instead of 'simpa'
inducting.lean:218:57: warning: try 'simp' instead of 'simpa'
inducting.lean:225:39: warning: try 'simp' instead of 'simpa'
inducting.lean:226:39: warning: try 'simp' instead of 'simpa'
inducting.lean:227:57: warning: try 'simp' instead of 'simpa'
inducting.lean:228:60: warning: try 'simp' instead of 'simpa'
inducting.lean:231:45: warning: try 'simp' instead of 'simpa'
inducting.lean:231:249: warning: try 'simp' instead of 'simpa'
inducting.lean:232:9: warning: try 'simp' instead of 'simpa'
inducting.lean:232:25: warning: try 'simp' instead of 'simpa'
judging.lean:28:94: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
judging.lean:28:192: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
making_all.lean:129:51: warning: Variable name `easy` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
memories.lean:109:15: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
memories.lean:110:15: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
memories.lean:110:27: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
memories.lean:298:0: warning: automatically included section variable(s) unused in theorem `Language.Kernel.Entered.added`:
memories.lean:305:0: warning: automatically included section variable(s) unused in theorem `Language.Kernel.Entered.replaced`:
memories.lean:558:8: warning: Variable name `keying` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
memories.lean:584:19: warning: `List.getElem_inj` has been deprecated: Use `List.Nodup.getElem_inj` instead
memories.lean:577:0: warning: automatically included section variable(s) unused in theorem `Language.Kernel.Got.one`:
memories.lean:596:8: warning: Variable name `keying` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
memories.lean:626:8: warning: Variable name `keying` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
multiplying.lean:38:144: warning: Variable name `within` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
multiplying.lean:86:18: warning: This simp argument is unused:
new_lists.lean:252:0: warning: try 'simp' instead of 'simpa'
new_lists.lean:253:0: warning: try 'simp' instead of 'simpa'
new_lists.lean:254:0: warning: try 'simp' instead of 'simpa'
new_lists.lean:255:0: warning: try 'simp' instead of 'simpa'
parametered.lean:95:175: warning: try 'simp' instead of 'simpa'
parametered.lean:96:231: warning: This simp argument is unused:
parametered.lean:96:244: warning: This simp argument is unused:
parameters.lean:41:10: warning: `List.take_succ` has been deprecated: Use `List.take_add_one` instead
passing.lean:111:27: warning: This simp argument is unused:
passing.lean:111:79: warning: This simp argument is unused:
projecting.lean:62:31: warning: Variable name `objects` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
projecting.lean:62:55: warning: Variable name `value` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
quotient_building.lean:31:15: warning: `List.getElem?_inj` has been deprecated: Use `List.Nodup.getElem?_inj` instead
quotient_parts.lean:127:29: warning: Variable name `depth` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
readied.lean:42:54: warning: try 'simp' instead of 'simpa'
readied.lean:67:47: warning: try 'simp' instead of 'simpa'
readied.lean:67:63: warning: try 'simp' instead of 'simpa'
readied.lean:67:79: warning: try 'simp' instead of 'simpa'
readied.lean:83:180: warning: try 'simp' instead of 'simpa'
recursor_told.lean:176:108: warning: Variable name `shown` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
recursors_all.lean:146:109: warning: This simp argument is unused:
recursors_told.lean:106:79: warning: try 'simp' instead of 'simpa'
recursors_told.lean:126:125: warning: try 'simp' instead of 'simpa'
recursors_told.lean:126:141: warning: try 'simp' instead of 'simpa'
reducing.lean:27:19: warning: Variable name `low` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
removing.lean:11:103: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
removing.lean:15:11: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
removing.lean:18:56: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
removing.lean:21:10: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
removing.lean:21:25: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
removing.lean:22:10: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
removing.lean:22:25: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
removing.lean:28:8: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
removing.lean:30:10: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
removing.lean:30:25: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
removing.lean:31:10: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
removing.lean:31:25: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
removing.lean:32:8: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead
retyped.lean:46:23: warning: `List.getElem?_inj` has been deprecated: Use `List.Nodup.getElem?_inj` instead
rooted.lean:169:152: warning: Variable name `id` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
rules_told.lean:11:0: warning: try 'simp' instead of 'simpa'
spans_kept.lean:102:11: warning: Variable name `rest` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
spans_kept.lean:105:11: warning: Variable name `rest` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
spelling.lean:89:16: warning: Variable name `xs` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
spelling.lean:132:318: warning: This simp argument is unused:
stands.lean:31:97: warning: Variable name `address` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
stating.lean:75:12: warning: `List.take_succ` has been deprecated: Use `List.take_add_one` instead
stating.lean:75:12: warning: `List.take_succ` has been deprecated: Use `List.take_add_one` instead
stating.lean:75:12: warning: `List.take_succ` has been deprecated: Use `List.take_add_one` instead
stepping.lean:37:225: warning: This simp argument is unused:
supposing.lean:64:54: warning: try 'simp' instead of 'simpa'
supposing.lean:81:79: warning: try 'simp' instead of 'simpa'
supposing.lean:81:95: warning: try 'simp' instead of 'simpa'
supposing.lean:81:111: warning: try 'simp' instead of 'simpa'
supposing.lean:98:262: warning: try 'simp' instead of 'simpa'
texting.lean:203:39: warning: This simp argument is unused:
written_terms.lean:12:0: warning: try 'simp' instead of 'simpa'
```
