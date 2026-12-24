# The simplify plan: every unification, cleanup and removal found in wax  

One list of what can be unified, generalized or deleted, for workers to take item by item. Every figure is an  
estimate from reading; the branch that does an item measures it. Lines named are where the code stood when the item  
was written: grep the function name, not the number. Paths are under `wax/` unless they start with `lib/`, `test/`,  
`scripts/` or `notes/`.  

How to read an item:  
- **Now**: the special cases or copies, with their places.  
- **Becomes**: the one mechanism that replaces them.  
- **Net**: estimated net lines by layer (core, kernel, types, sugar, extensions, lib, scripts); negative is saved.  
- **Needs**: what must land first. **Tests**: the areas to run (`bash test/wax/run.sh --wait <area>…`).  
- **Size**: small (under an hour, one worker, the standing OK where it is a shrink) or big (its own branch and lane).  
- **OTW n**: step n of the one-type-world roadmap already covers it; take it there, not here.  
- **owner** (the tables' last column): the session that builds the item. An empty cell is open: a worker whose list  
  is done takes the next open item by rank and writes its name there.  

Rules that hold for every item: a kernel or core change beyond a pure shrink goes to the interviewer first; a name  
used in two files is renamed with `wax rename` and the fleet told; no item brings an old shape back.  

## Index, by net lines saved per risk  

Small items first (low risk, do now), then big ones. Within each block the best ratio is on top.  

| id | what | net | risk | size | owner |  
|---|---|---|---|---|---|  
| S46 | kernel twins: one name for one fold | −6 kernel | low | small |  |  
| S11 | hex and base parsing once | −5 | low | small |  |  
| S12 | one escape table, read both ways | −3 | low | small |  |  
| S14 | one definer / several candidates, one helper | +2 | low | dropped | |  
| S50 | helpers only the provers use leave the kernel | −9 kernel | low | small |  |  
| S53 | types words written again in lib | −5 | low | small |  |  
| S15 | Scope copied by one helper | 0 | low | small |  |  
| S20 | rule-engine small copies | −2 | low | small |  |  
| S22 | brackets and separators spelled once | −15 | med | small |  |  
| S25 | one address cast word | −4 | low | small | wax-t4e-port, partly done on module-format-once: the native duplicates only |  
| S26 | prover twins over Building and Sums | −17 | med | small | wax-int-split |  
| S28 | measured recursion and `for` share the count walk | −20 | med | small, waits for the roadmap's fact-in-scope step |  |  
| S29 | going under a binder once | −6 | med | dropped: 0 net, kernel +2 |  |  
| S48 | one way into a function type's binders | −15 kernel | med | small |  |  
| S56 | one recursor call builder | −8 kernel | med | small |  |  
| S49 | the judgement cache is a Memory | −7 kernel | med | small |  |  
| S55 | Numbers reads the literals' truth | −6 kernel | med | small |  |  
| S54 | WASI calls declared one way | −9 types | med | small |  |  
| S30 | the function being typed, held once | −6 | med | small | wax-int-split |  
| S32 | one trial of typing that leaves nothing behind | −3 | med | small | dropped |  
| S33 | `where script` is an annotation guard | −10 | med | small | wax-worker-5 |  
| S34 | sugar a plain word replaces | −8 sugar | low-med | small | skipped: one rule for `type of`/`effects of`/`axioms of` would match any `word of`; `to`/`..` as functions risk loops and the compiler's own source. trait/reflexivity aliases done on simplify-sugar (−4) |  
| S35 | enum helper rules with twin arms | −5 | med | small | skipped: −1 net at medium risk |  
| S36 | `circumfix` is a row of the declaring table | −4 | low-med | small | wax-worker-5, after a seed refresh: needs Fixity.Circumfix in the types module |  
| S38 | the grammar is a parameter of the read | −5 | low | small | skipped: language.grammar is read engine-wide, so passing it down is not small |  
| S39 | the script's shown value is a fact, not a Prim | −5 | low | small | skipped: the `@shown` annotation is lost on the compiled-module path, and it saves 0 lines |  
| S40 | same name, two meanings: renames | 0 | low | small |  |  
| S41 | comments that tell history, orphans, stale markers | −20 | none | small | wax-worker-4 |  
| S42 | scripts: dead ones, `.warp` names, warp paths | −80 scripts | low | small |  |  
| S43 | test harness: one program runner, one tree path | −45 | low | small |  |  
| S45 | notes: counts and dead names | −70 notes | low | small |  |  
| B1 | lib's `.warp` leftovers | up to −260 lib | low | small, a decision | wax-worker-4 |  
| B3 | elaboration and effects are pulled | +5 (the plan's own −10, +15) | dropped as a shrink: it grows the core; only a measured compile-time win could bring it back |  |  
| B6 | records are blocks when declared (OTW 6) | −60 | med | big |  |  
| B7 | the GC list runtime in plain wax | ≈−5 to −10 | dropped: the raw helpers are 25 lines (lists.wax add, pop, slice, item get and set), their wax twin is as long; equality.wax's record, enum and list walks are per type, which plain wax could write only with a deriving mechanism it lacks |  |  
| B8 | the emitter reads types | −150 to −250 | med | big, not audited |  |  
| B9 | one packed form of a compiled unit | ≈−15 extensions | dropped: the two writers already share file_entry and file_brought; the warm state's own entries (standard words, lowered modules, placed files) stay, only ≈15 lines of glue would go |  |  
| B10 | typing in one pass | −90 to −120 | high | big |  |  
| B11 | a persistent environment instead of take-backs | −86 | dropped: ids are log places never given twice, so a take-back marks, never drops; layering keeps taken_back and adds layered access to six maps (≈0 net, slower); the holes' trail has the same shape |  |  
| B12 | one compile value; hooks in one place | −40 | dropped: ≈0 net, the fields are read where no Language or Build is held (typing, errors' 12 callers) |  |  
| B14 | law and proof handling leaves the rule stage | 0 (core −35, extensions +35) | dropped: a move, no shrink, and it needs B12's hook, dropped |  |  
| B15 | conversions are declared functions | −5 (core −25, types +20) | dropped: under −10 by the plan's own figure, and it needs the subset structure |  |  
| B16 | one lookup for primitives | −20 | dropped: ≈−3, each `if` becomes one row; the builders are emitter functions the kernel cannot name |  |  
| B17 | int's operators declared once | −30 | med | big, waits for exact-int-run (after one-type-world) |  |  
| B18 | facts are looked up by number | 0, speed | low | big, not audited |  |  
| B19 | identity by number from bind on | −60 to −90 | high | big |  |  
| B20 | one runner for tests | ≈−8 scripts | dropped: compile.sh ran, test_self.sh self_built_ran and test_native.sh native_ran are 3 lines each, one runner with a compiler or native option saves ≈8; the in-process `wax test` is a feature, no shrink |  |  
| B26 | one rebuild of a term's parts in the kernel | measured: kernel ≈−14 | high | big, interviewer: placed_all, bound_from, with_levels lose their 5 rebuild arms each, rebuilt +9; contained and replaced enter a hypothesis per binder, a second shape (≈−8 with its own helper); a closure per part in the hottest walk |  |  
| B27 | the kernel names no library word | −45 kernel | high | big, interviewer |  |  
| B28 | the built-in types are enums of the types module | large | high | big, interviewer |  |  
| B22 | sum normal forms once | −40 | high | big, not audited |  |  
| B23 | core names no library word | 0 to −30 | high | big, not audited |  |  
| B24 | raw words and `use` read from declarations | −15 | med | big, not audited |  |  
| B25 | step notes of finished theory work | up to −280 notes | low | small, a decision |  |  

## Small items  

### S11. Hex and base parsing once  
- **Now**: core/parse/atoms.wax `digits_value`, lib/text.wax `hex_value`, lib/math.wax `from_base`.  
- **Becomes**: `from_base(t, base)` in types/numbers.wax; lib calls it now, the reader after a seed refresh.  
- **Net**: lib −3, core −2, types +0. **Tests**: hex_page, numbers_written. **Size**: small, two landings.  

### S12. One escape table, read both ways  
- **Now**: the reader reads `\e \0 \x.. \u{..}` (core/parse/atoms.wax:15-17, :214-231); `escaped` in  
  types/texts.wax:417 writes back only `\\ \" \n \t \r`.  
- **Becomes**: one letter-to-character table in texts.wax that both read.  
- **Net**: −3. **Tests**: string_page, interpolation, reader. **Size**: small. See "Bugs to probe" 6.  

### S14. One definer or several candidates, one helper  
- **Dropped**: built, the sites differ more than they share and the helper nets core +2.  
- **Now**: "one definer gives `DEFINED_AT`, several give `CANDIDATES`" built by hand at core/analyze/types.wax:643-644,  
  modules.wax:59-60, scope.wax:538, dispatch.wax:285, function_values.wax:77, :178, :191, calls.wax:409.  
- **Becomes**: `function_named(word, at, definers)`.  
- **Net**: core −5. **Tests**: modules, overloading, functions_calls. **Size**: small.  

### S15. Scope copied by one helper  
- **Now**: `Scope` rebuilt field by field in core/analyze/names.wax:26 `within`, scope.wax:366 `declaring`, :437  
  `lettered`, and :350 `looped_scope`, which passes four of the five fields.  
- **Becomes**: one copy-with on `Scope` the four use.  
- **Net**: 0. **Tests**: letters, loops. **Size**: small.  

### S20. Rule-engine small copies  
- `True()`, `False()`, `Empty()` spelled beside types/nodes.wax in rules/templates.wax:164-170.  
- **Net**: core −2. **Tests**: rules, reader, operators. **Size**: small.  

### S22. Brackets and separators spelled once  
- **Now**: nodes.wax:132-153 `opening`, `closing`, `separator_text` as three matches; `OPENERS`/`CLOSERS` in  
  core/parse/lexemes.wax:32-33 and again in extensions/usage/fix.wax:37-38; `SEPARATOR_ORDER`, `SEPARATOR_CHARS`,  
  `SEPARATORS_WRITTEN`, `BRACKETS` in parse/layout.wax:8-12. The comments at nodes.wax:36, :39 promise  
  `Bracket.Square as text` and `Separator.Comma as text`, which neither enum gives.  
- **Becomes**: `enum Separator` in looseness order with its spellings (`as int` is the looseness, `as text` the  
  spelling); one `BRACKET_PAIRS` text indexed by case.  
- **Net**: types −8, core −5, extensions −2. **Needs**: lands alone after a seed refresh (enum order).  
  **Tests**: reader, nodes, format through operators. **Size**: small.  

### S25. One address cast word  
- **Now**: `prim i32.wrap_i64` declared as a word of its own in types/memory_lists.wax:22, :87, memory_texts.wax:14,  
  numbers.wax:65, prelude.wax:250, extensions/native/c.wax:12 `pointer_at`.  
- **Becomes**: one word the others use. **Net**: types −3, extensions −1. **Tests**: native, memory builds.  
  **Size**: small.  

### S26. Prover twins over Building and Sums  
- **As built**: blocked: linear.wax's zero is `natural(numeral 0)` and lean_int's `natural(·count_zero)`, compared with `same`; choosing one zero is a decision.  
- **Now**: `zero_of`, `complete`, `sound` in prove/integers/lean_int.wax:33-36 and linear.wax:466-470;  
  `count_sums` (integers/counts.wax:47) and `int_sums` (linear.wax:456) build one Monoid; linear.wax:462-478 keeps  
  its own `law`, `law_equated`, `added`, `minus_of`, `summed`, `int_stated`, `truth_computed`.  
- **Becomes**: `Sums` holds a `Building` and uses lean_int's words; one `monoid_of`.  
- **Net**: extensions −17. **Needs**: check first that the two `zero_of` are the same term, not only equal after  
  computing (`normal` and `same_sum` compare by `same`). **Tests**: theory_arithmetic, theory_verify. **Size**: small.  

### S28. Measured recursion and `for` share the count walk  
- **Now**: core/analyze/recursion.wax:176-198 `measured_defined` and statements.wax:178-203 `walked_keeping` build  
  one count-recursor term (motive `k => Π(binders + [premise(k)]), result`, a zero case, a step case, applied to the  
  start and to `AT_MOST_SAME(start)`); only the premise differs. The `AT_MOST_TRANS` chain is written three times  
  (recursion.wax:211, :286; statements.wax:195), the `whole`/`smaller` pair twice (recursion.wax:208-209, :270-271).  
  `at_most_successor` (statements.wax:226-232) rebuilds n ≤ n+1 at every loop.  
- **Becomes**: one count walk taking the premise; n ≤ n+1 a theorem beside `AT_MOST_TRANS` in  
  kernel/counting.wax `measure_laws_declared`. Course-of-values recursion (courses.wax) stays its own scheme: it  
  computes on open values and needs no size functions.  
- **Net**: core −25, kernel +5. **Needs**: the follow-up "a fact in scope with its proof is written one way" of the  
  one-type-world roadmap touches the same lines: do them together. **Tests**: theory_measures, theory_statements,  
  loops, theory_nested. **Size**: small to medium.  

### S29. Going under a binder once  
- **Now**: fresh variable, recurse, abstract back, four times: core/analyze/terms.wax:258 `binder_headed`;  
  holes.wax:148-158 `bound_filled`/`filled_under`; unify.wax:133 `bodies_unified`; kernel/equal.wax:101  
  `bodies_equal`.  
- **Becomes**: `under(c, binder, domain, body, f)` in the kernel. **Net**: core −8, kernel +2.  
  **Needs**: the interviewer (kernel). **Tests**: theory_elaborate, theory. **Size**: small.  

### S30. The function being typed, held once  
- **Now**: `s.within` (core/analyze/types.wax:79; saved and restored at calls.wax:900-916), `f.typed_function`  
  (types.wax:220), `f.function` (types.wax:218; set at calls.wax:884), which only ever means "inside a function".  
- **Becomes**: `f.typed_function` alone; `obliged` (dispatch.wax:338) takes the frame.  
- **Net**: core −6. **Tests**: check, global_write, theory_statements. **Size**: small.  

### S32. One trial of typing that leaves nothing behind  
- **As built**: measured +1: `tried(s, step)` folds `trial_taken` and `trial_undone`, but the Trial class stays and `conforms` sets its key inside the step. Dropped.  
- **Now**: save, try, restore by hand at core/analyze/calls.wax:622-625 `conforms`, :701-703 `does_as`,  
  types.wax:402-403 `law_tried`; `Trial` (calls.wax:709) keeps a part of the state.  
- **Becomes**: `tried(s, step)`, shaped like `settled_if` (letters.wax:32), keeping all of what a step can write.  
- **Net**: core −3. **Tests**: trait_wanted, functions, laws_page. **Size**: small. See "Bugs to probe" 2.  

### S33. `where script` is an annotation guard  
- **Now**: core/rules/stages.wax:33-36, :102-105, :124, :340, :354, the field `Rule.fact` (language.wax:21) and  
  rules/termination.wax:25 serve one rule, sugar/calls.wax:15.  
- **Becomes**: `rule @script (Block …)` through the annotation mechanism the engine has. Engine code for one rule  
  each goes the same way: `comma_headed` (rules/stages.wax:73-78, for sugar/loops.wax:24) and `own_line`  
  (rules/lines.wax:25-30, for extensions/c/foreign.wax:75).  
- **Net**: core −20. **Tests**: rules, hello, loops, native. **Size**: small.  

### S34. Sugar a plain word replaces  
- `trait` (sugar/types.wax:25) is `Alias("trait", "class")` beside `struct` and `record`  
  (types/operators.wax:171, :179). Tests: trait_page.  
- `reflexivity => refl` (sugar/laws.wax:19) is a `word_aliases` row; an alias applies only where nothing defines  
  the name, so prove/goals.wax:55's own `reflexivity()` is untouched.  
- `type of`, `effects of`, `axioms of` (sugar/types.wax:4, :6, :7) are one rule,  
  `$word: Symbol of $x => Symbol("$word_of")($x)`.  
- `to` and `..` between two values (sugar/ranges.wax:4-5) are `to(from: int, last: int): Range` and `..` beside  
  `class Range` (types/prelude.wax:188); the open-ended rules stay. The untyped rule shadows  
  lib/units.wax:137 `to(q: Quantity, target: Quantity)` today. Tests: ranges, units.  
- Waiting on blocks as arguments: `unless` (sugar/conditions.wax:15; wiki/charged.md writes it as a function),  
  `implies` (:32), `??` (:49). `and`/`or` stay rules: the first part narrows the second.  
- To the interviewer, a wider meaning: `→` in a head (sugar/definitions.wax:6) as `Alias("→", "as")`.  
- **Net**: sugar −8, types +4. **Size**: small, one commit per bullet.  

### S35. Enum helper rules with twin arms  
- **Now**: in sugar/records.wax the `($case = $spelling)` and `$case: Symbol` arms have one body at :182-183,  
  :185-186, :193-194, :196-197, :204-205.  
- **Becomes**: one `case_bare` normalizer applied once in the enum rule (:153). **Net**: sugar −5.  
  **Tests**: enum_page, enum. **Size**: small.  

### S36. `circumfix` is a row of the declaring table  
- **Now**: core/parse/operator_table.wax:14, :72, :74, :94 test `CIRCUMFIX_WORD` apart from `declaring_words`  
  (types/operators.wax:145-150); the counts `#words == 6`, `#rest == 5`, `rest[1 .. 4]`, `words[2 .. 5]` (:76,  
  :93) hard-code the length of `precedence_above`.  
- **Becomes**: a `Declaring` row with `Fixity.Circumfix`; lengths read from the list. **Net**: core −4.  
  **Tests**: operator_page, operators. **Size**: small.  

### S38. The grammar is a parameter of the read  
- **Now**: core/pipeline.wax:140-146 `read_in` saves and restores `language.grammar` outside any `try`.  
- **Becomes**: the file's grammar is passed down; nothing to restore. **Net**: core −5.  
  **Tests**: modules, rules, hello. **Size**: small.  

### S39. The script's shown value is a fact, not a Prim  
- **Now**: sugar/calls.wax:15 wraps a script's last value in `Prim(shown, print(show(…)))`;  
  core/emit/emitter.wax:71-76 splits the program by that name; emit/primitives.wax:77 passes `SHOWN_VALUE` and  
  `READ_AS_IS` through.  
- **Becomes**: the rule's template writes a fact; the emitter reads it. **Net**: core −5.  
  **Tests**: hello, show. **Size**: small.  

### S40. Same name, two meanings: renames  
- In analyze: `result_given` (types.wax:199, calls.wax:832); `tested_reads` (types.wax:696, dispatch.wax:274);  
  `unboxed` (fits.wax:315, types.wax:699); `counted` (fits.wax:181, data.wax:34); `field_bound` (scope.wax:141,  
  :348); `part_typed` (calls.wax:325, matching.wax:223); `letters_filled` (fits.wax:96, scope.wax:397);  
  `names_type` (conditions.wax:211, scope.wax:234); `names_constant` (scope.wax:314, types.wax:724: also one fact  
  asked twice); `candidates_of` (calls.wax:493, :542); `within` (names.wax:26, types.wax:717); `named_in`  
  (declarations.wax:133, names.wax:28); `passed_types` (calls.wax:492, :741); `defined_in` (names.wax:30,  
  variables.wax:26).  
- In the front: `placed` (parse/lexemes.wax:91, operator_table.wax:117); `joined` (language.wax:73, :95,  
  parse/operators.wax:97); `declared_below` (stage.wax:451, parse/operators.wax:43); `annotated` (stage.wax:436,  
  parse/cascade.wax:186); `key_text` (nodes.wax:120, format.wax:49); `quoted` (errors.wax:44, parse/atoms.wax:140);  
  `escaped` (parse/atoms.wax:217, types/texts.wax:417); `line_told` (parse/raw.wax:17, pipeline.wax:69); `failed`  
  (parse/lexemes.wax:74, nodes.wax:189).  
- In lib: `value_text` (lib/template.wax:126, lib/toml.wax:154); two classes `Version` (lib/semver.wax,  
  lib/version.wax); `finished()` in lib/frames.wax, lib/host/native.wax, lib/timers.wax.  
- **Becomes**: one of each pair renamed with `wax rename`, the fleet told. **Net**: 0. **Tests**: the suite.  
  **Size**: small each; batch them between landings so no branch rebases over a rename.  

### S41. Comments that tell history, orphans, stale markers  
- Orphans and misplaced: core/pipeline.wax:147, :273; analyze/types.wax:46; compiler.wax:89-92 (cut-off fragments).  
- History words ("no longer", "Later", "today", "yet"): pipeline.wax:55; stage.wax:13-14; errors.wax:7, :9;  
  bindings.wax:71; a `(user …)` tag at kernel/forms.wax:6; card and DONE notes in nodes.wax:22-23, :28, :30-33; a  
  commented-out rule at sugar/definitions.wax:37.  
- Markers whose reason is gone: terms.wax:257 GUESS (a named kernel maker passes as a function value: it does);  
  inductives.wax:49 GUESS (a class is a one-case block: settled); inductives.wax:192 TODO on nested inductives  
  (kernel/nested.wax exists; close when the census shows Node defined).  
- A debt that may be paid: analyze/types.wax:26-27 says a function value read from a field cannot be called, so  
  analyze `use`s core.rules.typed; terms.wax:115 and :599 call one. If it holds for `KindRules`, seven analyze  
  files drop that `use` (part of B12).  
- Messages a user sees that say "yet" or "so far" or name a step: rules/lowering.wax:234, rules/patterns.wax:242,  
  emit/equality.wax:34, emit/values.wax:45-46, analyze/flow.wax:139, types.wax:672, scope.wax:328.  
- **Net**: −20, no code. The user's own comments and TODOs stay word for word. **Size**: small.  

### S42. Scripts: dead ones, `.warp` names, warp paths  
- No caller: scripts/library-page.sh (42 lines), scripts/startup-context.sh (25). Delete, or wire the first into  
  the landing check if the wiki's library page is still made by it.  
- Wax programs named `.warp`: scripts/wax-census.wax (441), scripts/wax-size.wax (55); rename, with the eight  
  references (test/wax/ratchet_census.sh, notes/agents/wax-owner.md, notes/agents/simplifier.md, test/test_lists.wax).  
- warp's store and an environment variable as an interface: scripts/lib/platform.sh:2-5 (`/workspace/warp-store`,  
  `$HOME/.cache/warp/compilers`, `WARP_COMPILER_STORE`); scripts/cloud-toolchain.sh:3, :21, :53, :56, :74 installs  
  into `$ROOT/warp`. Stale comments: scripts/lib/wax-beside.sh:57, refresh-seed.sh:93, coverage.sh:3, job-slot.sh:10;  
  `*.warp` globs in repeated-code.sh and coverage.sh:54-55 once B1 is decided.  
- The seed's path computed twice: scripts/refresh-seed.sh:26 and test/wax/compile.sh:16: one function in  
  scripts/lib/wax-beside.sh.  
- **Net**: scripts −80. **Needs**: the cloud suite reads cloud-toolchain.sh, so that part lands with a cloud run.  
  **Size**: small, the cloud part medium risk.  

### S43. Test harness: one program runner, one tree path  
- **Now**: test/wax/test_drawing.sh:7 `compiled`, :51 `headless` and test_sound.sh:42 `muted` are one helper;  
  test_drawing.sh repeats a four-line "X's words compile" check for seven modules; test_guarded.sh:4-6 and  
  test_job_slot.sh:6 compute the tree's path again; test/native/checks.sh is one file in a folder of its own.  
- **Becomes**: `program_run <name> <text>` beside `ran` in test/wax/compile.sh; a table loop for the seven modules;  
  `tree` set once in checks.sh, which moves into test/wax/.  
- **Net**: test scripts −45. **Tests**: drawing, sound, guarded, job_slot. **Size**: small. B20 is the large form.  

### S45. Notes: counts and dead names  
- notes/agents/lead.md and supervisor.md send the wiki workers to notes/OLD/wiki_pages.md, which is gone: those two  
  lines name its successor.  
- notes/kernel-length.md carries counts far from the tree.  
- **Net**: notes about −70. **Size**: small; each deletion is the note owner's call.  

### S46. Kernel twins: one name for one fold  
- Equal's header and refl terms (equality.wax:23-24) typed again in inductive.wax:248-254 `equality_checked`: one  
  `equal_shape(level, equality)`.  
- `!=(a: text, b: text)` (types/prelude.wax:110) is covered by the generic one at :114.  
- **Net**: kernel −6, types −1. **Needs**: the interviewer's nod (pure shrinks of the kernel).  
  **Tests**: theory, theory_nested, theory_recursors_wanted. **Size**: small.  

### S48. One way into a function type's binders  
- **Now**: kernel/inductive.wax:212-231 `Entered`, `Binders`, `binder_entered`, `binders_entered`, `binder_domain`,  
  `binder_body` (the last two take a checker they never read); kernel/recursors.wax:27-52 `Local`, `Opened`,  
  `opened` for the same job; nested.wax:133 `passed` is `instantiated_all(body_under(t, #given), given)`.  
- **Becomes**: `Local`/`opened` alone, no count meaning every binder. **Net**: kernel −15.  
  **Tests**: theory_recursors_wanted, theory_nested, theory. **Size**: small.  

### S49. The judgement cache is a Memory  
- **Now**: kernel/typing.wax:23-34 (`judged`, `judgements`, `earlier_judgement`) and the Checker fields at  
  environment.wax:388-390 repeat the hash-then-`same` lookup of `Memory` (environment.wax:362-373).  
- **Becomes**: a `Memory` of types. **Net**: kernel −7. **Tests**: theory wide, the verify wall time.  
  **Size**: small.  

### S50. Helpers only the provers use leave the kernel  
- **Now**: kernel/counting.wax `told` (:321), `told_equal` (:332), `ints_equal` (:319), `product_counts` (:305-308)  
  are called from prove/integers/ alone.  
- **Becomes**: they live in prove/integers. **Net**: kernel −9, extensions +9. **Tests**: theory_arithmetic.  
  **Size**: small.  

### S53. types words written again in lib  
- lib/map.wax:26 `copy(m)` has the signature of types/maps.wax:134: the lib one goes.  
- lib/time.wax:66 `padded` copies types/floats.wax:165 and adds negatives: one, in types.  
- One name, another meaning (rename, S40): lib/file.wax:113 `absolute_path` and types/system.wax:142;  
  lib/markdown.wax:218 `escaped`; lib/toml.wax:162 `float_text`; lib/image.wax:134 `zeros`.  
- **Net**: lib −5. **Tests**: maps, time. **Size**: small.  

### S54. WASI calls declared one way  
- **Now**: nine WASI rows in kernel/primitives.wax:33-41; three more through `prim foreign("wasi_snapshot_preview1",  
  …)` in types/host.wax:91-103; the module's name spelled again at primitives.wax:44, extensions/native/run.wax:66,  
  extensions/c/functions.wax:17.  
- **Becomes**: every WASI call through `foreign(WASI, …)` in types, the rows leaving the kernel; or, cheaper, the  
  three as rows. **Net**: types −9 or kernel −9. **Needs**: the interviewer picks. **Tests**: files, effects, native.  
  **Size**: small.  

### S55. Numbers reads the literals' truth  
- **Now**: `Numbers.truth`, `yes_case`, `no_case` (kernel/numbers.wax:28-37) always hold `e.literals`' values; two  
  `truth()` functions (compute.wax:84, numbers.wax:277); a local lambda named `ints_equal` at numbers.wax:214.  
- **Becomes**: one source. **Net**: kernel −6. **Tests**: theory_arithmetic, theory. **Size**: small.  

### S56. One recursor call builder  
- **Now**: four hand-written wrappers: `counted` (kernel/counting.wax:71), `listed` (:118), `int_split` (:323),  
  `truth_split` (logic.wax:37).  
- **Becomes**: `recursed(b, type, level, motive, arms, major)` reading `RecursorFacts` to bind each case's fields.  
- **Net**: kernel −8. **Tests**: theory, theory_arithmetic. **Size**: small.  

## Big items  

- Roadmap: typed literals by fact rules: the reader marks a literal, a sugar rule types it, so core names no types word  
  (TEXT_WORD, PATH_WORD); needs NO_HEAD for a lone typed hole, fact rules exempt from termination, a rule's output  
  dropping the fact.  

### B1. lib's `.warp` leftovers  
- **Now**: one file without a wax twin: lib/interpret.warp. No wax compile reads it.  
- **Becomes**: ported in plain wax, or deleted (git keeps it). A decision for the user.  
- **Net**: lib up to −260. **Size**: small, a decision.  

### B3. Elaboration and effects are pulled  
- **Now**: typing ends with eager passes over every typed function (core/analyze/types.wax `instances_entered`,  
  `obligations_entered`, `effects_written`, `conditions_computing`); `effects_written` asks `loop_ends` for every  
  `while`, which calls the linear prover.  
- **Becomes**: the roots pull: an obligation, a law or `by`, a type reading a value, `effects of`, a `!` claim, a  
  written module's exports. The entry is already recursive by key (terms.wax `callee_entered`).  
- **Net**: core −10, +15; the gain is compile time. **Needs**: nothing. **Tests**: effects,  
  theory_effects, modules, check, and the self-compile measure. **Size**: big.  

### B6. Records are blocks when declared (OTW 6)  
- **Now**: a record's word is an axiom filled later through `Fill` and `declared_together`  
  (kernel/environment.wax:204-289), asked for by `enums_entered` (core/analyze/types.wax:441, inductives.wax:34).  
- **Becomes**: `records_added` enters the block at the declaration. **Net**: kernel −40, core −20.  
  **Needs**: r1-one-unifier step 3. **Size**: big.  

### B7. The GC list runtime in plain wax  
- **Now**: `adding_function`, `popping_function`, `list_slicing_function` as raw instructions in  
  core/emit/lists.wax:42-63, and core/emit/equality.wax (97 lines); the memory build has the same runtime in plain  
  wax (types/memory_lists.wax).  
- **Becomes**: wax over the array and struct primitives in types/. **Net**: core −100, types +60.  
  **Needs**: the speed benchmarks before and after. **Tests**: lists, equality, native, self. **Size**: big.  

### B8. The emitter reads types  
- **Now**: core/emit/emitter.wax infers a layout bottom-up (`Code` carries it, an `if` joins its arms', `signed_fit`  
  answers "does it fit" beside analyze/fits.wax); equality picks by layout; two ways to take a value out of an `any`  
  (emit/emitter.wax:294-300, emit/functions.wax:71-86).  
- **Becomes**: `layout_of(value_type(n))` at each form; typing writes every conversion as a `Prim`; the emitter  
  refuses a form without its type.  
- **Net**: core −150 to −250, +20 in typing. **Needs**: best after B6. **Tests**: the suite; every missing fact  
  shows as a refusal. **Size**: big.  

### B9. One packed form of a compiled unit  
- **Now**: the warm state (extensions/warm.wax) and a module's wax section (extensions/wasm/modules.wax) are one  
  thing written by two writers; the held types module is read a third way (compiler.wax, wasm/library.wax).  
- **Becomes**: the warm state is the wax section of the held library module: one writer, one bringer.  
- **Net**: extensions −100 to −150. **Needs**: lands alone right after a seed refresh. **Tests**: hello, self,  
  modules, native. **Size**: big.  

### B10. Typing in one pass  
- **Now**: the standard-module pass run again (core/pipeline.wax:202, :263-268 `standard_brought`,  
  `typed_modules`); a recursive body typed twice (analyze/types.wax:184 `called_unknown`); the dispatcher's rounds  
  (analyze/dispatch.wax:162-200, debts at :90, :92, :167).  
- **Becomes**: the environment knows its modules; a recursive function's header is typed first; overloads are  
  instances.  
- **Net**: core −90 to −120. **Size**: big, high risk.  

### B11. A persistent environment instead of take-backs  
- **Now**: the kernel's `mark`, `back_to`, `kept_if_given` (kernel/environment.wax:310-345); `taken_back`,  
  `kept_if`, `back_to` with a trail and a `kept` flag (core/analyze/holes.wax:190-215); 21 call sites in unify,  
  letters, inductives, kernel/inductive, prove/goals.  
- **Becomes**: `declared` gives a new environment with the declaration's number, or a refusal; a trial drops its  
  environment.  
- **Net**: kernel −60, core −26. **Needs**: S6 first (one spelling of the trial); the interviewer (kernel).  
  **Tests**: theory wide. **Size**: big.  

### B12. One compile value; hooks in one place  
- **Now**: `Language` is passed everywhere, yet typing has `TYPES` (23 fields) and module-level state sits in  
  analyze/dispatch.wax:37-42, calls.wax:179 `typed_readings` (typing writes it, format.wax:21 reads it),  
  errors.wax:27, :41, paths.wax:20, parse/operator_table.wax:186-189, format.wax:17 `format_depth`,  
  rules/templates.wax:153 `fresh_count`. Extensions enter three ways: `TYPES.prove`, `RULE_WORDS.shown`,  
  `build.bringers`.  
- **Becomes**: `TypeTerms` keeps the tables; `prove`, `proving`, `refused`, `rests`, `carried`, `shown` sit on  
  `Build` beside `bringers`; typing returns its readings; the counters are the census's to compute; the typed rules  
  are a function field of the state (S41's debt).  
- **Net**: core −40. **Tests**: the suite, census. **Size**: big, low risk, many files.  

### B14. Law and proof handling leaves the rule stage  
- **Now**: core/rules/stages.wax:156-194 `proofs_attached`, `law_proved`, `PROOF_WORD`, `LAW_WORD`.  
- **Becomes**: a module under prove/ that the stage calls through the hook of B12.  
- **Net**: core −35, extensions +35. **Tests**: laws_page, proof_page, theory_verify. **Size**: big.  

### B15. Conversions are declared functions  
- **Now**: built into `conversion` (core/analyze/fits.wax:184-240): bool to int (`COUNTING`, `counted`,  
  fits.wax:180-181, :261, calls.wax:379), the Subtyped, Narrowed, Boxed and Wrapped arms.  
- **Becomes**: each a declared function the typer finds by type and writes as a call.  
- **Net**: core −25, types +20. **Needs**: the subset structure for the subtype arms. **Tests**: conversion,  
  subtype, optional. **Size**: big.  

### B16. One lookup for primitives  
- **Now**: `primitive_code` (core/emit/primitives.wax:66-95) tests about 20 names and tables in turn (HELPERS,  
  TEXT_ROWS, MAP_FIELDS, TYPED_HELPERS, PRIMITIVES, ITEM_*, text operations); emitter.wax:176 tests FOREIGN and  
  DATA_ADDRESS_PRIM before it.  
- **Becomes**: one row per operation in kernel/primitives.wax, each with its builder.  
- **Net**: core −20. **Needs**: the interviewer. **Tests**: primitive_page, texts, lists,  
  maps, native. **Size**: big.  

### B17. int's operators declared once  
- **Now**: the types module's `prim i64.add/sub/mul` (types/prelude.wax:44-46) joined to the kernel's exact sums by  
  `INT_MEANINGS`, keyed by the wasm mnemonic (kernel/counting.wax:56); a third meaning in the fold  
  (kernel/primitives.wax:88-104), a fourth in the prover (prove/linear.wax); `literals_term`  
  (core/analyze/terms.wax:791) compares int literals through the row constant "prim i64.eq" where  
  `EQUAL_INTEGERS` exists.  
- **Becomes**: one declaration per word carrying its run row (`@runs`, which the reader attaches).  
- **Net**: kernel and types −30. **Needs**: the exact-int run work, its own topic. **Size**: big.  

### B18. Facts are looked up by number  
- **Now**: `enum Fact` (core/bindings.wax) names the facts, and `with_fact` and `fact_of` pass its text on to a scan of  
  a Key list comparing texts (core/stage.wax).  
- **Becomes**: a slot by the case's number. **Net**: 0; a speed win (facts cost about 7% of a compile). **Needs**: a  
  seed refresh after. **Tests**: the suite, the self-compile measure. **Size**: big.  

### B19. Identity by number from bind on  
- **Now**: `place_key` rebuilds a text (core/stage.wax:264), `definer_id` is a text (:274), `record_named` has 35  
  callers, a rule's identity is its printed text (rules/stages.wax:124, language.wax:98), the `·` name marks appear  
  40 times in the kernel.  
- **Becomes**: definer numbers; the core's own declarations as a record apart; rules keyed by id.  
- **Net**: core and kernel −60 to −90, about 500 lines touched. **Needs**: B18. **Size**: big, high risk.  

### B20. One runner for tests  
- **Now**: compile and run written five ways: test/wax/compile.sh:97 `ran`, run.sh:154 `one_run`,  
  test_native.sh:7 `native_ran`, test_self.sh:38 `self_built_ran`, scripts/coverage.sh:26 `covered`, plus  
  test/wax/scripted.wax; `wax test` only calls run.sh (extensions/native/commands.wax:34).  
- **Becomes**: one runner; in the end `wax test` in process against a baseline.  
- **Net**: scripts −40 now, about −150 with the in-process runner. **Needs**: S43. **Size**: big.  

### B22. Sum normal forms once  
- **Now**: prove/linear.wax:372-445 (`normal`, `sum_normal`, `minus_normal`, `negated_sum`,  
  `unknown_normal`) and `same_sum` (:365) beside monoid.wax:21-63 (`ordered`, `merged`, `rearranged`), which linear  
  already borrows from. `skeleton` (:383) walks the grammar without proofs for speed and stays.  
- **Becomes**: a monoid with a constant part; minus is an atom transform. The int tactic for `x != y`  
  (induction.wax:106-143) moves beside it.  
- **Net**: extensions −40. **Needs**: S26. **Tests**: theory_arithmetic, theory_verify, the verify wall time.  
  **Size**: big, high risk.  

### B23. Core names no library word  
- **Now**: typing spells words of the types module: `SYMBOL_WORD`, `SYMBOL_CASE` and the Node reading  
  (core/analyze/calls.wax:37-38, :369-373, :763-766; letters.wax:272); `GETTER_WORD` "get" (calls.wax:30),  
  `SET_WORD` (:28), `RAISE_WORD` (dispatch.wax:19); `#` and `!` (calls.wax:5, a debt); `TRUTHY`, `MISSING_WORD`,  
  `NOT_WORD` (conditions.wax:124-142); `PLUS`, `SLICE`, `built_by["list"]`, `["map"]` (data.wax:12-14, :83, :134).  
  The emitter knows the Node and Meta cases by name (core/emit/patterns.wax:119-166). A prover decodes the exact  
  premise shape core's loop walk writes (prove/bridges.wax:200-219 `round_facts`).  
- **Becomes**: the word declares its role by an annotation the typer asks for, as `@read` does.  
- **Net**: core 0 to −30. **Needs**: a decision on the mechanism, with three libraries that use it. **Size**: big.  

### B24. Raw words and `use` read from declarations  
- **Now**: `unparsed_written` (core/parse/raw.wax:20-27) splits every line on brackets, comments included;  
  `line_told` (core/pipeline.wax:69-75) finds `starts_with("use ")` before aliases apply.  
- **Becomes**: both read from the declarations of the file's environment (a parameter of type raw, phrase or word).  
- **Net**: core −15. **Tests**: dsl, modules, reader. **Size**: big.  

### B25. Step notes of finished theory work  
- **Now**: notes/coc-t5.md, coc-t5c-measures.md and coc-t6a4.md beside notes/coc-plan.md, about 280 lines.  
- **Becomes**: what a step decided lives in the wiki or in notes/theory.md; the step note goes.  
- **Net**: notes up to −280. **Needs**: the supervisor names the closed steps. **Size**: small, a decision.  

### B26. One rebuild of a term's parts in the kernel  
- **Now**: six walkers repeat the Apply/Lambda/Pi/LetIn/Projection rebuild: kernel/terms.wax `placed_all` (:238),  
  `bound_from` (:275), `with_levels` (:290); recursors.wax `contained`, `contained_under` (:206-221); nested.wax  
  `replaced`, `body_replaced` (:59-74). The last two pairs have no LetIn arm.  
- **Becomes**: `rebuilt(t, depth, f)` maps a term's parts, one deeper under a binder; each walker keeps its leaf arm.  
- **Net**: kernel −30. **Needs**: the interviewer; the speed measures (a closure in the hottest loop); S29  
  are its small forms. **Tests**: theory wide. **Size**: big.  

### B27. The kernel names no library word  
- **Now**: kernel/counting.wax:84-116 builds `list.count`, `list.map`, `list.fold` and `int.power` (:259) as terms,  
  claimed from types by `@kernel(…)` (types/list_items.wax:7, lists.wax:101, :137, memory_lists.wax:24,  
  prelude.wax:97); `LIST_COUNT` is "list.count" there and "list_count" in core/emit/lists.wax:18;  
  kernel/primitives.wax `RUNTIME_WORDS` names `equal(text, text)` and others, `WORD_LAYOUTS`/`WHOLE_BITS` name type  
  words; kernel/show.wax recognises Equal and int's cases by name where inductive.wax `is_equality` goes by shape.  
- **Becomes**: the functions are plain wax in types, entered by the ordinary path; `show` asks the environment.  
- **Net**: kernel −45. **Needs**: the interviewer. **Tests**: theory_prelude_checked, theory_elaborate.  
  **Size**: big.  

### B28. The built-in types are enums of the types module  
- **Now**: ten families declared by hand-built `inductive_declared` blocks: False, True (kernel/logic.wax:27-28),  
  Equal (equality.wax:25), count (counting.wax:125), int (:250), bool, list, subset (core/type_notation.wax:193,  
  :218, :232), pair, unit (core/analyze/courses.wax:38-39). types/equality.wax already writes `enum Equal …`, bound  
  to the built-in one by core/analyze/inductives.wax:210 `equality_bound`.  
- **Becomes**: the other nine written as enums in wax/types; `equality_bound` is the general "bound to the built-in  
  one". **Net**: large, kernel and core. **Needs**: the interviewer; B6. **Size**: big.  

## Core  

Finds in wax/core and wax/kernel alone, sorted by net core lines saved. None is covered by a one-type-world step  
unless its line says so.  

| id | what | net core | risk | size | owner |  
|---|---|---|---|---|---|  
| C38 | count's and int's functions and laws are wax source | kernel −150, types +80 | high | big, approved | wax-fable-match (after C64's match) |  
| C18 | one candidate table per call | −35 to −45 | high | big, approved, parked until C19 | |  
| C11 | a Fn is a Define with an internal name | −30 to −50 | high | big, approved, with C2's binder marks | define-lambda (card) |  
| C27 | a family's values are read once, no stand-in words | −30 to −40 | high | big |  |  
| C10 | an If is a Case of two arms on a bool | −25 to −40 | high | big, approved | wax-miner |  
| C40 | one function-value representation | −45 to −65 | med-high | big, a decision |  |  
| C19 | a lone narrowing goes through `converted` | −15 | med | small |  |  
| C28 | the kernel judges sorts; one "is a proposition" | −20 to −25 | med-high | big |  |  
| C2 | binding positions declared once per form | dropped: core +5, kernel +6 | — | dropped | — |  
| C29 | type accessors that are the kernel's | −14 | low | small | wax-worker-5 |  
| C30 | types compared as terms, not as printed text | −10 to −15 | med | big, site by site |  |  
| C20 | enum case calls through the chooser | −10 to −15 | high | big, interviewer |  |  
| C3 | one path state for narrowings and rebindings | −12 | med | small | wax-worker-4 |  
| C4 | `x[k]` is one word of the types module | −12, types +5 | med | small | wax-worker-4 |  
| C5 | one unit of compile state per file | −10 | med | big |  |  
| C31 | `type_text` is `show` with a naming hook | −10, kernel +3 | med | big |  |  
| C14 | refusals of forms that cannot arrive | 0 (probe: no) | low | small | parked |  
| C6 | refusals: one text per condition, a place on each | −8 | low | small | wax-worker-4 |  
| C7 | a Definition holds its Signature | −8 | med | big, low gain |  |  
| C44 | a class is a one-case enum in the emitter | −5 to −10 | med | big |  |  
| C13 | TYPES counters the environment already holds | −4 | med | small |  |  
| C32 | verify mode is one value; refusals kept once | −6, extensions −3 | low | small |  |  
| C8 | the program's signature lists are one record | −6 | low | small | wax-worker-4 |  
| C21 | the candidates counted once per call | none (measured −0.03%) | low-med | small |  |  
| C34 | `by_key` is the state's, not a parameter | −5 | med | big touch |  |  
| C15 | small dead clauses and twins | −5 | low | small | wax-worker-4 |  
| C22 | arity, placement, ranking and level filters once | −13 | low-med | small | wax-worker-5 |  
| C35 | Entering's two lists are one | −4 | low-med | small | wax-worker-5 |  
| C36 | ids kept, not found again by text | −3 | low | small | wax-worker-5 |  
| C54 | match patterns lowered to tests and binds once | −30 to −50, kernel +2 | high | big, after C10 | wax-miner |  
| C64 | the kernel's bool and Equal theorems are laws in wax/types | kernel −90, types +25 | high | big, approved | wax-fable-match |  
| C66 | `embedded` is a library word with a wiki section | −4, types +2 | low | small |  |  
| C67 | every currency symbol is read one way | −2 | low | small |  |  
| C65 | library words core names: small moves | blocked (B27, S54, C4, bug 27, seed) | low-med | small |  |  
| C63 | typer small shrinks | −20 | low-med | small |  |  
| C60 | effects, flow, scope and recursion small shrinks | −45 | low-med | small |  |  
| C61 | holes, inductives, dispatch and the machinery: small shrinks | −40, types +4, extensions −2 | low-med | small | wax-integrator-2 (simplify-safe; the dead bullets on dead-code) |  
| C56 | reader small copies | −10 | low | small |  |  
| C57 | the file is part of the position | −6, one walk less per file | med | small |  |  
| C58 | rule engine small shrinks | −19 | low-med | small | wax-integrator-2 (simplify-safe; Fired on dead-code) |  
| C47 | one lookup of a type's inductive facts | kernel −8, core −6, extensions −3 | low | small |  |  
| C48 | one "restore, even on a raise" word | kernel −9, core −10, types +5 | low-med | small, measure |  |  
| C50 | `alike` falls back to `same` | kernel −7 | low-med | small |  |  
| C51 | one map and one sides reader for levels | kernel −4, core −6 | low | small, measure |  |  
| C49 | positivity and the hypothesis walk one telescope | kernel −6 | med-high | small, careful review |  |  
| C52 | kernel small shrinks | kernel −17, core −3 | low | small |  |  
| C53 | the provers' law index leaves the Environment | kernel −4, extensions +4 | low | small |  |  
| C16 | kernel primitive rows no `prim` writes | −3 kernel | low | small |  |  
| C17 | `s.fixed` is read off the definer | −2 | med | small |  |  
| C23 | an argument typed once | 0, speed | low | small | wax-worker-5 |  

### C2. Binding positions declared once per form  
- **Now**: five walks each hard-code which parts of a form bind a name or open a scope: `definers_identified`  
  (core/analyze/definers.wax:33-37), `definitions_made_by` (variables.wax:31), `form_bound`'s Define, Fn, Set, For  
  and Case arms through `body_scope` and `looped_scope`, `effects_in`'s `Define => ø` (effects.wax:176), `names_it`'s  
  `Fn => no` (rules/lowering.wax:187).  
- **Becomes**: kernel/forms.wax marks the binder holes of each form; stage.wax gives `binders_of(n)` and  
  `scoped_parts(n)`; the walks read them.  
- **Dropped**: each walk does its own thing at the binder positions (Define's type body and depth, Set's global  
  scope, For's looped scope, Arm's pattern variables, Fn's own id), so a table of positions beside each pattern's  
  holes is a second list plus a dispatch in every walk: estimated core +5, kernel +6. Binder marks in hole types go  
  with C11 (define-lambda); `definitions_made_by` ends in the walker's default arm.  

### C3. One path state for narrowings and rebindings  
- **Now**: core/analyze/flow.wax:61-92 `parts_met`/`met` saves, restores and meets `f.bound`;  
  conditions.wax:45-51 `present_typed` saves and restores `f.present` by hand; conditions.wax:40 states for findings  
  the rule flow.wax:79 states for bindings (where one part alone finishes, its state goes on); `if_typed`  
  (conditions.wax:36) and `case_typed` (matching.wax:20, :54) compose both; an assignment drops findings at  
  types.wax:720 apart from flow.wax:47 `rebound`.  
- **Becomes**: a `Path { bound, present }` on the frame; `parts_met` keeps both.  
- **Net**: core −12. **Needs**: S32. **Tests**: optional, pattern_page, subtype, loops. **Size**: small to medium.  

### C4. `x[k]` is one word of the types module  
- **Now**: `item_typed` (core/analyze/data.wax:158-170) branches on a map's key type, a range (slice), an int (the  
  offset by one), then `#`; the words exist: `#` and `set` (types/list_items.wax:14, :16), `get`  
  (types/maps.wax:110).  
- **Becomes**: overloads `item(xs: list<T>, k: int)`, the text one, `item(m: map<K, V>, k: K)`, the slice, an `any`  
  one for keys known at run time; `item_typed` is one `word_called`.  
- **Net**: core −12, types +5. Part of B23's direction. **Tests**: indexing_page,  
  maps_page, ranges, string_page, the speed measure. **Size**: small.  

### C5. One unit of compile state per file  
- **Now**: `Language` (core/language.wax:50) keeps five maps by file (`grammars`, `operated`, `modules`, `lowered`,  
  `unparsed`), four keyed by the file as written and `modules` by its normalized path; `Operated` (:53) is already  
  a per-file memo of four stage outputs. Readers: pipeline.wax (24), extensions/warm.wax (4), rules/stages.wax:165,  
  extensions/wasm/modules.wax:178. `rules_of` (language.wax) is an if-chain over three rule lists.  
- **Becomes**: one `Unit` per normalized path with a slot per stage output; the rule lists one list by stage.  
- **Net**: core −13. **Needs**: B9, B12; a seed refresh (the warm state's shape). **Tests**: hello, self, modules,  
  native. **Size**: big. Stages as one fold: no gain, only three of them are Node to Node.  

### C6. Refusals: one text per condition, a place on each  
- **Now**: one text built in several places: "this function was never placed" (core/emit/functions.wax:44, :132,  
  :141); "…settles to …, which it cannot hold" (analyze/letters.wax:54, :67); "…narrows no type"  
  (analyze/shapes.wax:24, :138); "this name is read before any value is given to it" (types.wax:673 and  
  emit/places.wax:96, the emitter's unreachable once typing refuses). A refusal a user reads raised without a place:  
  inductives.wax:108, :243, :303; letters.wax:54, :67. Bare `raise` 29 times in core beside `refused(node, text)`.  
  Three "try …; yes catch no" sites (types.wax:411, calls.wax:191, fits.wax:183).  
- **Becomes**: one helper per repeated text; a user's refusal takes its Node; an internal one is `internal(why)`;  
  the three try sites use S32's `tried`.  
- **Net**: core −8. **Tests**: errors, enum_page, letters. **Size**: small.  

### C7. A Definition holds its Signature  
- **Now**: `Definition` (core/analyze/names.wax:13) is a lossy copy of `Signature` (core/bindings.wax:72):  
  `library_words` (scope.wax:67-71) turns `parameters` into a count and `result` into a level; scope.wax:361  
  rebuilds one field by field.  
- **Becomes**: `Definition { signature, depth, owner }`. **Net**: core −8 for 45 touched reads.  
  **Size**: big; take it only with B19.  

### C8. The program's signature lists are one record  
- **Now**: `typed_by_rules` (core/rules/typed.wax:31), `typed_program` (analyze/types.wax:237) and `typed_among`  
  (:240) pass up to six `list<Signature>` by position under names that change on the way.  
- **Becomes**: `Program { library, own, written, runs }`, built once in the pipeline. **Net**: core −6.  
  **Tests**: hello, modules. **Size**: small.  

### C10. An If is a Case of two arms on a bool  
- **Now**: If and Case each have an arm in nine walks: core/analyze/scope.wax:94, :98; variables.wax:39, :42;  
  fits.wax:247-248; types.wax:323, :328; terms.wax:357-358; recursion.wax:45, :55; emit/emitter.wax:158, :161.  
  terms.wax already reads a bool Case as an If (`truth_arm`), conditions.wax:173 already builds a Case from an If.  
- **Becomes**: lowering writes `if` as the Case on bool; the emitter keeps a fast path for a bool subject.  
- **Net**: core −25 to −40. **Needs**: the speed measure (approved to build). **Tests**: the  
  suite. **Size**: big.  

### C11. A Fn is a Define with an internal name  
- **Now**: paired Define and Fn arms in 14 core files, about 35 arms (scope 4, variables 5, emit/erasure 4, emitter  
  3, terms 3 and others).  
- **Becomes**: Define alone: lowering writes a function value as a Define under an internal name (Lambda).  
- **Net**: core −30 to −50. **Needs**: binder marks in hole types, C2's dropped table folded in (the card is define-lambda). **Tests**: the suite. **Size**: big.  

### C13. TYPES counters the environment already holds  
- **Now**: `TYPES.defined`, `assumed` and `effects` are written by core (analyze/terms.wax, analyze/effects.wax) and  
  read by the census alone; `TYPES.words` keeps the spelling of a word whose key differs from it.  
- **Becomes**: the three counters counted by the census from the environment.  
- **Net**: core −4. **Tests**: census, effects. **Size**: small.  

### C14. Refusals of forms that cannot arrive  
- **Now**: lowering refuses any `{…}` item that is not `Key(name, Op.Colon, value)` (core/rules/lowering.wax:197-200  
  `field_lowered`) and every later builder of a curly list builds Keys only, yet a `_ =>` refuses again at  
  analyze/scope.wax:348, data.wax:68, :132, :137, emit/places.wax:55, :65; `NOT_A_FIELD` and `NOT_AN_ENTRY`  
  (core/errors.wax:16-17) are then unread. Fallbacks the form's declared hole types rule out: fits.wax:247 (a  
  Case's arms are Arms), fits.wax:301 and emit/emitter.wax:217 `try_code` (a Try's handler is a Fn),  
  emit/patterns.wax:33 `arms_code`, lowering.wax:61 `variable_named` (filtered at :55), emit/host.wax:49, :76,  
  terms.wax:438; assertions that cannot fire at calls.wax:439, types.wax:332.  
- **Probe**: a match on Node must cover every form, `match n { Key(key, Op.Colon, value) => value }` is refused by  
  covering; the `_ =>` arms go only where the parameter is typed as the form (`entry: Key`, `handler: Fn`), which  
  moves the narrowing to each caller over a plain Node list. **Net**: 0 until the curly-list builders give  
  list<Key>, a Try's handler a Fn. **Parked** on that typing.  

### C15. Small dead clauses and twins  
- `equated` (core/analyze/scope.wax:422): its `Key(…) if op as text == "=="` arm always gives ø, no `Op` spells `==`.  
- `spread_alone` (calls.wax:223): the round-and-comma clause cannot hold, a comma group lowers to a square list.  
- `pattern_of` (matching.wax:199) and `arm_pattern` (terms.wax:694) are one function.  
- `dotted_text` (terms.wax:496-499) and `dotted_words` (declarations.wax:117) read one dotted name.  
- `definitions_made_by` (variables.wax:30-46) has no Try arm, against its own rule that a Set inside another form  
  is the Block's.  
- **Net**: core −5. **Tests**: binding, calls, matching, modules. **Size**: small.  

### C16. Kernel primitive rows no `prim` writes  
- **Now**: kernel/primitives.wax:20 `f64.abs`, :25 `i32.eqz`, :28 `unreachable`, :32 `memory.size`: no `prim` in  
  wax, lib, the tests or the wiki names them; `"unreachable"` in types/effects.wax:14 `FAILING_OPERATIONS` goes  
  with its row.  
- **Net**: kernel −3, types −1. **Needs**: the interviewer's nod (a shrink). **Tests**: hello, native. **Size**: small.  

### C17. `s.fixed` is read off the definer  
- **Now**: written and read only in `name_set_typed` (core/analyze/types.wax:561, :575), a list keyed by text that  
  says whether a variable's first assignment wrote a type or `let`.  
- **Becomes**: read from the name's definer (`defined_at`). **Net**: core −2. **Tests**: binding, variable_page.  
  **Size**: small.  

Checked and clean: every fact constant of stage.wax and pipeline.wax has a writer and a reader; every Prim name the  
emitter, effects and terms test has a producer but C16's; `TypingState`, `Language`, `Build` and `Operated` have no  
unread field; format.wax's fallback is live (it prints kernel forms in errors). For stays beside While: the count  
walk proves its end (S28).  

### Calls (core/analyze/calls.wax, dispatch.wax, function_values.wax)  

One function picks a definition, `chosen_definition` (calls.wax:462), behind two doors: `call_typed` (:95) and  
`call_chosen` (:187). Method calls, block arguments, operators, class makers and function-value calls are desugared  
before it. What repeats is around it.  

### C18. One candidate table per call  
- **Now**: `Candidate` (calls.wax:541) holds the converted places only. `conversion(argument, parameter)` is worked  
  out five to seven times per definition and place, with another accepted set each time: `takes`, `argument_taken`,  
  `takes_fitting` (:508-523), `converted_at` (:549), `type_converts` (:569), `takes_as_given` (:263),  
  `candidates_of` (:542), `arguments_fitted` (:376); in dispatch.wax `counted_for` (:60), `tested_places`,  
  `tested_fit`, `takes_held`, `tested_taking` (:257-272), `taking_of` (:129); `all_fit` (data.wax:121), `does_as`  
  (calls.wax:700), `either_takes` (:650). `letters_bound` runs about four times per candidate (:514, :543, :377,  
  and `letters_settled` from `shaped_typed` :845). Each branch of a dispatcher is a `named_call` that runs the whole  
  static choice again.  
- **Becomes**: `Candidate { definition, letters, ways: list<Conversion?> }` built once per counted definition.  
  Fitting, ranking and converting read it. The static choice is the top candidate whose ways are all static; the  
  dispatcher is the ranked candidates whose other ways are Checked or Narrowed, tested at exactly those places, each  
  branch calling its definition directly.  
- **Net**: core −35 to −45, and compile time. **Needs**: C19; it is additional to the one unifier (which changes what  
  `letters_bound` calls, not how often) and to B10 (the rounds). Function values are still fitted after the plain  
  arguments (:504-507). **Tests**: overloading, calls, functions_calls, trait_page, lambda_page, check, subtype,  
  theory_overloads. **Size**: big.  

### C19. A lone narrowing goes through `converted`  
- **Now**: a call of the one definition taking a subtype has a path of its own: `lone_narrowing` (dispatch.wax) and  
  `settled_directly` (calls.wax, a second `function_typed`), though `converted` already does `narrowed_call`.  
- **Becomes**: where one definition takes the count, the choice accepts Narrowed ways and `arguments_fitted` uses  
  `converted` there.  
- **Net**: core −15. **Tests**: check, subtype, subtype_laws, laws_page. **Size**: small.  

### C20. Enum case calls through the chooser  
- **Now**: `case_call_typed` (types.wax:749) has its own typing loop (:767), `case_made`/`case_bound`  
  (fits.wax:115, :140), `holder_bound`, `field_checked`; `case_made` already builds a Signature of kind Case.  
- **Becomes**: a case is a definition the chooser picks. **Net**: core −10 to −15. **Needs**: C7, B6; the  
  interviewer. **Tests**: enum_page, records, proof_page, universe. **Size**: big.  

### C21. The candidates counted once per call  
- `call_chosen` (core/analyze/calls.wax) finds its candidates three times: twice through `chosen_definition`, once  
  for `lone_narrowing`; `proved_given` (laws.wax) flattens the scopes again. Found once and passed to all four: core  
  +1 (function_values.wax names its scopes), self 558.33 G vs 558.48 G (−0.03%). The scopes `call_typed` counts by  
  change before `call_chosen` (owned_first, a compound's operator), so its `by_count` cannot be passed down.  
- **Net**: no gain, measured. **Size**: small.  

### C22. Arity, placement, ranking and level filters once  
- Arity: `takes_count` (calls.wax:292) reads the Define's defaults; ten other places compare `#parameters` by hand  
  (`own_words` :429, `words_missing` :657, `does_as` :699, `passed_types` :744, `taken_alike` :643,  
  `value_function_typed` letters.wax:307, `typed_call_through` function_values.wax:93, `exported_dispatchers`  
  dispatch.wax:99, `levelled_type` calls.wax:972, the case at types.wax:757). A `required` count on Signature and  
  `takes_count(signature, n)`. −3.  
- An instance places its fields by name itself (data.wax:24-26, `defaulting` :60-62): `arranged_in` (calls.wax:279)  
  over the constructor's parameters. −4.  
- `most_specific` (calls.wax:536) is the candidates `ranked` (:583) counts no better one for; the comment at :580  
  says the static choice takes `ranked`'s first, which it does not. −3.  
- `implicit_typed` (calls.wax:157-159) and `levelled_type` (:972-974) each filter by a written level: one  
  `level_fitting`. −3.  
- **Net**: core −13. **Tests**: functions_calls, records, class_page, overloading, universe_page. **Size**: small,  
  a commit per bullet.  

### C23. An argument typed once  
- **Now**: function_values.wax:66 types the called value and :76 passes its untyped node on to be typed again  
  (`make(1)(2)` types `make(1)` twice); calls.wax:126-127 types the receiver, then the whole call with it in front;  
  calls.wax:143-144 types what `word_called` already typed; calls.wax:191 runs `chosen_definition` in a try, then  
  again at :193.  
- **Becomes**: the typed node is passed on (`marked_typed`). **Net**: 0, compile time. **Tests**: lambda_page,  
  records, map_helpers. **Size**: small.  

### Types and terms (core/type_notation.wax, core/analyze/terms.wax)  

### C27. A family's values are read once, no stand-in words  
- **Now**: typing writes a family's value arguments as words keyed "function named X" (`index_term`,  
  type_notation.wax:713; `function_word`, `NAMED_FUNCTION_MARK`, `function_word_name`, :718-725); terms.wax undoes  
  it: `word_given` (:205), `reads_values` (:208), `place_function` (:215-222, which finds the function by its text  
  and so ignores overloads), `value_term` (:199, typing the value again in a frame `reading_frame` :280 rebuilds),  
  the family branch of `kernel_headed` (:239-248), `frame_reading` (:227). `kernel_result` (:174) is cached  
  nowhere: its four callers (terms.wax:131, :300, :536, calls.wax:895) each retype the values, and  
  `instances_keyed` builds a whole map per call.  
- **Becomes**: typing reads each value argument once into a kernel term under the parameters' Locals  
  (`parameters_locals`).  
- **Net**: core −30 to −40. **Tests**: theory_elaborate,  
  theory_values, proposition_page, quotient_page. **Size**: big.  

### C28. The kernel judges sorts; one "is a proposition"  
- **Now**: type_notation.wax:754-785 `universe_of`, `constant_sort`, `applied_universe`, `binders_of`,  
  `judged_universe`, `judged_type`, `in_prop` are a second judge of sorts beside the kernel's  
  `level_of` and `is_proposition` (kernel/typing.wax:147); with conditions.wax:130 and terms.wax:847 the question  
  has five forms. Callers of `universe_of`: calls.wax:164, :965, types.wax:370, emit/erasure.wax:29, :55, :56.  
- **Becomes**: the kernel's two answer all. **Net**: core −20 to −25. **Tests**: universe_page,  
  proposition_page, theory_logic, theory_layouts. **Size**: big.  

### C29. Type accessors that are the kernel's  
- **Now**: `parts_of` (:413) is  
  `arguments`, `spine` (:389) `[head] + arguments`; `word_id` (:308) is `constant_id`; `binders_of` (:780) is  
  `binders_counted`; `arrow_parts` (:675) a second copy beside `domains_of`; `base_of` and  
  `base_or_self` (:452-453) one function over an optional; `named_constant` (terms.wax:638) is `constant_of`;  
  `kernel_header` (:288) is `kernel_type(type)!`; `as_written` (terms.wax:232) an identity passed once.  
- **Net**: core −14. **Needs**: a `wax rename` told to the fleet. **Tests**: theory, letters, subtype_page, hello.  
  **Size**: small.  

### C30. Types compared as terms, not as printed text  
- **Now**: about 21 places compare `type_text(…)` or `type_word(…)` with a word's text: fits.wax:68, :228, :359;  
  letters.wax:28; calls.wax:312, :652; inductives.wax:81, :94, :148; dispatch.wax:335; type_notation.wax:505, :517,  
  :546, :627, :629; emit/functions.wax:76, equality.wax:19, values.wax:136, :198, places.wax:16; types.wax:345.  
  Letters are substituted by text (letters.wax:331 `type_keyed(type_text(type), bound)`), which forces the guard at  
  terms.wax:164; `TYPES.found` keeps letter names as text (inductives.wax:200, read at fits.wax:155). More finds by  
  text: `function_named(name: text)` (terms.wax:629, the first instance of that name), `field_term` and  
  `instance_term` (:428, :436), `items_called` (recursion.wax:253).  
- **Becomes**: terms or word ids compared; letters keyed by their word's id; the `X_TYPE` texts kept only for these  
  fold into the `CORE_WORDS` rows.  
- **Net**: core −10 to −15, compile time. **Needs**: C13. **Tests**: records, enum_page, letters,  
  conversion, errors, native. **Size**: big, each site small.  

### C31. `type_text` is `show` with a naming hook  
- **Now**: two printers of a Term: the kernel's `shown_in` (kernel/show.wax:28) and `type_text` with  
  `failable_text`, `types_text`, `parameters_text`, `family_text`, `value_shown`, `universe_text`  
  (type_notation.wax:482-507, :611-614, :650-655, :752), which falls back to `shown` twice.  
- **Becomes**: `Showing` takes `named: (Term) -> text?`, tried first on each subterm; `type_text` is that hook. The  
  whole-text mode stays stable: it is a key (`signature_key`, stage.wax:277) carried modules read.  
- **Net**: core −10, kernel +3. **Needs**: the interviewer. **Tests**: every error text.  
  **Size**: big.  

### C32. Verify mode is one value; refusals kept once  
- **Now**: `TYPES.refused` (ø means a build), `TYPES.prove` and `TYPES.proving` are set and reset together  
  (prove/laws.wax:80-93); `TYPES.rests` is keyed like `refused` (types.wax:289-294);  
  `REFUSED_PROOFS.names` a third record (laws.wax:90, goals.wax:162); `s.refusals` already holds each message with  
  its place.  
- **Becomes**: `TYPES.verifying: Verifying? { prove, refusals }`; `proving` goes (terms.wax:993's guard repeats  
  `proof_by`'s own ø at :599).  
- **Net**: core −6, extensions −3. **Needs**: with B12. **Tests**: theory_verify, laws_page, theory_effects.  
  **Size**: small.  

### C34. `by_key` is the state's, not a parameter  
- **Now**: 16 signatures, `Entering.by_key` and `Joining.by_key` (effects.wax:52) carry a map derived from  
  `s.functions`, rebuilt at terms.wax:221, :227, calls.wax:895, inductives.wax:128.  
- **Becomes**: `s.by_instance`, kept where `s.instances` is. **Net**: core −5, compile time. **Size**: 86 mentions.  

### C35. Entering's two lists are one  
- **Now**: `binders` and `variables` (terms.wax:315) run in step, with a raise when they do not (:319) and index  
  arithmetic in `binder_place` (:338-341).  
- **Becomes**: one list of `Binding(key, variable)`. **Net**: core −4. **Tests**: theory wide. **Size**: small.  
  Entering stays apart from the frame: one is typing's changing state of a body, the other the kernel's context of  
  a subterm.  

### C36. Ids kept, not found again by text  
- `condition_name` (terms.wax:1016) rebuilds "<key> holds" for `named_id` (:931, :983) where `subset_assumed`  
  (type_notation.wax:336) had the id: `Subtype.holds: int`.  
- `taken_apart` (recursion.wax:102, :108) goes id, key text, `declaration(name)`: `declared_at(env,  
  constant_id(head(domain)))`.  
- **Net**: core −3. **Size**: small.  

### Emit and the kernel's numbers  

### C38. count's and int's functions and laws are wax source  
- **Now**: kernel/counting.wax builds by hand count's functions (:132-158: predecessor, is_zero, add, subtract,  
  multiply, compared, equals, at_most, power, remainder, divide), int's (:246-294), their helpers (:296-327), the  
  measure laws (:160-190) and the subtract proofs (:217, :226-240). A law proved by cases in source exists  
  (test/wax/test_theory_elaborate.wax, `law double_even(n) := match n {…}`).  
- **Becomes**: plain wax in wax/types, a match lowered to the recursor by the ordinary path; the kernel keeps the  
  shortcut's binding by name. The fixing theorems stay generated (`shortcut_statements`, `computed_proof`).  
- **Net**: kernel −150, types +80. **Needs**: B28, B27, B6; the interviewer; the Lean export reads Int.add by  
  cases. It absorbs S50 and S56. **Tests**: theory_arithmetic, theory_measures, int_page, proof_page. **Size**: big.  

### C40. One function-value representation  
- **Now**: two, each with a GC and a memory-build branch: a value of its own type, a struct of its captures called  
  directly (`function_value_index` emit/values.wax:143; `closure_of`, `closure_of_type`  
  emit/function_values.wax:90-91; `captures_loaded` :25), and a signature value, a function slot with anyref  
  captures, an adapter and `call_indirect` (values.wax:151-168, function_values.wax:43-81); typing keeps both too.  
- **Becomes**: the signature struct alone.  
- **Net**: core −45 to −65 (emit −25, typing −20 to −40). **Needs**: a decision: direct calls and specialization go,  
  so the speed benchmarks decide. **Tests**: closure_page, lambda_page, functions, native. **Size**: big.  

### C44. A class is a one-case enum in the emitter  
- **Now**: two constructors (`instance_code` emit/places.wax:60-64, `case_value_code` patterns.wax:150-158), two  
  field equalities (`records_compared` equality.wax:63-67, `fields_compared` :55-61), two tag schemes (`class_tag`  
  a name hash, values.wax:223; `declared_tag` an index over every enum, patterns.wax:170-173).  
- **Becomes**: one tagged-struct constructor, one equality, one tag scheme.  
- **Net**: core −5 to −10. **Needs**: B6; `case_numbered` (primitives.wax:63) wants consecutive tags.  
  **Tests**: enum_page, class_page, equality, matching, modules. **Size**: big. See "Bugs to probe" 12.  

Already one path, left: the emitter's structured blocks (`labelled`, `if_code`, `looped`, `jump`); boxing (one box  
per type word, shared by `any` and optionals); maps over lists; `section(id, items)`; compute.wax (no rule fires on  
a constant's name); magnitude.wax; the places table of types (a fact is a Node and cannot hold a Term).  

Looked at and left: `form_typed`, the emitter's `code`, `block_term` and `term_of` give each form its own action;  
the 256 `?? return ø` chains are one expression each; `TypedFunction`, Candidate, Deferred, Dispatch, Obligation  
each hold other data.  

### The kernel's rules  

### C47. One lookup of a type's inductive facts  
- **Now**: `match ….kind { Inductive(facts) => facts; _ => … }` is written in `structure_facts`  
  (kernel/environment.wax:152-158), `block_of` (kernel/inductive.wax:236-239), `reflexive_case` (:270-273),  
  `inductive_facts` (kernel/nested.wax:91-94), core/analyze courses.wax:53-56, sizes.wax:22-25,  
  recursion.wax:103-104 and prove/introduction.wax:26-29. `reflexive_case(e, eq)` is  
  `case_constant(…, eq, 1)` (nested.wax:125), whose Checker is read for `.environment` alone; `container_cases`  
  (nested.wax:120-123) has one caller.  
- **Becomes**: one `inductive_facts(e, t)` in environment.wax; `block_of` is it `?? refused(…)`, `structure_facts`  
  a filter over it, `case_constant(e, type, place)` serves both.  
- **Net**: kernel −8, core −6, extensions −3. **Needs**: nothing; before B27, B28. **Tests**: theory,  
  theory_nested, theory_recursors_wanted. **Size**: small.  

### C48. One "restore, even on a raise" word  
- **Now**: save, try, on a raise restore and raise again, restore: `within_steps` (kernel/environment.wax:430-439),  
  `deeper` (:441-450), `elaborated_over` (core/analyze/holes.wax:64-71), types.wax:386-389, rules/typed.wax:44-48,  
  analyze/terms.wax:145 (`kept_if_given` is B11's).  
- **Becomes**: a types word `ensured(computation, restore)`.  
- **Net**: kernel −9, core −10, types +5. **Needs**: S6; the speed measure (`deeper` runs on every iota).  
  **Tests**: theory, theory_arithmetic. **Size**: small.  

### C49. Positivity and the induction hypothesis walk one telescope  
- **Now**: `positive` (kernel/inductive.wax:170-183) computes a field's type and recurses under each Π;  
  `judged` (kernel/recursors.wax:54-64) repeats the walk and shares its name with the Checker's field `judged`  
  (environment.wax:390).  
- **Becomes**: the walk (`telescope`) lives in inductive.wax; `positive` is three checks over its result: a domain  
  holding a block type is refused, a rest holding none is not recursive, `occurrence == 0` is refused.  
- **Net**: kernel −6. **Needs**: S48; a careful review (the trusted positivity check). **Tests**: theory_nested,  
  theory_recursors_wanted, theory. **Size**: small.  

### C50. `alike` falls back to `same`  
- **Now**: `equal_by_rules` tries `same` before `alike` (kernel/equal.wax), so `alike`'s Numeral and Free arms  
  repeat it.  
- **Becomes**: `_ => same(a, b)`.  
- **Net**: kernel −7. **Tests**: theory, theory_elaborate. **Size**: small.  

### C51. One map and one sides reader for levels  
- **Now**: `level_with` (kernel/terms.wax:71-77) and `level_filled` (core/analyze/holes.wax:111-120) are one  
  five-arm rebuild differing at Parameter; `level_open` (terms.wax:63-69), `level_parameters`  
  (kernel/levels.wax:89-95) and `level_parts` repeat the Max and Imax arms.  
- **Becomes**: `level_mapped(level, f)` and `level_sides(level)`, the level's `parts()`.  
- **Net**: kernel −4, core −6. **Needs**: B26; the speed measure (`level_open` runs in every `universe()`).  
  **Tests**: theory, universe_page. **Size**: small.  

### C52. Kernel small shrinks  
- `mentions(t, names)` (kernel/inductive.wax:199-203) has no caller; every call takes show.wax:92's. −5.  
- `Quotients.former` is never read and `.made` once (compute.wax:148): `kind is Quotient` on the head's  
  declaration answers it; `quotients_declared` asks `named_id(e, QUOTIENT)`. −5. Tests: theory_quotients_wanted.  
- `sort_level(c, computed(c, X))` six times in typing.wax (:94, :99, :102, :150, :189) and by hand at  
  inductive.wax:122-125: `sort_level` computes its term and takes the rule; `imax_level` (levels.wax:39) has one  
  caller. −5.  
- `field_of` (compute.wax:134-140) finds `case_fields` again by hand; `structure_eta` (equal.wax:130) and  
  `quotient_step` (compute.wax:148) each test head and argument count. −2.  
- core/analyze/terms.wax:761 `minor_of` and recursion.wax:106 `recursive_enum` compute the recursive fields  
  `InductiveFacts.recursive` holds. core −3.  
- Speed, no lines: `is_zero(simplified(l))` is `is_zero(l)` (typing.wax:124, :147, :190, every `equal`);  
  nested.wax:48 builds hypotheses to count binders where `binders_counted` (terms.wax:258) counts.  
- **Net**: kernel −17, core −3. **Tests**: theory, theory_universes, theory_structures. **Size**: small, a commit  
  per bullet.  

### C53. The provers' law index leaves the Environment  
- **Now**: `law_heads` and `laws_read` (kernel/environment.wax:205-208) are read and written by  
  prove/linear.wax:79-108 alone, which skips laws taken back by asking `declared_at` (:94).  
- **Becomes**: the index is the prover's own state.  
- **Net**: kernel −4, extensions +4. **Needs**: S50. **Tests**: theory_arithmetic. **Size**: small.  

Already one path in the kernel, left: one Declaration with a kind; one typing arm per shape; each computation rule  
written once (`computed`, `computed_folded`, `unfolded`, the lazy delta loop; iota; projections; quotients; K);  
mutual, nested and indexed blocks on one path; `level_same` (syntax) beside `levels_equal` (meaning). Double checks  
that stay: `recursors_made` types each recursor again, written cases are typed after the plain check,  
`declared_together`'s invariant, `closed()` before typing.  

### The reader and the rule engine  

### C54. Match patterns lowered to tests and binds once  
- **Now**: the walk over a pattern (a name, a case with parts, a list with a rest, a literal, an inverse) is written  
  for typing (core/analyze/matching.wax:66-123 `pattern_typed`, `list_pattern_typed`, `case_pattern_typed`) and  
  for emitting (core/emit/patterns.wax:44-133 `names_any`, `field_parts`, `item_part`, `shape_test`,  
  `pattern_test`, `names_held`, `seen`). `fits_any` (matching.wax:191) and `names_any` (emit/patterns.wax:44) are  
  one body. The coverage walk (`unmatched`, matching.wax:128-183) is a third and stays.  
- **Becomes**: typing writes each arm as a test, its binds and its result (a tag test, an unwrap and a list count  
  as Prims; the rest Get, Set and calls), in the one choice form C10 leaves; emit/patterns.wax keeps no pattern  
  logic.  
- **Net**: core −30 to −50, kernel +2. **Needs**: C10, B8. **Covered**: OTW 7 (match-on-kernel-cases) reads the  
  same patterns; do this with it. **Tests**: matching, matching_lists, pattern_matching_page, enum, theory.  
  **Size**: big. The `fits_any` twin (−1) goes at once.  

### C56. Reader small copies  
- A comment's start is tested at core/parse/reader.wax:63-64, layout.wax:133 and raw.wax:75: `comment_at`.  
- `r.line += 1; r.line_start = …` at layout.wax:106-107, reader.wax:133, atoms.wax:161-162, raw.wax:43:  
  `line_passed(r, at)`.  
- The bracket depth scan of `bracket_end` (lexemes.wax:35-47) is written again in `phrase_text` (raw.wax:60-64):  
  one scan taking a stop test.  
- `written_fields` (core/analyze/lowering.wax:157) is `row_items` (core/stage.wax:492) applied to its items.  
- **Net**: core −10. **Tests**: reader, comments_page, significant_whitespace_page,  
  interpolation. **Size**: small.  

### C57. The file is part of the position  
- **Now**: position and file are stamped together in `placed_like` (core/stage.wax:43-49) and `moved_to` (:51-54);  
  the reader's `filed` (core/parse/reader.wax:37-41) walks the whole tree to add the file; `positioned_like`  
  copies line and column alone.  
- **Becomes**: the Reader holds the file and `added()` stamps it; `positioned_like` copies it.  
- **Net**: core −6 and one walk less per file. **Needs**: `left_by` (core/rules/stages.wax:82) keeps the reading  
  file on purpose. **Tests**: errors, modules, reader, hello. **Size**: small.  

### C58. Rule engine small shrinks  
- A hole's kind is compared by spelling 11 times while matching (matcher.wax:53, :55, :127, :128, :145, :154,  
  :162, :177; patterns.wax:95, :98; templates.wax:65): an `enum HoleKind` in the Matcher, decided when the  
  pattern is compiled; faster on `of_shape`. −5. Needs S20.  
- Six leaf arms of lowering (core/analyze/lowering.wax:68-73) each give `n`: one default arm. −5.  
- `PATTERN_HOLES` is the `$` holes of `PATTERN_TAKEN` (patterns.wax:199, read :217, scope.wax:296);  
  one table is enough. −2.  
- Twins: `CASE_DOT` (patterns.wax:38) and `CASE_MARK` (type_notation.wax:107); `"=>"` as `RULE_ARROW`  
  (stages.wax:30), `FUNCTION_ARROWS` (lowering.wax) and `ALIAS_ARROWS#1` (operator_table.wax:17). −2.  
- Six "until nothing changes" loops (stages.wax:304, declared.wax:23, letters.wax:81, dispatch.wax:172,  
  effects.wax:231): one `until_settled(step, limit)` with one refusal. −3, and every loop has a limit.  
- `Matcher.declarations` is the language's list captured at compile and changed in place by  
  `declared_rewritten` (declared.wax:18): `matches` takes the language. 0.  
- **Net**: core −19. **Tests**: rules, typed_rules, declaration_page, pattern_page, hello. **Size**: small, a  
  commit per bullet.  

Already one path, left: the three rule stages (one walker, one `rule_applied`, one matcher, one termination check;  
the stage of a hole is the Matcher's); law patterns and text holes reuse the matcher and the reader; reserved words  
are read off the rules. Lowering as rules gives no lines now: it needs alternation in a pattern (which also ends  
the copies at sugar/definitions.wax:31-34, :59-60 and sugar/records.wax:134), a template that writes a fact and a  
hole asking a compiler predicate. A hole whose type is a hole, `($v: $name)`, is what sugar/types.wax:9-10 lacks.  

### Effects, flow, scope and recursion  

### C60. Effects, flow, scope and recursion small shrinks  
- `enum Way { Through(course); Without(reason) }` (courses.wax:48): no payload is read, both callers  
  (recursion.wax:50-52, :95-97) map Without to ø, `course_applied` builds the names again by text (:137, :150);  
  `taken_apart` (recursion.wax:102-105) repeats `course_of`'s first checks (courses.wax:53-58). `course_of` gives a  
  name or ø. −8. Needs C36.  
- `pattern_variables` (scope.wax:318-329) has seven arms that exist for the refusal at :328, written again at  
  emit/patterns.wax:93; its Symbol test repeats `pattern_bound`'s (:277). `_ => []`, one `is_new_name`, the refusal  
  once where patterns are typed. −7. Needs C54.  
- sizes.wax:29-32, :41-42, :43 build the motives, the recursor's call and the Declaration that courses.wax's  
  `container_motives` (:95-98), `recursor_into` (:86-89) and `made_of_binders` (:113-116) build: the three take a  
  `Making`. −6.  
- Walks that are the walker's: `late_reads_of` (variables.wax:136-137), `parts_named_bound` (scope.wax:217-220),  
  `captured_definers` (scope.wax:473-476), emit/host.wax:70 `globals_named` (a second meaning of the name at  
  variables.wax:145). −7.  
- `read_bound`, `bound_place`, `bound_named` (flow.wax:32-38) are one `bound_named(place, name, definer)`;  
  `rebound_definer` (:23-28) is a `find`. −6.  
- `first_argument_type` (conditions.wax:84-88) is `value_type(first_argument(tested))` (:128). −4.  
- `parameter_written` (scope.wax:264-267) is `substituted`; the folds at :251, :375, :399 become one  
  `substituted(n, map)` that keeps facts. −3.  
- variables.wax:100 copies the Set half of `globals_named` (:148); `named_variable` (:15-16) and `globals_named`  
  each read `Key(name, Op.Colon, kind)`. −3.  
- `makes_record` (effects.wax:343-346) finds records by name where the binding says `DefinitionKind.Record`. −3,  
  probe first.  
- `is_made`/`made_operation`/`made_written` (effects.wax:321-323) and `is_whole`/`whole_written` (:340-341) split  
  Prim out first: one match each. −2.  
- **Net**: core −45, emit −1. **Tests**: effects, loops, binding, matching, theory_measures, theory_nested,  
  optional_page, subtype, global_write. **Size**: small, a commit per bullet.  

Already one path, left: effects trusts the typer's chosen instance; the argument that shrinks is computed in  
recursion.wax alone; `block_scope` calls variables.wax's `defined_in`; `groups_of` is the one cycle finder.  

### C61. Holes, inductives, dispatch and the machinery: small shrinks  
- Walks that are `nodes_in(n).filter(…)` (core/stage.wax:94): `primitives_in` (emit/emitter.wax:88-91),  
  `hole_nodes` (rules/patterns.wax:173-176), `standard_named` (pipeline.wax:219). −6; measure `primitives_in`.  
- `holes_in` (analyze/holes.wax:161-167) and `names_binder` (:176-180) walk a term where  
  kernel/terms.wax:205 `free_variables` gives each free variable once. −9.  
- A map of lists appended under a key is written at rules/declared.wax:25-32, analyze/calls.wax:634-635,  
  language.wax:18 (`continued`) and :100-101, stage.wax:381, effects.wax:108, kernel/typing.wax:26,  
  kernel/environment.wax:370, prove/linear.wax:105: types words `grouped(items, key_of)` and  
  `added_under(m, key, items)`. core −7, types +4.  
- A case's found letters are worked out at bind from the scope (scope.wax:135-138), again from facts (the  
  `scope == ø` branch of `is_found_name`, inductives.wax:94, behind `case_letters` at fits.wax:152,  
  letters.wax:204, inductives.wax:70) and kept in `TYPES.found` (inductives.wax:200): bind writes them as a fact  
  on the case's name. −5 to −8, medium risk. Tests: proposition_page, enum_page, letters.  
- `s.dispatchers` and `s.lambdas` (types.wax:90-92) hold Defines `s.defines` holds; `dispatcher_retyped` updates  
  both (dispatch.wax:203-204): lists of keys. −2; ends bug 23.  
- `declaration_of(s) != ø and …declaration_name(declaration_of(s)!)` five times (declarations.wax:69, :195;  
  extensions/wasm/modules.wax:159, :185, :256): `declared_name_of(statement)`; `defining_statement` asks  
  `same_place` as compiler.wax:112 does. core −1, extensions −2.  
- `binders_opened`/`Opening` (inductives.wax) is S48's fourth copy. Stay: holes.wax:239's trailing `instance` (typing refuses a function giving a LawInstance when only  
  its loop's return gives one) and CaseTyped `result`, `result_open` (read by `is_open`, inductives.wax:236, :242).  
  −8.  
- For C6: "cannot tell which … it means" at fits.wax:150 and inductives.wax:303. For S40: `is_value`  
  (declarations.wax:193, rules/lowering.wax:114), `continued` (language.wax:18, rules/lines.wax).  
- **Net**: core −40, types +4, extensions −2. **Tests**: theory_elaborate, theory_overloads, rules, typed_rules,  
  overloading, dynamic, lambda_page, modules, hello. **Size**: small, a commit per bullet.  

Already one path, left: enum, class and structure enter the kernel by `record_cases`; a dispatcher's order is the  
call's ranked candidates (C18); `Signature` is the record every stage after declare reads. The stage list at the  
head of compiler.wax:14 says declare reads operated code where pipeline.wax:88 declares shaped code;  
declarations.wax:6-7 names `declares`/`declarations` facts nothing writes.  

### C63. Typer small shrinks  
- `walked_keeping` calls `given_held(given, kept, x)` three times (statements.wax:180, :188, :192) and makes three  
  fresh `ROUNDS_BINDER` locals (:190, :200, :228). −3 with S28; probe that one Local may stand in two abstractions.  
- `is_hole` (rules/patterns.wax:76) is `is_hole_word`, written by  
  hand at shapes.wax:89, :140; shapes.wax:112 is `holes_in`. −2.  
- A source place is spelled four ways (shapes.wax:114, :172; emit/emitter.wax:304 `place_of_code`; errors.wax:84  
  and `declaration_place`): `place_text` in stage.wax. −1.  
- For S40, one name with two meanings: `type_held` (fits.wax:89, declarations.wax:231), `item_type`  
  (recursion.wax:264, type_notation.wax:550), `walked`, `valued`, `ended`, `chosen`, `kept`, `held_keys`,  
  `checked_cast`, `shape_taken`, `case_bound`, `parameter_type` (calls.wax:936, erasure.wax:31, functions.wax:94).  
- **Net**: core −20. **Tests**: enum_page, proof_page, letters, binding, theory_statements, pattern_matching_page,  
  errors, hello. **Size**: small, a commit per bullet.  

### C64. The kernel's bool and Equal theorems are laws in wax/types  
- **Now**: kernel/logic.wax:40-86 builds `false_elim`, `no_is_not_yes`, `yes_is_not_no`, `bool_cases` and  
  `negated` as terms by hand; kernel/equality.wax:97-137 `equal_symmetric`, `equal_transitive`, `equal_congruent`  
  (constants :14-16, `motive_of` :64). `·negated` is the types module's `not` (types/prelude.wax:168). B28 covers  
  the families alone.  
- **Becomes**: laws with proofs by match in types/equality.wax and types/questions.wax, entered as every law is; the  
  provers name them as now.  
- **Net**: kernel −90, types +25. **Needs**: C38 (kernel/counting.wax:174, :240, :286 use three of them at  
  set-up), B28, B6; a proof by match on an Equal proof (a dependent match on an indexed family), which no test or  
  wiki line shows; the interviewer. **Tests**: theory_logic, theory_arithmetic, theory_quotients_wanted.  
  **Size**: big.  

### C65. Library words core names: small moves  
- The uncaught raise names WASI: `RAISING_CALLS = ["fd_write", "proc_exit"]` (core/emit/host.wax), an iovec written  
  in bytecode (extensions/native/memory.wax) that `write_failed` (types/texts.wax) writes in wax, and `STDERR`,  
  `RAISED_STATUS`, `IOVEC_ADDRESS`, `WRITTEN_ADDRESS` (host.wax) beside types/host.wax and types/texts.wax: the  
  emitter calls one types word, as it calls `write`. **Blocked** by B27 and S54. Tests: raise, errors, native, hello.  
- `Range` leaves `CORE_WORDS` (core/type_notation.wax; one reader, analyze/data.wax), with a seed refresh (the ids  
  after it move). **Blocked** by C4. Tests: ranges, range_page.  
- `embedded("file")`: C66.  
- `is_plain` (analyze/fits.wax) lists four type names beside `BOXED_WORDS` (kernel/primitives.wax). 0; **blocked** by  
  bug 27.  
- `EQUAL_CHAIN_WORD` (core/stage.wax) belongs with its siblings in types/questions.wax. **Blocked** by the seed rule:  
  the word enters types/questions.wax first, and core reads it from there after the seed refresh that carries it  
  (stage.wax's TODO). The same road serves B23's `MISSING_WORD`, `NOT_WORD`, `TRUTHY`, `SET_WORD`, `GETTER_WORD`,  
  `PLUS`, `SLICE`, `RAISE_WORD`.  
- `INIT_EXPORT` (core/emit/functions.wax) and `TABLE_EXPORT` (kernel/opcodes.wax) written again in  
  extensions/native/run.wax.  
- **Size**: small, a commit per bullet, each once its blocker is gone.  

### C66. `embedded` is a library word with a wiki section  
- **Now**: `embedded("file")` is known by name in lowering (core/rules/lowering.wax:47, :78, :99-100) and defined  
  nowhere; test/test_texts.wax:27 cites wiki/text.md "Embedded files", a section the page lacks.  
- **Becomes**: the wiki section (`embedded("logo.svg")` is the file's text, read at compile time) and  
  `embedded(path: text): text := prim embedded(path)` in the library, the emitter reading the file beside the  
  source.  
- **Then** (the TODOs in the source): `RULES_FILE` in core/pipeline.wax becomes `embedded ./types/rules.wax`;  
  `LAWS_SECTION`'s data is `embedded wax.laws` where it is used, and core/sections.wax goes whole.  
- **Net**: core −4 and core/sections.wax, types +2. **Tests**: texts, rules, laws_page, hello. **Size**: small.  

### C67. Every currency symbol is read one way  
- **Now**: the reader makes `€` a name character and `₹` an operator glyph (core/parse/atoms.wax:28-32, :244).  
- **Becomes**: one rule for every symbol of Unicode's currency category (Sc), the reading the wiki implies; no  
  list of glyphs in core.  
- **Net**: core −2. **Tests**: reader, the wiki page naming currency. **Size**: small.  

The language's own names in core, left: the operators and keywords of the syntax; the annotation words core asks  
by role; the type notation's core words (C30); the Node shapes; fact names (B18) and generated names; the wasm  
format; the question and effect words imported from the types module; the kernel's axioms and refusal texts.  

Already one path, left: groups.wax's walk; `head_identified` beside `written_identified` (they differ on a call's  
head); the typer's state (41 fields, each read); emit/memory.wax's layout.  

## Library (read once; outside the core focus)  

- **L1. One scanner in lib/text.wax.** `Cursor` (lib/text.wax, used by json and toml) and `Scan` do one job;  
  lib/xml.wax:14, :26-45 and lib/regex.wax:47-56 each keep a `Reader`; lib/ini.wax:23, toml.wax:15, yaml.wax:26  
  each define a "line N: why" raiser. One `Scanner` with `fail(message)` by line and column. lib −55. Tests: xml,  
  regex, json. Small to big.  
- **L2. Small copies.** The hex digit table in lib/text.wax:169, xml.wax:17, html.wax:43, url.wax:9 beside  
  math.wax:108 `BASE_DIGITS`; the escape table in html.wax:6 and markdown.wax:15; `vec_add`, `vec_sub`, `vec_scale`  
  (lib/geometry.wax:10-13) are `.+`, `.-`, `.*`, and lib/clustering.wax:153-155 has them again; `as_number`  
  (sorted.wax:10) and `number_of` (json_tools.wax:25); `min_count` (sound.wax:1151) is `min`; `indent_of`  
  (markdown.wax:22) and `leading_spaces` (yaml.wax:17); `is_digit_text` (markdown.wax:29) is `is_digit`;  
  `capitalized` in slugs.wax:57 and sound.wax:579; `sapply`, `lapply`, `vapply` in lib/R.wax one body. lib −35.  
  Small, one commit per file pair.  

## Native driver and tests (read once; outside the core focus)  

- **N1. The driver's subcommands are rows.** `commands()` (extensions/native/commands.wax:25-47) is a table, yet  
  `format check`, `format rules`, `fix check`, `apply check` are worked out by hand in driver.wax:315, :215-219,  
  :198-199, :224-225, with one refusal written three times (:182, :202, :227) and "no .wax file" three times; the  
  `Action` enum and the 16-line `ran` match (driver.wax:436-451) map rows to functions a row could hold. −35.  
- **N2. The tools run in process.** verify, check, usage, fix and format each start a wax process by a hand-quoted  
  shell string (driver.wax:126, :262, :188, :213, :344), `wax fix <folder>` one more per file; one  
  `tool_ran(part, words, output)` over `module_ran`. "Run into a temporary file and read it back" five times  
  (:163-169, :346-352, :240-245, :331-336, :258-271). −27, and faster.  
- **N3. Cached modules and host reads once.** "Read a cached module, else compile and keep" in programs.wax:22-28  
  and compiler.wax:38-43; `host_block(8)` then `file_read` six times; the compiler module read and hashed twice on a  
  miss; copies in run.wax and linking.wax (export names twice, the imports walked four times, `PATH_BYTES` twice);  
  host wrappers types/system.wax already has (`file_read`, `written`, `byte`, `getenv("HOME")`). −44.  
- **N5. warp left in the driver.** `is_program_file` takes `.warp` names (driver.wax:110-112); comments cite warp's  
  files (commands.wax:2, :22, :90; driver.wax:452; editing.wax:1; run.wax:32; c.wax:77); orphan comments at  
  driver.wax:35, :44-46, :53-54, :58-59. −12.  
- **T1. Checks written twice.** Of 6,463 distinct lines in 406 test files about 30 check lines are copies:  
  test/test_conversion.wax:5-11 (in test_numbers.wax:40-48), test_data.wax:29-31 (test_lists.wax:13-15),  
  test_units.wax:11-12 (test_unit_page.wax), test_variants.wax:39, four of test_pga.wax's (test_pga_page.wax);  
  test/wax/test_effects_refusals_wanted.wax:17-21 and test_theory_elaborate_wanted.wax:19-21 copy green lines. A  
  test line goes only with the user's word.  
- **T2. Scripted checks that print a plain value.** About 137 of the 342 `check(… ran("…"))` lines under test/wax/  
  expect a printed value and no refusal; in the plain file of the same name they cost no compile each. A faster  
  suite, 0 lines; big.  

## Leave alone  

- The reader, the operator table and the rule engine's matcher and templates: one of each, small.  
- The kernel's rules (terms, levels, compute, equal, typing, inductive, recursors, nested, quotients).  
- Course-of-values recursion beside measured recursion (S28).  
- `and`/`or` as rules (S34). The Lean export beside `show`: two outputs, two walks.  
- test/wax/test_hello.sh as a script of its own: it runs before a wax exists.  

## Bugs to probe (met while reading; none confirmed by a run)  

Owner: wax-worker probes 1, 5, 6, 9, 12, 13, 19, 23 and 27; the others are open.  

2. `Trial` (core/analyze/calls.wax:709) restores neither `deferred`, `dispatchers`, `boxed`, `lambdas` nor  
   `unknowns`: a failed trial may leave a dispatcher or a deferred call behind. Fixed by S32.  
4. `Found` (core/analyze/holes.wax:187) keeps neither `el.holes` nor the checker's levels: every level hole made in  
   a trial that is taken back stays; the provers try once per law per goal.  
6. `wax format` writes a raw ESC or NUL into the file for `\e`, `\0` (types/texts.wax:417 `escaped`). Fixed by S12.  
7. The unifier lacks three of the kernel's equality rules (`proofs_equal`, `literal_opened`, `structure_eta`); only  
   closed terms fall back to the kernel (core/analyze/unify.wax:26), so an open numeral against its successor form,  
   two proofs of one proposition, or a structure against its fields may fail to unify.  
9. extensions/native/programs.wax:52-66 keys a compiled program's cache by following quoted `use "…"` and  
   `include "…"` lines only: after an edit of a module used as `use math`, `wax prog.wax` may run the stale module.  
10. extensions/c/functions.wax writes a `warp.c_functions` section the native wax never reads (about 25 lines); only  
    the playground's host script may. Remove once that is checked.  
12. An enum case's tag is an index over every enum (core/emit/patterns.wax:170-173): a case made in a compiled  
    module and matched in the program that uses it may get two numbers.  
13. `x.f` without parentheses enters at `call_chosen` (core/analyze/calls.wax:341) and skips `own_words`: `p.show`  
    and `show(p)` may choose two definitions. A function value's instances made for an overload that loses stay in  
    `s.functions` (`taken_back` rewinds holes only).  
14. `is_equality` (kernel/inductive.wax:268) catches every error without `refusal_only`: a fault in the trusted code  
    reads as "no equality"; core/analyze/inductives.wax:224 `equality_bound` does the same. It also rebuilds Equal's  
    terms at every `equation_of`.  
15. `field_of` (kernel/compute.wax:134-140) computes outside `deeper`: a deep chain of projections may overflow the  
    stack where iota says "gave up".  
17. A block comment alone on a deeper line may open an empty block (core/parse/layout.wax:133 skips no `/*`).  
18. `declared_rewritten` (core/rules/declared.wax:23) repeats while names grow, with no round limit.  
20. A structural recursion that gets no course drops `course_of`'s reason and falls to the measured reading, or is  
    reported Div, without saying why.  
21. A lowercase letter works in a parameter's condition (scope.wax:409) and not as a value letter (:188, :437).  
22. `"·below"` is three constants of three meanings (kernel/counting.wax:48, courses.wax:23, recursion.wax:33);  
    recursion.wax:139, :144, :191 write `"below"`, courses' `BELOW_VALUE`.  
23. shapes.wax:55 writes the shaped Define to `s.defines[key]`; types.wax:276 places the copies in `s.lambdas` and  
    `s.dispatchers`: a shaped lambda or dispatcher may be placed unshaped.  
24. inductives.wax:243 raises plainly inside the `try`: a case giving another enum's type stops the compile where  
    the kernel's own refusal (kernel/inductive.wax:162) leaves the enum assumed.  
26. recursion.wax:259's `item_type` takes the one argument of any type: a family of one index, `Even(n)`, may be  
    read as a list of `n` in a measured recursion.  
27. `is_plain` (core/analyze/fits.wax:359) misses i32, i64 and float32, which `BOXED_WORDS` holds: probe  
    `x: any = i32(5)`.  
28. `UNBUILT_SCOPES = ["package", "project"]` (core/analyze/declarations.wax:47, :90) refuses a form as unbuilt.  
29. `T??` builds its Error as the bare word (core/type_notation.wax:397) where `is_error` (dispatch.wax:337) wants  
    the Node case: `error_part` may not find the Error in an `int??`.  
8. nodes.wax `code()` prints `2.0` as "2" where format.wax:34 adds ".0": an error quoting code shows another  
   literal. format.wax:144 `is_word` tests `is_alpha` where the reader tests `is_glyph`.  
