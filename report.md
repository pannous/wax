# Cloud landing run: land-cloud-markup-laws-limit

## Setup warnings
none

**RESULT NOT RELIABLE: the tree's native wax did not build, and the fallback run lacks `wax verify` and more.** Of the 94 red test lines, 32+ say `verifier exited 1: grep: verify: No such file or directory` and 3 say `mv --help`: they come from the fallback, not from the branch's tests. Treat the newly-failing list as unjudged.

- Branch: land-cloud-markup-laws-limit, b37f668, "test: a check never runs the program's end"
- First parent: a152e12; main: 5e42b95
- Areas: cloud-areas line present: library native law_runs subtype_laws theory verified_build certificates hello
- Areas asked: certificates hello law_runs library native subtype_laws theory verified_build 
- Areas run: the same 36 tests (native area produced no separate failure lines; 38 result files)
- Native wax built: NO. First error: wax/extensions/native/run.wax line 392:37: the program changes finishing_instances after this function is defined: write `global finishing_instances` in the function ... (installed wax is the compiler; this may be the installed wax being older than the tree, or the tree's source). Hello was then run with wasm2c hidden so the installed wax runs the modules: hello 13 ✓ 0 ✗.
- Compiler packed: yes (wax1-e9a37f8da044567c, 7.9M, build.tar.xz)
- Baseline: 59eb03c, 3 hours old (full suite, 6737 ✓, 273 ✗ in 504 tests)
- This run: wax tests: 192 ✓, 94 ✗, 1 ⊘ skipped in 36 tests, 2728 
- Setup: 35 s; run: 45 min
- Newly failing: 94 (all 94 red lines of this run; none are red in the baseline). Newly passing: 271 (baseline reds of files not run here; not meaningful).

## Newly failing (first 300 chars, names; got-text in results.txt)
✗ a case named number leaves the library's number its type
✗ a certificate file wax's key did not sign is refused by name
✗ a certificate one build signed is taken by another build of the same kernel
✗ a changed definition gets the changed program's verdicts
✗ a function value that calls another local function runs in the verified build
✗ a law by a law of an earlier run turns no certificate down in the next
✗ a law proved by an assumed value rests on it, with its certificate too
✗ a law proved with the certificates of an earlier run is proved
✗ a law resting on a built module's law names the axiom under it
✗ a missing certificate file is said in a line, the law proved by searching
✗ a program with laws is not certified until wax verify certifies it
✗ a proof by a module's axioms turns no certificate down in the next run
✗ a run with verify's warm state says what the run without it said
✗ a second wax verify of a law found by searching turns no certificate down
✗ class Holder<A> { held: A }
✗ enum Token { number(n: int), word(t: text) }
✗ kept declarations the key did not sign turn their certificates off in a line, the law proved by searching
✗ lib/bits.laws.wax verifies
✗ lib/classical.wax verifies
✗ lib/collections.laws.wax verifies
✗ lib/color.laws.wax verifies
✗ lib/complex.laws.wax verifies
✗ lib/csv.laws.wax verifies
✗ lib/encoding.laws.wax verifies
✗ lib/exact.laws.wax verifies
✗ lib/fractions.laws.wax verifies
✗ lib/geometry.laws.wax verifies
✗ lib/hash.laws.wax verifies
✗ lib/html.laws.wax verifies
✗ lib/json.laws.wax verifies
✗ lib/list.laws.wax verifies
✗ lib/logic.laws.wax verifies
✗ lib/logic.proof.wax verifies
✗ lib/logic.wax verifies
✗ lib/map.laws.wax verifies
✗ lib/markup.laws.wax verifies
✗ lib/math.laws.wax verifies
✗ lib/matrix.laws.wax verifies
✗ lib/path.laws.wax verifies
✗ lib/pga.laws.wax verifies
✗ lib/random.laws.wax verifies
✗ lib/regex.laws.wax verifies
✗ lib/router.laws.wax verifies
✗ lib/tables.laws.wax verifies
✗ lib/text.laws.wax verifies
✗ lib/time.laws.wax verifies
✗ lib/units.laws.wax verifies
✗ lib/url.laws.wax verifies
✗ lib/yaml.laws.wax verifies
✗ only wax build --certificates writes certificates
✗ test_law_runs.wax compiled and ran
✗ test_library_names_wanted.wax compiled and ran
✗ test_subtype_laws.sh exited 1
✗ test_theory.wax compiled and ran
✗ test_theory_arithmetic.wax compiled and ran
✗ test_theory_connectives.wax compiled and ran
✗ test_theory_connectives_wanted.wax compiled and ran
✗ test_theory_effects.wax compiled and ran
✗ test_theory_effects_wanted.wax compiled and ran
✗ test_theory_elaborate.wax compiled and ran
✗ test_theory_elaborate_wanted.wax compiled and ran
✗ test_theory_excluded_middle_wanted.wax compiled and ran
✗ test_theory_induction.wax compiled and ran
✗ test_theory_logic.wax compiled and ran
✗ test_theory_measures.wax compiled and ran
✗ test_theory_measures_wanted.wax compiled and ran
✗ test_theory_nested.wax compiled and ran
✗ test_theory_overloads.wax compiled and ran
✗ test_theory_prelude_checked.wax compiled and ran
✗ test_theory_prelude_checked_wanted.wax compiled and ran
✗ test_theory_prelude_numbers.wax compiled and ran
✗ test_theory_proof_steps.wax compiled and ran
✗ test_theory_recursors_wanted.wax compiled and ran
✗ test_theory_statements.wax compiled and ran
✗ test_theory_statements_wanted.wax compiled and ran
✗ test_theory_subtypes.wax compiled and ran
✗ test_theory_subtypes_wanted.wax compiled and ran
✗ test_theory_untyped.wax compiled and ran
✗ test_theory_values.wax compiled and ran
✗ test_theory_verify.wax compiled and ran
✗ test_theory_verify_wanted.wax compiled and ran
✗ the certificate check gives no verdict on a program whose runs end at a limit
✗ the certificate check names the certificates left beside a program and reads none
✗ the certificates of a program named with letters beyond ASCII bear its name
✗ the first wax verify in a fresh build folder proves a law
✗ use test.check
✗ wax verify --again trusts no certificate and writes them afresh
✗ wax verify --all checks the laws of the modules the program uses
✗ wax verify --stage-costs says each stage's cost
✗ wax verify refuses an option it has not
✗ wax verify says the axioms of a built module's laws
✗ wax verify says the axioms of a used file's laws
✗ wax verify without a program says how it is called
✗ wax verify writes the certificates of the proofs it found beside the program
