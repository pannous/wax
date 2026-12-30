# Landing suite: land-cloud-fortythird-queue

## Setup warnings
none

- Branch: land-cloud-fortythird-queue d10cc882 "test: the whole queue, ranges and the memory guard on top"; first parent dc62273f; main b51367d3
- Areas: cloud-areas line present, not the whole suite.
- Areas asked: certificates checker_proof collections for guarded hello indexing iteration job_slot language_proof law_runs lean_export list lists native range ranges samples theory time_cap truthiness 
- Areas run: all asked (59 result files, 57 tests; hello, native, ranges, ..., lean_export all have results)
- Baseline: 59eb03c5, 61 minutes old, full suite ("6737 ✓, 273 ✗ in 504 tests")
- This run: wax tests: 1371 ✓, 114 ✗, 6 ⊘ skipped in 57 tests, 9039 s; failed: test_in (9039 s run)
- NEWLY FAILING (by test name vs main's results.txt): 0
- NEW lines (test file absent from baseline): none found by name comparison
- NEWLY PASSING: the baseline holds no file markers, so it cannot be restricted to the files that ran. 157 baseline red names are absent from this run, mostly files not run here. The first 20 are listed below, unverified:
✗ ! Pure on an untyped function nothing calls is checked at each type its body takes
✗ ! Pure stands in the signature after the result type
✗ # sets a character safely
✗ & between two functions composes them in reading order
✗ (f|g)(x) is g(f(x))
✗ 0.3̅ * 3
✗ Exists eliminates into Prop only: its witness stays inside proofs
✗ False has no proof
✗ To square_english a number: return it times it
✗ True has its proof
✗ [[1, 2], [3, [1, 5]]] find [1, x]
✗ a binder a∈ℕ is a: nat
✗ a block parameter's condition reads the list before it
✗ a bool relation's quotient is the one its joined proposition makes
✗ a built list equals the written one: bracketed
✗ a built list equals the written one: separated
✗ a by in a let proves the statement its name is declared
✗ a by names a law the program does not define
✗ a call's proof may name a letter its arguments' types give
✗ a chain of steps proves its statement, each step by its own law
- Failing files in this run (114 ✗): test_indexing_wanted, test_iteration_wanted, wax/test_indexing_wanted, and the test_theory* files (arithmetic, connectives, effects, elaborate, excluded_middle, induction, logic, overloads, prelude_checked, recursors, statements, subtypes, untyped, verify and *_wanted). These are the same names red on main.
- Noted by run: test_theory_logic "Exists eliminates into Prop only" is fixed and green now (test/wax/run.sh --known records it in test/reds.txt).
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (wax1-95318172c31054b7, 7.9M)
- Setup: ~41 s
- Run: ~151 minutes
