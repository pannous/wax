# Cloud landing suite: land-cloud-checker-proof

## Setup warnings
none

Branch: land-cloud-checker-proof, 1a858f8, "feature(major): the checker's type_of and equal answer only what the kernel's rules give, proven about its compiled forms"
First parent: 26e10e9. main: 4bc47b4.
Areas: from the commit's `cloud-areas:` line. Areas asked: checker_proof language_proof. Areas run: checker_proof language_proof (complete).
Baseline: 9a34e26, 82 minutes old: "wax full suite 6057 ✓, 338 ✗, 20 ⊘ skipped in 487 tests…"
This run: wax tests: 30 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 3009 s; failed: wax/test_checker_proof.sh

Newly failing: none by name comparison. The baseline holds no line for either proof test file, so both red lines are NEW (2, both in wax/test_checker_proof.sh). The run itself reports them as "regressions, red and not in test/reds.txt":
- ✗ Lean takes every module about the checker, no theorem left open: got ./whenever.said:whenever.lean:21:64: error: Function expected at, expected (empty)
- ✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them: got (empty), expected type_of_right rests on Classical.choice, Quot.sound, propext
test_language_proof.sh: all green.

Newly passing: 0.
Native wax built: hello ran with the tree's compiler, green (13 ✓). Compiler packed: yes (wax1-6f6cadf37862040b, 5.3M).
Setup: about 3 min for the toolchain. Hello 7 s. Run 50 min (3009 s, mostly Lean compiles waiting on job slots).
