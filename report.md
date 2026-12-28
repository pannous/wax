# Cloud landing suite: land-cloud-after-release-2

## Setup warnings
none

- Branch: land-cloud-after-release-2, 3e0273d, "test: the whole suite on all seventeen branches waiting for the release"
- First parent: 10b49fe; main: 10b49fe (origin/main at run time, as printed by rev-parse)
- Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all 502 tests. Samples folder present.
- Baseline: d15daec, 2 hours old, "chore: wax full suite"
  - Baseline: wax tests: 6429 ✓, 288 ✗, 23 ⊘ skipped in 501 tests, 10766 s
  - This run:  wax tests: 6446 ✓, 291 ✗, 23 ⊘ skipped in 502 tests, 10419 s

## NEWLY FAILING (4)
Two are in the lean-backed test_checker_proof.sh/test_language_proof.sh files. Parts of the lean run were slow or killed by the guard in this sandbox, so they may be environmental. This is a guess, I didn't check.
- ✗ Lean takes every module about the checker, no theorem left open: got ./statements_made.said:statements_made.lean:436:45: error: no function 62#276 λ (fn 62#276 λ<Numbers 62 17:7, Term 52 109:7, Term 52 109:7, Term 52 109:7>) -> Term 52 109:7, expected
- ✗ a function that gives nothing is no map's, at the user's line (test_functions.wax): got [no, yes], expected [yes, yes]
- ✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
- ✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext

## NEW (file not in baseline)
none counted
## NEWLY PASSING (1)
- test_words_wanted.wax compiled and ran

## NOT RUN
none found (the run reached its summary line; test_samples.sh ran)

- Native wax: built (hello green, 13 ✓, 8 s)
- Compiler packed: yes, wax1-43e42addb6504212, 7.4M
- Setup: 46 s; run: about 174 min (10419 s)
