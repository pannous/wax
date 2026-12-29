# Cloud landing suite: land-cloud-after-release-3

## Setup warnings
none

- Branch: land-cloud-after-release-3, 0dda1f8c, "test: the whole suite on the forty branches that wait for the tag"; first parent cf8bafe; origin/main 00c6397
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all (502 tests).
- Baseline: bad3e8e, 2 hours ago (main's results.txt): 6438 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: 6515 ✓, 296 ✗, 23 ⊘ in 502 tests, 10844 s (~181 min)
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (7.6M)
- Setup: ~47 s
- Samples ran.

## NEWLY FAILING (10, by test name; mostly Lean/proof-related)
- ✗ Lean takes every module about the checker, no theorem left open: got ./statements_made.said:statements_made.lean:436:45: error: no function 62#276 λ (fn 62#276 λ<Numbers 62 17:7, Term 52 109:7, Term 52 109:7, Term 52 109:7>) -> Term 52 109:7, expected 
- ✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
- ✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
- ✗ a function that gives nothing is no map's, at the user's line: got [no, yes], expected [yes, yes]
- ✗ emit-infers-type
- ✗ Lean takes every module, no theorem left open: got ./terms.said:terms.lean:120:68: error: (kernel) application type mismatch, expected 
- ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels: got terms_compile rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got beginning is not checked: one before it failed, expected terms_loaded rests on Classical.choice, Quot.sound, propext
- ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
- ✗ the kernel's level and term functions, the hash of a text among them, are compiled to what their forms mean: got   hashed(text, int) → int

## NEW (file absent in baseline): none checked beyond the above
## NEWLY PASSING (2)
- test_words_wanted.wax compiled and ran
- try X except Y is the same fallback
