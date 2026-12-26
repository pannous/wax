# Cloud landing suite: land-cloud-index-position

## Setup warnings
none

- Branch: land-cloud-index-position, dc1dd8b, "fix: a new type of a number is asked of an any, compared, and listed as its base is"
- First parent: db5f053 (found afterwards from git log); origin/main: c4bdece
- Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all.
- Baseline: 63ef7a0, 2 hours old: wax tests: 5947 ✓, 356 ✗, 21 ⊘ in 486 tests, 6079 s
- This run: wax tests: 5940 ✓, 368 ✗, 21 ⊘ skipped in 487 tests, 6 (summary line cut; 487 tests, 6450 s)
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-261d730d2f9106b0, 5.1M).
- Setup: ~250 s toolchain+hello; run: ~108 min. 6 tests killed by guarded.sh (timeouts, incl. theory tests).

## NEWLY FAILING (15 by name)
✗ a bound no hypothesis gives is not Proved: got "certificates: 536 hit, 152 unasked, 0 kernel changed, 16 axiom gone, 0 type changed, 0 value changed, 0 other question\nunbounded: FAILED, counterexample a = 1, b = 0", expected "unbounded: FAILED, counterexample a = 1, b = 0"
✗ a list and a map anys hold are read by a place or key an any holds: got ["6", "1"], expected ["5", "1"]
✗ refl proves what computes to the same: got "certificates: 522 hit, 124 unasked, 0 kernel changed, 16 axiom gone, 0 type changed, 0 value changed, 0 other question\nfour: Proved", expected "four: Proved"
✗ test_meshlets.wax compiled and ran
✗ the compiled kernel divides numbers of any size exactly, and the big ints add, multiply, divide toward zero and compare as ints do: got dividing.lean:2:0: error: unknown module prefix 'product'
✗ the compiled kernel keeps each int past the small ones once, at a place that stands for it: got kept.lean:2:0: error: unknown module prefix 'folding'
✗ the compiled kernel makes, adds, subtracts, multiplies and compares numbers of any size exactly, by the machine's own instructions alone: got limbs.lean:3:0: error: unknown module prefix 'compared'
✗ the compiled kernel puts values into a term, takes names out of it and compares terms as the calculus says: got placed_all_is rests on Classical.choice, Quot.sound, propext
✗ the compiled kernel's functions for ints past the machine's words add, multiply, divide and compare as ints: got carried.lean:2:0: error: unknown module prefix 'handles'
✗ the kernel's rules of universe levels are right: simplifying, a function type's level, comparing and equating levels: got /home/user/wax/data/wax-tests/language_proof.1421/levels.lean:1417:2: error: the export holds no "index_where (list<LevelPart>, (LevelPart) -> bool) -> int"
✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 502 hit, 82 unasked, 0 kernel changed, 16 axiom gone, 0 type changed, 0 value changed, 0 other question
✗ wax verify: a broken law shows its counterexample: got "certificates: 535 hit, 149 unasked, 0 kernel changed, 15 axiom gone, 0 type changed, 0 value changed, 0 other question\nbroken: FAILED, counterexample n = 0", expected "broken: FAILED, counterexample n = 0"
✗ wax verify: a law nobody proved is Tested: got "certificates: 625 hit, 161 unasked, 0 kernel changed, 14 axiom gone, 0 type changed, 0 value changed, 0 other question\ntested: Tested", expected "tested: Tested"
✗ wax verify: a law over nat is proved by induction: got "certificates: 542 hit, 165 unasked, 0 kernel changed, 17 axiom gone, 0 type changed, 0 value changed, 0 other question\ndoubled: Proved", expected "doubled: Proved"
✗ wax verify: an unproven law shows as Unproven: got "certificates: 535 hit, 147 unasked, 0 kernel changed, 16 axiom gone, 0 type changed, 0 value changed, 0 other question\nhard: Unproven", expected "hard: Unproven"

Notes: the 'wax verify' lines fail on an extra first line "certificates: N hit … " in the output; the 'compiled kernel' lines are lean errors (unknown module prefix …, index_where export missing); test_meshlets and several are probably timeouts/environment. "a list and a map anys hold…" got 6 expected 5 is the one that looks branch-related.

## NEWLY PASSING (3)
✗ a declared index holds the value counted its way
✗ a position meeting brackets is converted to an index
✗ arithmetic keeps a position a position

## NEW lines (test file not in baseline): not separately computed (1 test more than baseline).
