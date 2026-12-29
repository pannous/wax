# wax landing suite: land-cloud-refl-unjudged

## Setup warnings
none

Branch: land-cloud-refl-unjudged 6040221b — test: refl-unjudged and the programs with proofs, never to land
First parent: 588f1db9; main: 6b051aa5
Areas: whole suite (no cloud-areas line). Areas asked: (none); Areas run: all (508 tests)
Baseline: 7c8ef601 80 minutes ago (80 min old)
Summary: wax tests: 6783 ✓, 305 ✗, 23 ⊘ skipped in 508 tests, 16457 s
Baseline: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s
Native wax built: yes (hello green); compiler packed: yes (7.8M); setup 42 s; run 274 min (16457 s)

## NEWLY FAILING (24)
✗ a call of a function that sets the global after a decision keeps the check
✗ a decision before a loop says nothing of the value a round gives its name
✗ a decision before a while says nothing of the value a round gives its name
✗ a decision is no fact: a condition no decision before it settles is still checked
✗ a decision on a name given a computed value proves what follows it
✗ a decision that may fail is checked when the program runs
✗ a decision whose later part changes what the first tested proves nothing of it
✗ a fact about a list ends where a function it is given to changes it
✗ a fact about a list ends where the list is changed in place
✗ a law that rests on a decision is refused by effect
✗ a proof by an if proves the statement in each case
✗ a proof of the statement a call states of its argument is taken
✗ a refused law shows its statement as written
✗ a run-time check is no proof
✗ an assignment after a decision keeps the check of the variable it sets
✗ an assignment in a function after a decision keeps the check
✗ library verification completion status
✗ verifies lib/laws.wax
✗ verifies samples/errors/errors.wax
✗ verifies samples/graphics/fluid_25d.wax
✗ verifies samples/graphics/fluid_flame_mouse.wax
✗ verifies samples/hello/natural.wax
✗ verifies samples/laws/kitchensink.wax
✗ verifies samples/storage/store.wax

Newly passing: 0
Also red in this run but not in baseline's failed list: wax/test_build_contracts.sh, wax/test_check.wax, wax/test_verify_part_1..5.sh
