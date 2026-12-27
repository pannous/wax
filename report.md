# Landing suite: land-cloud-block-count

## Setup warnings
none

- Branch: land-cloud-block-count 33c5b8c — test: the checker's proof with the count of declarations
- First parent: 62028fe; main: 28cd9d7
- Areas asked: checker_proof language_proof (from the commit's cloud-areas line); areas run: checker_proof language_proof
- Baseline: 28cd9d7, 2 hours old (full suite 6249 ✓, 311 ✗ in 497 tests)
- This run: wax tests: 34 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 4671 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-b976c3e39bcfedd4, 6.7M)
- Setup: ~32 s; run: ~78 min

## NEWLY FAILING
- ✗ Lean takes every module about the checker, no theorem left open: got ./together.said:together.lean:51:8: error: Tactic `introN` failed: There are no additional binders or `let` bindings in the goal to introduce (green in baseline)

## NEW (no baseline line for it)
- test_checker_proof.sh: 1 — ✗ types declared together, the recursor of each with them, are let in only where the rules license them: got (empty), expected inductive_declared_goes rests on Classical.choice, Quot.sound, propext

## NEWLY PASSING
0 (language_proof all green)

NOT RUN: none
