# Cloud landing suite: land-cloud-release-candidate-4

## Setup warnings
none

- Branch: land-cloud-release-candidate-4, ae54a2f "test: the whole suite on the 0.1 candidate with no false law proved"
- First parent: 00c6397; main: 00c6397
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all 501 test files.
- Baseline: bad3e8e (44 minutes old at run time), summary: wax tests: 6438 ✓, 288 ✗, 23 ⊘ skipped in 501 tests
- This run: wax tests: 6444 ✓, 289 ✗, 23 ⊘ skipped in 501 tests, 10155 s
- NEWLY FAILING (1): `✗ emit-infers-type` in wax/test_guardrails.wax: "emit-infers-type: wax/core/emit/emitter.wax has 1, 0 allowed" (run.txt: red and not in test/reds.txt)
- NEW lines (file absent from baseline): 0
- NEWLY PASSING: 0 by name (run.txt lists 5 known reds now green: test_subtype_wanted "the type of i names the argument before it"; test_playground "the page loads"; test_proof_refusals_wanted "an axiom is reported"; test_theory "the axioms a law rests on"; test_theory_verify "a proposition implies itself by the function giving its proof")
- NOT RUN (no ✓/✗ line): test_earthquakes_wanted.wax.txt test_polymarket.wax.txt test_wikipedia.wax.txt test_world.wax.txt test_world_alone.wax.txt test_world_wanted.wax.txt wax/test_javascript.sh.txt  (network tests blocked by the sandbox proxy, plus test_javascript.sh)
- Guard kills: 3 tests were killed by the run's guard (the "Killed" lines in run.txt), their results are as the run recorded them.
- Native wax built: hello passed with the tree's compiler (13 ✓); compiler packed: yes (wax1-0dddad884b3c7603, 7.2M)
- Setup: 51 s; run: ~170 minutes (10178 s)
- Samples folder: present
