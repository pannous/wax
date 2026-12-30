# Cloud landing suite: land-cloud-twentysecond-proofs

## Setup warnings
none

- Branch: land-cloud-twentysecond-proofs, 25728b44, "test: both Lean proofs with the missing cast, on the second batch"; first parent 2f5396e3; main 1d97c87d
- Areas (from the commit's cloud-areas line): language_proof checker_proof conversion conversion_page optional_page maps_page json json_class any_call_result matching data records functions samples dynamic direct_run_proof_steps check
- Areas asked: any_call_result check checker_proof conversion conversion_page data direct_run_proof_steps dynamic functions json json_class language_proof maps_page matching optional_page records samples 
- Areas run: all of them (33 test files: each area's .wax/.sh files incl. *_wanted, *_page variants; result files are named test_<area>.wax.txt/.sh.txt, so a plain-name match shows no NOT RUN); samples folder present
- Baseline: c9c4b06b, 3 hours old (main test/results.txt)
- This run: wax tests: 855 ✓, 5 ✗, 3 ⊘ skipped in 33 tests, 5280 s
- Baseline: wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests (whole suite)

## NEWLY FAILING (2), both in wax/test_checker_proof.sh
- ✗ Lean takes every module about the checker, no theorem left open: got ./checker_in_wasm.said:checker_in_wasm.lean:28:65: error: Tactic `decide` proved that the proposition ...
- ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
(run.txt lists both as "red and not in test/reds.txt")

Other 3 reds (square_english / add_to in test_functions_wanted.wax) are in the baseline: not new.
NEW lines (test file absent from baseline): 0
Newly passing: 0
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-56edbcdb12872fe6, 7.9M). Setup 30 s. Run 88 min (5280 s).
