# Cloud landing suite: land-cloud-dropped-error-warns

## Setup warnings
none

Branch: land-cloud-dropped-error-warns 45d33bc "feature(minor): a dropped Error is told once, as is every note of typing"; first parent 1c9f8e4; main 6899916.
Areas: from cloud-areas line (17 areas, not the whole suite).
Areas asked: cli debug direct_run_proof_steps element_wise errors errors_wanted functions_calls guardrails hello lsp modules optional_page overloading raise samples theory_verify try_wanted 
Areas run: all test files of those areas ran (23 tests, each has a result file; test_samples.sh ran, samples present).
Baseline: 6899916 (11 hours ago) full suite 6281 ✓, 310 ✗, 23 ⊘.
This run: wax tests: 656 ✓, 34 ✗, 3 ⊘ skipped in 23 tests, 2220 s; failed: test_errors_wanted.wax wax/test_cli_wanted.wax wa

NEWLY FAILING (1):
✗ boxed-any (wax/test_guardrails.wax): boxed-any: entries_of / origin_of / version_written / written_text (wax/extensions/packages/fetch.wax:42-58) and wax/prove/answers.wax:92 each have 1 use of any, 0 allowed. Baseline had boxed-any green.
Run's own "regressions, red and not in test/reds.txt": wax/test_guardrails.wax: boxed-any
NEW lines: 0. Newly passing: 0.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (5.7M). Setup: 36 s. Run: ~37 min (2220 s).
