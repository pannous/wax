# Cloud landing suite: land-cloud-library-type-two-modules

## Setup warnings
none

- Branch: land-cloud-library-type-two-modules, 91c6c8e "fix: a library's type is known without its use also where a second module has the word, as Duration of time and units"; first parent 00c6397; main bad3e8e
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all (501 tests).
- Baseline: bad3e8e (3 hours old): 6438 ✓, 288 ✗, 23 ⊘ in 501 tests
- This run: 6438 ✓, 296 ✗, 23 ⊘ skipped in 501 tests, 9556 s
- NEWLY FAILING (8, by test name; the file is in the run's own lines):
  - ✗ emit-infers-type
  - ✗ samples/web/component_binding.wax compiles
  - ✗ samples/web/component_binding.wax prints its kept text
  - ✗ samples/web/component_totals.wax compiles
  - ✗ samples/web/component_totals.wax prints its kept text
  - ✗ samples/web/keyed_counters.wax compiles
  - ✗ samples/web/keyed_counters.wax prints its kept text
  - ✗ test_module_types.wax compiled and ran
  (lines under "regressions, red and not in test/reds.txt": test_module_types.wax "compiled and ran"; test_guardrails.wax emit-infers-type; test_samples.sh component_binding, component_totals, keyed_counters compile + print)
- NEW lines (test file absent from baseline): 0
- NEWLY PASSING: 0
- Native wax built: yes (hello green). Compiler packed: yes (wax1-397dbba116e015c3, 7.3M)
- Setup: 38 s; run: about 160 min
- Note: my first run's /tmp/run.txt was clobbered by an accidental second launch (refused by run.sh); summary taken from the surviving output.
