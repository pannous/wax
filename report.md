# Cloud landing suite: land-cloud-extending-class-of-module-3

## Setup warnings
none

- Branch: land-cloud-extending-class-of-module-3, 722ec2b, "test: the class branch on the release stack, never to land"
- First parent: not available (the shallow clone's `--deepen=1` fetch failed to give HEAD^1; it was not retried). origin/main: cb1f377
- Areas: from the commit's `cloud-areas:` line: hello modules rules class_page class_init class_wanted
- Areas asked: class_init class_page class_wanted hello modules rules
- Areas run: hello modules rules class_page class_init class_wanted (8 tests; no result file for test_modules_wanted beyond those listed in data/wax-tests/wax)
- Baseline: ee3091e, 3 hours old, 6444 ✓, 289 ✗ in 501 tests
- This run: wax tests: 236 ✓, 4 ✗, 0 ⊘ skipped in 8 tests, 368 s (failed: test_class_wanted.wax, wax/test_modules.wax)
- NEWLY FAILING: none (all 4 red lines also appear in the baseline by test name)
- NEW lines (file absent from baseline): none
- NEWLY PASSING: 0
- Red lines (all old):
  - ✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"
  - ✗ a field given a value declares its default: got line 7:53: no Animal takes (); the nearest:, expected it compiles
  - ✗ an instance built by position reads by position: got line 5:68: no # takes (Spot, int); the nearest:, expected it compiles
  - ✗ class Animal { name: "?" }: got the emitter has no value layout for the type ?, expected it compiles
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-2593c384aa1894c6, 7.8M)
- Setup 32 s, run 6 min
