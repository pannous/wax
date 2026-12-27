# Cloud landing suite: land-cloud-app-window

## Setup warnings
none

- Branch: land-cloud-app-window 6bae284 "feature(minor): wax serve answers with a program's routes and its page"
- First parent: b7d6e61; main: e37b5f4
- Areas: whole suite (no cloud-areas line). Areas asked: none; areas run: all.
- Baseline: bc48b51 (2 hours ago) chore: wax full suite
- Summary: wax tests: 6151 ✓, 320 ✗, 21 ⊘ skipped in 494 tests, 9198 s
- Baseline: wax tests: 6114 ✓, 333 ✗, 20 ⊘ skipped in 490 tests, 6929 s
- NEWLY FAILING (2):
  ✗ samples/laws/kitchensink.wax compiles
  ✗ test_dev.wax compiled and ran
  (the run's own regressions list, red and not in test/reds.txt, also names test_app_wanted.wax "a check line's steps are done and the page's text compared" and wax/test_guardrails.wax "boxed-any": not in the by-name diff, so also present in baseline under that name)
- NEW lines: 0 files
- Newly passing: 15 (wax verify/web view/version-serving tests; e.g. wax verify: a law with its proof is Proved, the page is answered with the dev script, the program is built into a version)
- Native wax built: yes (hello green, 8 s). Compiler packed: yes (5.3M)
- Setup: 360 s. Run: about 155 min (stdout of the run file was garbled by a duplicated start; summary line recovered).
- Samples: present.
