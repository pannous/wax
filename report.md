# Cloud landing suite: land-cloud-cli-as-wiki

## Setup warnings
none

- Branch: land-cloud-cli-as-wiki 4ad0914 "fix: wax debug, wax lint and wax format help do what wiki/cli.md says, and a command given what it does not take says so"
- First parent: 28cd9d7; origin/main: 28cd9d7
- Areas: cloud-areas line present: cli native. Areas asked: cli native. Areas run: cli native (test_cli.wax, wax/test_cli_wanted.wax, wax/test_native.sh, hello).
- Baseline: 28cd9d7, 43 minutes old, "wax full suite 6249 ✓, 311 ✗ in 497 tests"
- This run: wax tests: 219 ✓, 2 ✗, 3 ⊘ skipped in 4 tests, 1575 s
- Native wax built: yes (hello green). Compiler packed: yes (wax1-110f3515defc48f4, 5.7M).
- Run: about 26 minutes.

## NEWLY FAILING
✗ wax/test_native.sh: an option wax build does not have is refused, and nothing is built: got wax: --wsam is no option of this command; it is wax build <file.wax>  (reported by the runner as a regression, not in test/reds.txt)

Still red as in the baseline: wax/test_cli_wanted.wax "an error in the debug build mode names its file and line: got no, expected yes".

## NEW lines: none. NEWLY PASSING: not computed (the baseline holds the whole suite; none of this run's files went green by name).
