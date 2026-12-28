# Cloud landing suite report

## Setup warnings
none

- Branch: land-cloud-page-event-senders-gone, 927e661, "chore: cloud run of page-event-senders-gone on main"
- First parent: 9dce296; origin/main: 130a468
- Areas: from the commit's `cloud-areas:` line. Areas asked: playground site. Areas run: playground site (test_playground.sh, test_site.wax).
- Baseline: 6899916, 12 hours ago, full suite 6281 ✓, 310 ✗, 23 ⊘ in 500 tests (census failed).
- This run: wax tests: 14 ✓, 0 ✗, 1 ⊘ skipped in 2 tests, 385 s
  (skipped: "the tour in the page: skipped, no browser here")
- NEWLY FAILING: none. NEW lines: none. NEWLY PASSING: 0 by name (neither file has a red line in the baseline; the playground test "the page loads" was reported as fixed/green now).
- NOT RUN: none.
- Native wax built: yes (hello green, 13 ✓, 10 s). Compiler packed: yes (wax1-66db354f27778632, 7.5M).
- Setup: 37 s. Run: about 6.5 minutes.
- Note: the trigger's push was on land-cloud-dropped-error-warns; per the instructions this run took the newest unclaimed branch, which was land-cloud-page-event-senders-gone.
