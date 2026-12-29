# Landing suite: land-cloud-html-laws

## Setup warnings
none

- Branch: land-cloud-html-laws, b994a70, "test: html-laws in the cloud"; first parent 3be06b5; main 4bca12b
- Areas: from the commit's `cloud-areas:` line (not the whole suite)
- Areas asked: certificates, html, law_runs, laws_page
- Areas run: certificates (wax/test_certificates.sh), html, law_runs (wax/test_law_runs.wax), laws_page — all four ran
- Baseline: c3c3cc1, 21 minutes old: 6568 ✓, 287 ✗ in 502 tests
- This run: wax tests: 95 ✓, 0 ✗, 0 ⊘ skipped in 4 tests, 3103 s
- NEWLY FAILING: none
- NEW lines (files not in baseline): none
- NEWLY PASSING: 2 (baseline reds in test_html.wax now green)
  - page = html(title: "Counter") {  (baseline: "no html has parameters of these names")
  - a handler writes a signal and the page shows it  (baseline: "nothing defines page")
- Native wax built: yes (tree's compiler wax1-8027be56f04b8033)
- Compiler packed: yes (7.8M)
- Setup: 48 s; run: ~52 minutes (test_certificates.sh took 2973 s; job slots were held by wax verify processes)
