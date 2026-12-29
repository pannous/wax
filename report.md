# Cloud landing suite: land-cloud-unused-pure-value-count5
## Setup warnings
none

- Branch: land-cloud-unused-pure-value-count5, 48c57b9, "test: count the hints of unused values"; first parent 977a640; main 449507e
- Areas: from the commit's cloud-areas line: hintcensus0..hintcensus5 (not the whole suite)
- Areas asked: hintcensus0 hintcensus1 hintcensus2 hintcensus3 hintcensus4 hintcensus5; Areas run: the same six
- Baseline: 5cf6499, 7 hours old (test/results.txt); it holds NO hintcensus test files, so every line below is NEW, none comparable
- Summary: wax tests: 0 ✓, 69 ✗, 0 ⊘ skipped in 6 tests, 2510 s (baseline's own summary not comparable: different tests)
- NEWLY FAILING (vs baseline): none comparable; NEWLY PASSING: 0
- NEW red lines by file:
  test_hintcensus0.sh.txt: 12 red, 0 green
  test_hintcensus1.sh.txt: 9 red, 0 green
  test_hintcensus2.sh.txt: 14 red, 0 green
  test_hintcensus3.sh.txt: 13 red, 0 green
  test_hintcensus4.sh.txt: 10 red, 0 green
  test_hintcensus5.sh.txt: 11 red, 0 green
  (all 69 are red; the census prints one ✗ HINT/HINTFAIL line per file; 6 are "unused pure function value" hints: samples/modules/main.wax, samples/modules/modules.wax, test/test_binding.wax, test/test_dynamic.wax, test/test_signals.wax ...; the rest HINTFAIL = compile failures of *_wanted, todo and wax/types files)
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (7.8M)
- Run: ~42 min (2510 s); slot waits on the job-slot up to 600 s appeared
- Note: first-choice branch land-cloud-unused-pure-value-3 was already claimed by another run; this run took -count5 (pushed claim).
