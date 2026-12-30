# Cloud landing suite: land-cloud-twentysixth-ranges

## Setup warnings
none

- Branch: land-cloud-twentysixth-ranges, 09efee0, "test: the checker proof with simplify-ranges, without missing-cast"
- First parent: 30c8ce7; main: 0e0eba4
- Areas: from the commit's `cloud-areas:` line (not the whole suite). Areas asked: checker_proof language_proof. Areas run: checker_proof language_proof (test_checker_proof.sh, test_language_proof.sh).
- Baseline: main's test/results.txt, last committed ed7de67, 4 hours ago. Its summary: `wax tests: 6620 ✓, 281 ✗, 23 ⊘ skipped in 502 tests, 9801 s`. It holds no failing line from these two areas that this run's files could be matched to.
- This run: `wax tests: 51 ✓, 0 ✗, 0 ⊘ skipped in 2 tests, 4179 s`
- NEWLY FAILING: none (0 ✗ lines in this run).
- NEW lines (test file absent from the baseline): none.
- NEWLY PASSING: 0. The baseline's ✗ lines carry no file name, so none could be tied to these two files.
- NOT RUN: none.
- Native wax: the tree's wax built (data/wax-tests/wax1-aa50d34fd8d3bcf1/bin/wax). Hello was green (13 ✓).
- Compiler packed for the Mac: yes (wax1-aa50d34fd8d3bcf1, 7.9M).
- Setup: 52 s. Run: about 70 min; language_proof restarted partway.
