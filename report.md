# Landing suite: land-cloud-after-release-1

## Setup warnings
none

- Branch: land-cloud-after-release-1, 197eb46, "test: the whole suite on the branches waiting for the release"; first parent ddeb362; main 44ee516
- Areas asked: (none) — whole suite. Areas run: whole suite (502 tests). Samples folder present (43 entries).
- Baseline: d15daec (3 hours ago) "chore: wax full suite ... at 32efa78"
  - base: wax tests: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests
  - new:  wax tests: 6421 ✓, 294 ✗, 23 ⊘ in 502 tests, 15682 s
- NEWLY FAILING (6, all Lean/proof tests; likely heavy-lean/timeout, 1 got a killed run — test_certificates hit its 3600 s cap, exit 137):
  - ✗ test_certificates.sh exited 137
  - ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway ... verify.wasm
  - ✗ Lean takes every module about the checker, no theorem left open: got ./statements_made.said:statements_made.lean:436:45: error: no function 62#276 λ ...
  - ✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
  - ✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
  - ✗ the library's big ints ... are compiled to what their forms mean: got   trimmed(list<int>) → Magnitude
- NEW lines (test file not in baseline): 0 identified separately
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-e9bdbc7123734a2e, 7.4M)
- Setup 45 s; hello 11 s; run 15682 s (~261 min; slow sandbox, lean tests killed by guard)
