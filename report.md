# Cloud landing suite: land-cloud-unused-pure-value-count4

## Setup warnings
none

- Branch: land-cloud-unused-pure-value-count4, c0e6c36 "test: count the hints of unused values"; first parent a061812; main 449507e
- Areas: cloud-areas line present: hintcensus0..5 (Areas asked: hintcensus0 hintcensus1 hintcensus2 hintcensus3 hintcensus4 hintcensus5 ; Areas run: hintcensus0..5, all six have results)
- Note: land-cloud-unused-pure-value-2 was already claimed by another run; this run took the next free branch.
- Baseline: 988419b (2 hours old); it holds no hintcensus test files, so every red line below is NEW.
- Summary: wax tests: 0 ✓, 177 ✗, 0 ⊘ skipped in 6 tests, 2187 s (baseline has no counterpart for these areas)
- Newly failing (known baseline tests): none compared; all 177 red lines are NEW (HINTFAIL <file>: ...): hintcensus0 31, hintcensus1 27, hintcensus2 31, hintcensus3 32, hintcensus4 26, hintcensus5 30
- Examples: lib/draw.wax / lib/host/window_state.wax: "a definition is named by a word, and this name reads as a value ... rename it" at lib/host/native/gpu.wax 1272:93; lib/host/native/paint.wax 9:2 "the nearer paint does not take (list<int>, int, int)"; wax/types/memory_lists.wax 42:1 and texts.wax 203:1 "is a function every program has ... give this one another name".
- Newly passing: 0
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (/tmp/build.tar.xz, 7.8M)
- Setup: ~35 s (toolchain cached); run: 36 min
