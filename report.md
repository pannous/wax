# Landing suite report
## Setup warnings
none
- Branch: land-cloud-fortyninth-third, fd72ea74, "test: the third group, the page built within its memory"; first parent d56aca6b; main 33d6f79f
- Areas: cloud-areas line present: hello playground native library (areas run; all 5 test files have results). Areas asked: hello, library, native, playground. Areas run: same.
- Baseline: 9917167b, 73 minutes old: "wax tests: 6761 ✓, 274 ✗, 23 ⊘ skipped in 504 tests" (full suite; compared only the files that ran)
- This run: wax tests: 424 ✓, 0 ✗, 4 ⊘ skipped in 5 tests, 1883 s
- Newly failing: none. NEW lines: none. Newly passing: 0 (baseline held no red in these files).
- Run note: wax/test_playground.sh "the page loads" is listed as "fixed, green now" (known red recorded in test/reds.txt, now green). job-slot.sh waited 600 s once for slots held by check.wasm and a hello compile.
- Native wax built: yes (tree's wax1-de99c89a3559a67a). Compiler packed: yes (8.0M).
- Setup 44 s; run 31 min (1883 s). Samples folder present.
