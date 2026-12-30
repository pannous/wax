# Cloud landing suite: land-cloud-law-run-ends

## Setup warnings
none

- Branch: land-cloud-law-run-ends, df92cad6, "test: a check never runs the program's end"; first parent c913178b; main 3f03a706
- Areas (from the commit's cloud-areas line, not the whole suite): library native law_runs verified_build hello
- Areas asked: hello law_runs library native verified_build
- Areas run: hello law_runs library native verified_build (6 result files; library names wanted also ran). Nothing NOT RUN, nothing INCOMPLETE.
- Baseline: 59eb03c5, 2 hours old (full suite 6737 ✓, 273 ✗, 23 ⊘ in 504 tests)
- This run: wax tests: 473 ✓, 0 ✗, 3 ⊘ skipped in 6 tests, 1843 s
- NEWLY FAILING: none. NEW lines: none. 0 red lines in the run.
- Newly passing: not listed; the baseline's reds are in other areas.
- Skipped (3, all in native): no static libwarp_wasmtime.a; root reads every file; SDL3 not in the setup.
- Notes: run.sh printed 3 "Killed" lines from guarded.sh and job-slot.sh reported a 600 s wait on check.wasm/verify.wasm, but no test ended red.
- Native wax built: yes (hello green). Compiler packed: yes (wax1-df015256cafa2d73, 7.9M).
- Run: about 31 minutes.
