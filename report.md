# Cloud landing suite: land-cloud-joined-thirty

## Setup warnings
none

- Branch: land-cloud-joined-thirty @ 7aa07a8, "chore: cloud run of ten changes together"
- First parent: not obtainable (shallow clone; `git rev-parse HEAD^1` failed). main: f386dc2
- Areas (from the commit's cloud-areas line): modules reflection reflection_dir functions_calls dynamic check direct_run_proof_steps samples
- Areas asked = areas run; every test file has a result. Samples ran.
- Baseline: 28cd9d7 (3 hours old): 6249 ✓, 311 ✗ in 497 tests (full suite)
- This run: 
- NEWLY FAILING: none. NEW lines: none.
- Red lines, both also red in the baseline:
  - f.name: nothing defines name ... (test_reflection_wanted.wax)
  - a compiled module and the program using it share the values of a file both use: got "0", expected "2" (wax/test_modules.wax)
- Newly passing: 0 of the compared tests
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-befe37eeff9fab7b, 5.7M)
- Setup 30 s; run about 36 min (2188 s)
