# Cloud landing suite: land-cloud-sixtyfirst-tip

## Setup warnings
none

- Branch: land-cloud-sixtyfirst-tip, c6db12a0, "test: areas for the cloud"; first parent bdf564a9; origin/main 26b53cf7
- (The push that triggered this routine was land-cloud-fiftyeighth-lists; the newest unclaimed branch by committer date was this one, so it ran.)
- Areas: from the commit's cloud-areas line
- Areas asked: cloud_toolchain direct_run_proof_steps drawing exact frames hello json_class library_page modules native samples shaders storage wgsl 
- Areas run: all of them; every one has a result file (hello json_class storage exact native modules direct_run_proof_steps shaders wgsl drawing frames library_page samples cloud_toolchain). Samples folder present. NOT RUN: none.
- Baseline: 1ed4849b, 4 minutes old (full suite: 6855 ✓, 275 ✗ in 508 tests)
- This run: wax tests: 469 ✓, 3 ✗, 6 ⊘ skipped in 17 tests, 1856 s
- Native wax built: yes (hello green, 13 ✓)
- Compiler packed: yes (wax1-1db1e21613da86fd, 8.0M)
- Setup: 36 s; run: about 31 minutes

## NEWLY FAILING (2, both in wax/test_native.sh)
- ✗ wax verify gives each axiom and law its verdict, from any folder: got certificates: 486 hit, 104 unasked, 0 kernel changed, 0 axiom gone, 14 type changed, 0 value changed, 0 other question
- ✗ wax verify leaves a program's on exit alone: got certificates: 679 hit, 272 unasked, 0 kernel changed, 0 axiom gone, 12 type changed, 0 value changed, 0 other question

Also red, already red in the baseline: a compiled module and the program using it share the values of a file both use: got "0", expected "2" (test_modules).

## NEW lines (file not in baseline): none
## NEWLY PASSING: 2 (red in baseline, green here; first 20)
a proposition with a witness stands beside a page's markup
an enum's parameter p is its own, not the p of a library
