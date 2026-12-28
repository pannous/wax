# Cloud landing suite: land-cloud-certificates-check-unfixed

## Setup warnings
none

- Branch: land-cloud-certificates-check-unfixed, eeb6468, "test: the library certificates check on main without its fix, never to land"
- First parent: 581bf9b; origin/main: 581bf9b
- Areas: from cloud-areas line: hello certificates
- Areas asked: hello certificates; Areas run: hello certificates (both ran; hello 13 ✓ 0 ✗)
- Baseline: d15daec (2 hours old), whole suite: 6429 ✓, 288 ✗, 23 ⊘ in 501 tests; it holds no red line for test_certificates.sh
- This run: wax tests: 37 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 3616 s; failed: wax/test_certificates.sh

## NEWLY FAILING
- ✗ wax verify of a library file leaves wax's own certificates as they are: got  , expected kept kept
- ✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: /home/user/wax/data/wax-tests/wax1-684a805eba005833/bin/wax /home/user/wax/data/wax-tests/wax1-684a805eba005833/bin/wax-seed/wax.wasm /home/

## NEW lines (file not in baseline): none
## Newly passing: 0
## NOT RUN: none
- Native wax built: yes (hello green). Compiler packed: yes (wax1-684a805eba005833, 7.2M).
- Setup: 35 s. Run: about 61 minutes (certificates test hit the 3600 s guard cap).
