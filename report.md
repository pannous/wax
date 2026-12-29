# Cloud landing suite: land-cloud-color-laws-2

## Setup warnings
none

Branch: land-cloud-color-laws-2, fdeacb4 "test: color-laws again"; first parent 6a3b5a7; main bad3e8e.
Areas: from the commit's cloud-areas line (not the whole suite). Areas asked: certificates law_runs. Areas run: certificates law_runs.
Baseline: bad3e8e (3 hours ago) full suite 6438 ✓, 288 ✗ in 501 tests; it holds test_certificates.sh and test_law_runs.wax as passing.
This run: wax tests: 78 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 3602 s; failed: wax/test_certificates.sh

NEWLY FAILING (both from one cause: test_certificates.sh hit guarded.sh's 3600 s whole-test cap and was killed, exit 137):
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: /home/user/wax/data/wax-tests/wax1-cefc90ff40410399/bin/wax /home/user/wax/data/wax-tests/wax1-cefc90ff40410399/bin/wax-seed/wax.wasm /home/

NEW lines: none. NEWLY PASSING: 0. test_law_runs.wax: all green (673 s).
Note: the certificates test took 3601 s here (baseline passes it); this may be a cloud slowness or timeout problem rather than a regression. The last process killed was wax-seed/wax.wasm on certificates.437/other/prove/verify.wax. Earlier 'job-slot.sh waited 600 s' notes show verify.wasm jobs held both slots.
Native wax built: yes (tree's wax1-cefc90ff40410399 used). Compiler packed: yes (7.2 MB). Setup: ~9 min (toolchain script, 1798512760 start approx). Run: ~60 min.
