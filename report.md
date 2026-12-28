# Cloud landing suite: land-cloud-site-diagnosis

## Setup warnings
none

- Branch: land-cloud-site-diagnosis, 1e7ff03, "chore: cloud run of todo-samples-run on main"
- First parent: f07b580 (HEAD^1 not resolvable in the clone; value from earlier rev-parse); main: 581bf9b
- Areas asked: site (from the commit's cloud-areas line). Areas run: site (test/wax/test_site.wax)
- Baseline: d15daec, 2 hours ago (full suite, 6429 ✓, 288 ✗, 23 ⊘ in 501 tests). It holds no test_site file.
- This run: wax tests: 3 ✓, 3 ✗, 0 ⊘ skipped in 1 tests, 272 s
- Newly failing: none by name against the baseline.
- NEW (test file absent from baseline): wax/test_site.wax, 3 red lines. They are diagnostic probes with expected "?", so they print their output for diagnosis:
  - ✗ DIAGNOSE build: got ["0", ".../heard site: the site of .../heard.wax"], expected ["?"]
  - ✗ DIAGNOSE files: got ".../heard site:\ntotal 220 ... app.wasm 204405, coi-serviceworker.js, index.html, web/ ..."
  - ✗ DIAGNOSE grep: got "c\tc\tstrnlen ... status 0 ... wax.declareduse markup", expected "?"
- Newly passing: 0
- Native wax built: yes (hello green, 9 s). Compiler packed: yes (wax1-3e2e2c745c0a7f80, 7.3M)
- Setup: 51 s. Run: about 4.5 min (272 s).
