# Cloud landing suite: land-cloud-verify-programs-1

## Setup warnings
none

- Branch: land-cloud-verify-programs-1 @ 079ac7c "test: a share of the programs with proofs is verified, never to land"
- First parent: 1b9e34f; main: ee3091e
- Areas asked: verify_part_1 verify_part_2 (from the cloud-areas line); areas run: verify_part_1 verify_part_2 (areas run, not the whole suite)
- Baseline: ee3091e (3 hours old) "wax tests: 6444 ✓, 289 ✗ in 501 tests". The baseline holds neither test file, so both red lines are NEW.
- This run: wax tests: 59 ✓, 2 ✗, 0 ⊘ skipped in 2 tests, 3159 s
- Newly failing (in a file the baseline has): none
- NEW red lines (files not in the baseline): test_verify_part_1.sh 1, test_verify_part_2.sh 1
  - ✗ verifies samples/laws/kitchensink.wax: got 137 , expected 0   (137 = killed, likely a guarded.sh cap or memory)
  - ✗ verifies samples/storage/store.wax: got 1 , expected 0
- Both are reported by the run as "red and not in test/reds.txt".
- The verify jobs waited 600 s for job slots, which the verify.wasm processes held (the run took 3159 s).
- Newly passing: 0
- Native wax built: yes (hello green); compiler packed: yes (wax1-8bd49adf9558210c, 7.2M)
- Setup: 34 s; run: about 53 min
