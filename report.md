# Cloud landing suite: land-cloud-internal-messages-shown

## Setup warnings
none

- Branch: land-cloud-internal-messages-shown, 529d323, "chore: areas for the cloud"
- First parent: unavailable (the branch was gone from origin when the deepen fetch ran; the claim cloud-claim/... was pushed first)
- main: e02caede (fetched at the end)
- Areas: the commit's cloud-areas line is empty, so WHOLE SUITE. Areas asked: (none). Areas run: whole suite, 504 tests.
- Newly failing come from wax/test_certificates.sh, wax/test_direct_run_proof_steps.wax, wax/test_library.sh (proof tests; also in the failed list), plus a proposition-page and an enum-proof test.
- Samples folder present; samples ran.
- Baseline: e02caede 10 min old: 6762 ✓, 276 ✗ in 504 tests, 11897 s
- This run: wax tests: 6757 ✓, 286 ✗, 22 ⊘ skipped in 504 tests, 13596 s
- Native wax built: hello green with the tree's compiler (no build errors noted). Compiler packed: yes (wax1-536e20a48c08c6ef, 10M).
- Run: about 227 min (13596 s). Toolchain setup about 9 min.

## NEWLY FAILING (10, by test name, vs baseline)
✗ a law proved by an assumed value rests on it, with its certificate too
✗ a law proved from an assumed function's subtype result rests on that function
✗ a proof read out of an assumed enum's case rests on it
✗ a proof read out of an assumed function's value rests on it
✗ a proof read out of an assumed value of any type rests on it
✗ a proof read out of an assumed value rests on it
✗ a proposition with a witness stands beside a page's markup
✗ an enum whose case holds a proof of not p compiles
✗ an enum's parameter p is its own, not the p of a library
✗ lib/logic.wax verifies

Full got/expected text is in results.txt on this branch. First: ✗ a law proved by an assumed value rests on it, with its certificate too: got later: FAILED, counterexample a = 0

## NEWLY PASSING: 0
NEW (test file absent from baseline): none seen
NOT RUN: none
