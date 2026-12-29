INCOMPLETE: certificates did not finish (killed by guarded.sh at its 3600 s cap, exit 137); its law-by-law checks after html.laws were not run

# Cloud landing suite: land-cloud-eleventh-verify

## Setup warnings
none

- Branch: land-cloud-eleventh-verify, dd99217 "test: the provers' tidied names, laws and arithmetic"; first parent 89d79b1; main 6b051aa
- Areas: from the commit's `cloud-areas:` line: theory_verify theory_arithmetic certificates law_runs direct_run_proof_steps
- Areas asked: certificates, direct_run_proof_steps, law_runs, theory_arithmetic, theory_verify. Areas run: the same five (test_theory_verify_wanted.wax ran too); certificates ran to the cap, not to its end.
- Samples: not asked.
- Baseline: 7538b47, 15 minutes old (full suite): 6583 ✓, 287 ✗ in 502 tests
- This run: wax tests: 362 ✓, 22 ✗, 0 ⊘ skipped in 6 tests, 3602 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-5b6098b05c4e7fb4, 7.8M).
- Setup: 49 s. Run: about 60 minutes.

## Newly failing (vs baseline, by test name)
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of 3600 s, last in: .../wax-seed/verify.wasm --seed ... --certificates --certify /home/user/wax/data/certify-check/html.laws.certs ... /home/user/wax/lib/html.laws.wax

(The other 20 red lines of this run, in test_theory_arithmetic, test_theory_verify and test_theory_verify_wanted, are already red in the baseline.)

## NEW lines (test file not in baseline): none
## Newly passing: run.txt reports one fixed (green, previously recorded red): wax/test_theory_verify.wax: a proposition implies itself by the function giving its proof
## NOT RUN: none other than the unreached tail of certificates (certify --check of the law files after html.laws)
