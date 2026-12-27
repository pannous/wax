# Cloud landing suite: land-cloud-function-any-own-type-1 (whole suite; no cloud-areas line)
Setup warnings: none
Branch: land-cloud-function-any-own-type-1 94d135e — fix: a function kept in a list or a map of any values is taken out and called
First parent: 88a97ba; main: 505f0d9
Note: the trigger named land-cloud-exact-lower-case; per instructions the newest unclaimed branch was run instead.
Areas asked: (none) Areas run: whole suite
Baseline: 505f0d9 (6 min old): wax tests: 6220 ✓, 320 ✗ in 497 tests, 7187 s
This run: wax tests: 6138 ✓, 330 ✗, 22 skipped in 494 tests, 12786 s
Native wax built: yes (hello green). Compiler packed: yes. Setup 35 s. Run ~3.5 h (12786 s).
NEWLY PASSING: 0
NEWLY FAILING (10; names only, normalized):
✗ as! forces a value by the wanted type's lossy rule: an int wraps into a byte
✗ as! wraps 2^63 into an i64
✗ as! wraps an int into an i32: 2^31
✗ as! wraps an int into an i32: 2^40
✗ fields run together are refused, the fix separating them
✗ match mx { 1: 'one' _: 'many' }
✗ switch sx { 1: 'one' 2: 'two' default: 'many' }
✗ test_language_proof.sh exited 137
✗ test_language_proof.sh ran to its end
✗ test_site.wax compiled and ran
test_language_proof.sh exited 137 (killed after running ~1h+; likely timeout/OOM on the slow runner) and test_site.wax failed; may be environmental.
