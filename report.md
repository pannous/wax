# Cloud landing suite: land-cloud-library-searched-rebased

## Setup warnings
none

- Branch: land-cloud-library-searched-rebased, 3e412c5c "chore: cloud run of the touched areas"; first parent ebaa61f5; main 7c0b2b66
- Areas: from the commit's `cloud-areas:` line
- Areas asked: modules global_write shared_library
- Areas run: modules global_write shared_library (4 test files: test_global_write.wax, wax/test_hello.sh, wax/test_modules.wax, wax/test_shared_library.wax; hello is the preflight)
- Baseline: 1ed4849b, 40 minutes old, "wax full suite 6855 ✓, 275 ✗ in 508 tests"
- This run: wax tests: 138 ✓, 1 ✗, 0 ⊘ skipped in 4 tests, 347 s
- Newly failing: none
- The one red is also red in the baseline: ✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2" (wax/test_modules.wax)
- NEW lines: none
- Newly passing: none (the baseline's red "two modules that each declare the same name..." sits in test_modules_wanted, which was not asked)
- Native wax built: yes (hello green; installed wax not needed)
- Compiler packed: yes (wax1-7a88eb864f241c75, 8.0M)
- Setup: 34 s; run: about 6 min
