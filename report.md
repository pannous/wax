HELLO FAILED: no verdict, the suite did not run

# Landing suite: land-cloud-error-place-form

## Setup warnings
none

- Branch: land-cloud-error-place-form, 42ed578, "feature(minor): an error says its place as file:line:column, the form editors open"
- First parent: 6899916; main: 6899916
- Areas: whole suite (no cloud-areas line), but not run because hello failed
- Toolchain: installed OK (about 345 s setup). Native wax build: no build.log error found. Compiler not packed (hello red).
- Hello: `wax tests: 12 ✓, 1 ✗ in 1 tests, 10 s; failed: wax/test_hello.sh`
- Failing: `wax/test_hello.sh: a refusal names the user's line: got , expected line 2:1`
  test/wax/test_hello.sh:11 greps the refusal for `line [0-9]*:[0-9]*`. The branch's new output form is `file:line:column`, so the grep matches nothing. The branch did not update this check.
