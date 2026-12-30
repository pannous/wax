UNFINISHED: no verdict. The playground test was Killed (SIGKILL on the guarded test process, likely memory), so no `wax tests: ` summary line was printed.

# Cloud landing suite: land-cloud-playground-build-memory

## Setup warnings
none

- Branch: land-cloud-playground-build-memory, 066aa115, "test: the playground's build stays below the memory cap"
- First parent: 4cb197c3; main: 33d6f79f
- Areas: from the commit line `cloud-areas: hello playground`
- Areas asked: hello playground
- Areas run: hello (13 ✓, 0 ✗), playground (result file empty, process Killed: NOT RUN)
- NOT RUN: test_playground.sh (no ✓/✗ lines)
- Baseline: 9917167b, 50 minutes old, full suite 6761 ✓, 274 ✗ (not comparable for these areas)
- Newly failing: none seen; newly passing: none
- Native wax built: yes (hello green); compiler packed: yes (wax1-3ea1ba7a294ee0a2, 8.0M)
- Setup: 36 s; run: ~2 min
- The Killed line was `run.sh: line 310: 24886 Killed "$guarded" ... one_test`. This is the memory behaviour the commit's test targets; it may reproduce the bug on the 16 GB sandbox.
