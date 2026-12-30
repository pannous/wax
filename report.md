UNFINISHED: no verdict — hello failed: the tree's native wax did not build, and test/wax/run.sh exits 1 before any test runs (retried once, same result).

# Cloud landing suite: land-cloud-markup-laws-ends

## Setup warnings
none

- Branch: land-cloud-markup-laws-ends, 490093b2 "test: a check never runs the program's end, alone"
- First parent: 2c8e3c42; main: 3f03a706
- Areas asked: library native law_runs verified_build hello (from the commit's cloud-areas line); Areas run: none
- Baseline: not compared (no run)
- Summary line: none; native wax built: no; compiler packed: no; toolchain setup 64 s

Failing command: `test/wax/run.sh --wait hello`, whole output:
the tree's native wax did not build: /home/user/wax/wax/extensions/native/run.wax line 392:37: the program changes finishing_instances after this function is defined: write `global finishing_instances` in the function, so it reads finishing_instances as it is when called: item = finishers + EXTERN_BYTES * #finishing_instances

Likely cause: the installed wax (/opt/wax-toolchain/warp/wax) is older than the tree's source, which needs the newer global-declaration rule.
NOT RUN: library native law_runs verified_build hello
