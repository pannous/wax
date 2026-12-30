# Cloud landing suite: land-cloud-use-line-versions

## Setup warnings
none

- Branch: land-cloud-use-line-versions, ef5eb367, "test: use-line-versions in the cloud"; first parent 81c8fac5; main 1858f4ff
- Areas: from the commit's `cloud-areas:` line. Areas asked: packages modules modules_wanted cli files sandbox script_wanted shell site guardrails library format_wanted javascript process. Areas run: all of them; every one has a result file (test_cli, library_names_wanted, process, script_wanted, shell, wax/{cli,cli_wanted,files,format_wanted,guardrails,hello,javascript,library,modules,modules_wanted,packages,sandbox,site}).
- Baseline: 3813c600, 3 hours ago, full suite 6663 ✓, 275 ✗, 23 ⊘ in 503 tests
- This run: 503 ✓, 8 ✗, 1 ⊘ skipped in 17 tests, 1633 s
- NEWLY FAILING (1):
  - ✗ a version in the use line is refused: got , expected pin it in packages.wax   (wax/test_packages.sh; the run also lists it as red and not in test/reds.txt)
- Other reds (7, all already red in the baseline): one-fit, long-file, same-shape, one-owner, in-tree, copied-growth (guardrails), "a compiled module and the program using it share the values of a file both use" (modules: got "0", expected "2")
- NEW lines: none
- NEWLY PASSING: 0
- Native wax built: yes (the tree's compiler was built; hello green: 13 ✓)
- Compiler packed: yes (wax1-b7e1b536bfeb6856, 7.9M)
- Run: about 27 minutes
- Note: the first-choice branch land-cloud-use-line-versions-2 had already been claimed by another run, so this run took the next one.
