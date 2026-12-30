# Cloud landing suite: land-cloud-cut-position-hint

## Setup warnings
none

- Branch: land-cloud-cut-position-hint, ec8930ef, "test: the note at the ends of a cut in the cloud"
- First parent: 9ed11505 (fetched); main: 3f03a706 (at report time)
- Areas: cloud-areas line present. Areas asked: samples dynamic direct_run_proof_steps raise texts ranges lists indexing_page lists_page range_page matching_lists functions_calls rules
- Areas run: all 17 test files of those areas ran, each has a result file (samples folder present; test_samples.sh ran ✓)
- Baseline: 59eb03c5, 21 minutes old, full suite 6737 ✓, 273 ✗
- This run: wax tests: 619 ✓, 1 ✗, 3 ⊘ skipped in 17 tests, 2982 s
- Native wax built: hello green with the tree's compiler (no build errors noted). Compiler packed: yes (wax1-3c64c3d4c3a81229, 7.9M)
- Setup: 36 s; run: ~50 min

## NEWLY FAILING (1)
✗ wax/test_direct_run_proof_steps.wax: a proposition with a witness stands beside a page's markup: got "hint: .../bin/wax-seed/lib/text.wax line 134:35: at + (#mark) is a position, counted from 1: this is the item t#(at + (#mark)): if at == 0 then ø else [t[0:at], t[at + #mark:]]\n1", expected "1"
(passes on main's baseline; the branch's new position hint is printed as a stray hint line from lib/text.wax:134 into the program's output.)

## NEW lines: 0
## NEWLY PASSING: 0
