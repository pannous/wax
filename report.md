# Cloud landing run: land-cloud-tool-read-3

## Setup warnings
none

NOTE: the baseline (test/results.txt) holds no result of test_tool_proof/checker_proof/language_proof/laws_proof, so every red line is NEW (not comparable); no newly passing.

- Branch: land-cloud-tool-read-3, 0dfc871c, "test: the cloud's run of tool-read-3"; first parent 1bcce7e7; main 7d871670
- Areas: from the commit's cloud-areas line (not whole suite)
Areas asked: tool_proof checker_proof language_proof laws_proof
Areas run: tool_proof checker_proof language_proof laws_proof (all 4 result files present)
- Baseline: ae2a9c8a 3 hours ago (full suite 6715 ✓, 275 ✗ in 504 tests)
- This run: wax tests: 47 ✓, 16 ✗, 0 ⊘ skipped in 4 tests, 6439 s; failed: test_checker_proof.sh test_language_proof.sh test_tool_proof.sh
- Newly failing vs baseline: none comparable (baseline lacks these files)
- NEW red lines by file: checker_proof 11, language_proof 4, tool_proof 1 (laws_proof green)
- Likely cause: guarded.sh: killed a runaway: lean took 9.0 GB, past the cap of 9 GB (lean -R . -o terms_forms.olean terms_forms.lean) — the Lean memory cap on this sandbox, so the reds are probably resource, not logic ('or the machine had no room for it').
- Native wax built: yes (hello green, 13 ✓); compiler packed: yes (/tmp/build.tar.xz, 8.2M)
- Run: 107 min

Red lines:
regressions, red and not in test/reds.txt:
wax/test_checker_proof.sh: Lean takes every module about the checker, no theorem left open
wax/test_checker_proof.sh: a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
wax/test_checker_proof.sh: a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
wax/test_checker_proof.sh: a run that makes a constant at its first read ends as one that had it from the start
wax/test_checker_proof.sh: equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
wax/test_checker_proof.sh: so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits
wax/test_checker_proof.sh: the checker's emitted module, once loaded and started, has the store its calls begin with
wax/test_checker_proof.sh: the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
wax/test_checker_proof.sh: the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license
wax/test_checker_proof.sh: this program's statements, evaluated, end in a state these theorems start from
wax/test_checker_proof.sh: whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps
wax/test_language_proof.sh: Lean takes every module, no theorem left open
wax/test_language_proof.sh: a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
wax/test_language_proof.sh: the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
wax/test_language_proof.sh: the kernel's emitted module, once loaded and started, has the store those calls begin with
wax/test_tool_proof.sh: test_tool_proof.sh ran to its end
