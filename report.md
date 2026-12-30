# Cloud run: land-cloud-tool-read-2 (areas run)

## Setup warnings
none

FINDINGS: 30 reds in 3 of 4 areas; the lean/memory-heavy proof tests were killed by the sandbox memory cap (9 GB) or fail Lean checks. No verdict of 'clean'.
- Branch: land-cloud-tool-read-2 67fd917 'test: the cloud's run of tool-read-2'; first parent 7a5dbe8; origin/main e135642
- Areas: cloud-areas line present
Areas asked: tool_proof checker_proof language_proof laws_proof
Areas run: tool_proof checker_proof language_proof laws_proof (plus hello)
- Baseline: e135642, 3 hours old: 6709 ✓, 273 ✗ in 504 tests. The baseline holds no result lines of these four test files (no red line for them, 2 lines mention proof.sh as unrelated output), so every red below counts as newly failing by name.
- This run: wax tests: 34 ✓, 30 ✗, 0 skipped in 4 tests, 4956 s; failed: test_checker_proof.sh (23 ✗), test_language_proof.sh (5 ✗), test_tool_proof.sh (2 ✗: exited 137, guarded.sh killed it past the 9 GB cap, biggest process lean terms_forms.lean 6.0 GB). test_laws_proof.sh green.
- Newly failing (30), as listed in /tmp/run.txt 'regressions' (all first 300 chars in results.txt):
  ✗ Lean takes every module about the checker, no theorem left open
  ✗ Lean takes every module, no theorem left open
  ✗ a block the rules let in is typed with nothing supposed, all that it holds, at levels no higher than the block, and names only what is declared
  ✗ a block the rules let in, of types with parameters and indices, one or several, is taken apart no further than its cases allow
  ✗ a block the rules let in, of types without parameters whose cases hold nothing or one value of it, is taken apart no further than the proof of its consistency asks
  ✗ a declaration checked by itself is let in only where the rules license it: a type for a type, a proposition for a law, a value of that type; a promise lets its axiom in the same way
  ✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it
  ✗ a finished call of the kernel's emitted level_same answers whether two levels are one, for all levels
  ✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start
  ✗ a recursor the rules license for such types is the one they are stated with, its type and what it computes to at each case
  ✗ a run that makes a constant at its first read ends as one that had it from the start
  ✗ a settled world that came by the rules is as the proof of its consistency asks
  ✗ a type the checker gives a term is one its rules give it, and two terms it calls equal are equal by them
  ✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from
  ✗ no declaration keeps a promise that its type or its value rests on
  ✗ so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits
  ✗ test_tool_proof.sh exited 137
  ✗ test_tool_proof.sh ran to its end
  ✗ the axioms the kernel lists for a name are each one its declaration comes to, but for a promise that waits, and no other
  ✗ the checker's emitted module, once loaded and started, has the store its calls begin with
  ✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license
  ✗ the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license
  ✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends
  ✗ the kernel's emitted module, once loaded and started, has the store those calls begin with
  ✗ the kernel's emitted module, the runtime in it, is what their forms compile to, and does what is asked of a heap
  ✗ the quotients are let in only where the rules license them
  ✗ this program's statements, evaluated, end in a state these theorems start from
  ✗ types declared together, the recursor of each with them, are let in only where the rules license them
  ✗ what a declaration is said to rest on is each axiom reached from its type and its value, and no other
  ✗ whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps
- NEW lines: 30 (checker_proof 23, language_proof 5, tool_proof 2); newly passing: 0
- Native wax built: yes (hello green). Compiler packed: yes (wax1-83481af803a19407, 8.0M)
- Setup: 5316s total incl. later steps not separable; run ~83 min
- First red line detail: checker_proof 'Lean takes every module about the checker': kept_constants.lean:200:7 Tactic split failed; matching.lean:32:18 Eq.refl constructor error.
