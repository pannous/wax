# Cloud landing suite: land-cloud-tool-read-5

## Setup warnings
none

Branch land-cloud-tool-read-5 6ffc6944 test: the cloud's run of tool-read-5; first parent 35cb491f; main 3f03a706
Areas asked: tool_proof language_proof laws_proof checker_proof (cloud-areas line); areas run: the same 4 (test_hello also ran as check)
Baseline: 59eb03c5, 2 hours old, full suite 6737 ✓, 273 ✗ in 504 tests; it holds none of the 4 proof test files' lines, so every red here is NEW.
This run: wax tests: 48 ✓, 15 ✗, 0 ⊘ skipped in 4 tests, 5167 s; failed: wax/test_checker_proof.sh wax/test_language_proof.s

NEWLY FAILING vs baseline: none (all reds are in files the baseline lacks)
NEW red lines by file: checker_proof 11, language_proof 3, tool_proof 1 (15 total):
✗ Lean takes every module about the checker, no theorem left open: got ./traced.said:traced.lean:406:0: error: unexpected identifier; expected command, expected 
✗ Lean takes every module, no theorem left open: got ./beginning.said:beginning.lean:47:104: error: Application type mismatch: The argument, expected 
✗ a finished call of the checker's emitted functions lets in only what the rules license, or the machine had no room for it: got program_compiles rests on Classical.choice, Quot.sound, propext
✗ a program that has read none of the checker's constants yet makes an environment of the empty world, and each statement that ends leaves one from which the next may start: got , expected environment_started rests on Classical.choice, Quot.sound, propext
✗ a run that makes a constant at its first read ends as one that had it from the start: got , expected runs_like rests on Classical.choice, Quot.sound, propext
✗ equality with its laws, and what is true and false with its laws, come in by steps the rules license and leave an environment the next may start from: got , expected equality_declared_made rests on Classical.choice, Quot.sound, propext
✗ so does what the kernel declares by itself, equality, true and false, the counts and the ints, where no promise waits: got , expected laws_ready_first rests on Classical.choice, Quot.sound, propext
✗ test_tool_proof.sh ran to its end: got stopped
✗ the checker's emitted module, once loaded and started, has the store its calls begin with: got program_loaded is not checked: one before it failed, expected program_loaded rests on Classical.choice, Quot.sound, propext
✗ the counts and the ints, with the shortcuts bound to their functions, come in by steps the rules license: got , expected count_declared_made rests on Classical.choice, Quot.sound, propext
✗ the kernel inside the shipped wax verify is the kernel of these theorems: each of its functions there is what its forms compile to, and whoever calls them in any order holds only what the rules license: got shipped_checker is not checked: one before it failed, expected shipped_compiles rests on 
✗ the kernel program's emitted main, called in the store its loading leaves, passes yes, yes, no, yes, yes and yes on to the host, each on its line, or the first bytes of that and the program ends: got program_says rests on Classical.choice, Quot.sound, propext
✗ the kernel's emitted module, once loaded and started, has the store those calls begin with: got program_loaded rests on Classical.choice, Quot.sound, propext
✗ this program's statements, evaluated, end in a state these theorems start from: got , expected the program opens where the theorems start: true
✗ whoever calls these functions one after the other, in any order, and hands on what they were given, holds an environment that came of the empty world by licensed steps: got , expected Serves.call rests on Classical.choice, Quot.sound, propext

Newly passing: 0 (271 baseline reds belong to files not run)
Notes: reds are mostly 'rests on Classical.choice, Quot.sound, propext' axiom checks and two Lean errors (traced.lean:406, beginning.lean:47); test_tool_proof.sh got 'stopped'.
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-6c9891a6546c4024, 8.2M). Setup 36 s. Run 86 min.
