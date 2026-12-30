# Cloud landing suite: land-cloud-enum-named-key

## Setup warnings
none

Branch: land-cloud-enum-named-key, c56747f6, "test: enum-named-key in the cloud". First parent: not determinable (deepen fetch failed). main: 8e783c6b.
Areas: from the commit (cloud-areas line).
Areas asked: dynamic direct_run_proof_steps modules overloading rules samples
Areas run: same (10 tests).
Baseline: 8e783c6b, 48 min old: 6697 ✓, 284 ✗ in 504 tests (full suite).
This run: wax tests: 253 ✓, 4 ✗, 3 ⊘ skipped in 10 tests, 1970 s; failed: wax/test_modules.wax wax/test_overloading_wanted.wax 
Newly failing: none (all 4 red lines also red in the baseline).
NEW lines: none.
Newly passing: none identifiable within the areas run (the baseline covers the whole suite).
Red lines:
✗ a compiled module and the program using it share the values of a file both use: got "0", expected "2"
✗ a program's own refl() replacing the language's word is refused, naming refl: got no, expected yes
✗ a program's own True := 0 replacing the language's word is refused, naming True: got no, expected yes
✗ a program's own case none, a word for ø, is refused, naming none: got no, expected yes
Native wax built: hello green with the tree's compiler. Compiler packed: yes (7.7M). Setup 36 s; run 1970 s (~33 min).
