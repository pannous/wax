# Cloud landing suite: land-cloud-exact-roots
## Setup warnings
none
Branch land-cloud-exact-roots f2eeae1 "feature(minor): roots are exact without a use, √2 * √2 is 2 and ∛27 is 3, each a float where one is wanted"; first parent 67aa4c4; main 67aa4c4.
Areas: whole suite (no cloud-areas line). Areas asked: (none). Areas run: all.
Baseline: ae7c959 (31 min old) wax tests: 6282 ✓, 309 ✗, 23 ⊘ skipped in 498 tests, 11192 s; fa
This run: wax tests: 6204 ✓, 347 ✗, 23 ⊘ skipped in 499 tests, 20178 s; fa
Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (7.1M). Setup 38 s; run ~336 min. Samples folder present. The box was slow: several time-cap kills (Killed lines), so some reds may be timeouts (test_language_proof.sh exited 137, certificates, time_cap, theory_*).
NEW lines: none counted separately. Newly passing: 0.
## NEWLY FAILING (38, by name)
✗ --backtrace shows the function the cap ended
✗ a certificate one build signed is taken by another build of the same kernel
✗ a function of a Python object is called without arguments
✗ a program collecting itself while paused runs on
✗ a program that paused collecting stops when its heap is full
✗ a program that resumed collecting runs on
✗ a seed folder holding no wax source builds a native executable
✗ a seed folder holding no wax source compiles hello and a program using a library module
✗ a type without the trait's operation is refused naming the trait
✗ an endless loop ends at the cap, what it printed out
✗ effects of an untyped function nothing calls is refused naming its parameter's types
✗ lib/exact.wax compiles alone
✗ lib/exact_reals.wax compiles alone
✗ lib/extra/exact_roots.wax compiles alone
✗ lib/extra/real_field.wax compiles alone
✗ lib/math.wax compiles alone
✗ lib/polynomials.wax compiles alone
✗ lib/reals.wax compiles alone
✗ lib/roots.wax compiles alone
✗ samples/graphics/ez_forest.wax prints its kept text
✗ samples/laws/kitchensink.wax compiles
✗ samples/numbers/quadratic.wax prints its kept text
✗ test_certificates.sh ran to its end
✗ test_draw_elsewhere.wax compiled and ran
✗ test_language_proof.sh exited 137
✗ test_language_proof.sh ran to its end
✗ test_operators.wax compiled and ran
✗ test_site.wax compiled and ran
✗ test_use_page.wax compiled and ran
✗ test_wgsl.wax compiled and ran
✗ the native wax runs wax's compiler from its source
✗ the norm bars ‖x‖ give an absolute value
✗ use name finds the library's own module before its folders'
✗ wax build works from a folder outside the tree
✗ wax format closes a pair of signs
✗ wax's compiler run from its source uses a library module
✗ ⌈2.2⌉
✗ ⌊2.7⌋

Likely real, matching the branch's subject (got text):
✗ lib/exact.wax compiles alone: got this list has no item at this place
✗ lib/exact_reals.wax compiles alone: got lib/extra/real_field.wax line 34:1: no enum the program declares has this case: algebraic
✗ lib/extra/exact_roots.wax compiles alone: got lib/extra/exact_roots.wax line 2:12: nothing defines Real, neither the program nor the library; did you mean Read?: Real
✗ lib/extra/real_field.wax compiles alone: got hint: lib/extra/real_field.wax line 681:47: the nearer text does not take (exact) as it is, so this calls the other:
✗ lib/math.wax compiles alone: got this list has no item at this place
✗ lib/polynomials.wax compiles alone: got this list has no item at this place
✗ lib/reals.wax compiles alone: got this list has no item at this place
✗ lib/roots.wax compiles alone: got this list has no item at this place
✗ samples/laws/kitchensink.wax compiles: got /home/user/wax/samples/laws/kitchensink.wax line 255:10: ⌋ comes from math, which kitchensink cannot use: name it otherwise: test ⌊3.7⌋ == 3, expected 
✗ test_certificates.sh ran to its end: got stopped after 60 minutes, guarded.sh: killed a runaway: it took longer as a whole than its cap of , last in: /home/user/wax/data/wax-tests/certificates.8156/fresh/bin/wax /home/user/wax/data/wax-tests/certificates.8156/fresh/bin/wax-seed/verify.wasm --see
✗ test_operators.wax compiled and ran
✗ the norm bars ‖x‖ give an absolute value: got line 4:54: no * takes (Real, function); the nearest:, expected it compiles
✗ use name finds the library's own module before its folders': got "cannot read library_root/types.wasm/lib/roots.wax", expected "root"
✗ wax format closes a pair of signs: got "use math\n\nprint ‖ - 5‖ + ⌊2.7⌋", expected "use math\n\nprint ‖-5‖ + ⌊2.7⌋"
✗ ⌈2.2⌉: got line 15:20: ⌉ comes from math, which test_number_wanted cannot use: name it otherwise: check("⌈2.2⌉", ⌈2.2⌉, 3), expected it compiles
✗ ⌊2.7⌋: got line 14:20: ⌋ comes from math, which test_number_wanted cannot use: name it otherwise: check("⌊2.7⌋", ⌊2.7⌋, 2), expected it compiles
