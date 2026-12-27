# Cloud landing suite: land-cloud-exact-roots-2

## Setup warnings
none

- Branch: land-cloud-exact-roots-2, c0e9de2, "feature(minor): roots are exact without a use, √2 * √2 is 2 and ∛27 is 3, each a float where one is wanted"
- First parent: f386dc2; origin/main: 1bf7477
- Areas: whole suite (no cloud-areas line). Areas asked: none. Areas run: all. Samples folder present.
- Baseline: 021e2af 2 hours ago (a full-suite commit on main at f386dc2)
- This run: wax tests: 6249 ✓, 341 ✗, 23 ⊘ skipped in 500 tests, 13473 s; failed: test_R_wanted.
- Baseline: wax tests: 6295 ✓, 309 ✗, 23 ⊘ skipped in 499 tests, 10704 s; failed: test_R_wanted.
- Native wax built: yes (hello green); compiler packed: yes (build.tar.xz)
- Setup 35 s (plus hello 13 s); run about 225 min wall.
- NOT RUN: none found. Baseline had 307 distinct red test names, this run 339.
- NEW (test file absent from baseline): not computed.
- NEWLY PASSING: 0

## NEWLY FAILING: 32 (full text, first 300 characters)
✗ a certificate one build signed is taken by another build of the same kernel: got r: Proved 0, wax: no module at /home/user/wax/data/wax-tests/certificates.2319/other.wasm 0, expected r: Proved 0, r: Proved 0
✗ a function of a Python object is called without arguments: got line 18:105: (Call call (Call # (Call call (Call # fractions "Fraction") "3/4") "conjugate")) is any, so .numerator reads two ways: the entry (Call call (Call # (Call call (Call # fractions "Fraction") "3/4") "conjugate"))["numerator
✗ a program collecting itself while paused runs on: got GC heap out of memory, expected done
✗ a program that paused collecting stops when its heap is full: got GC heap out of memory, expected GC paused and heap full
✗ a program that resumed collecting runs on: got GC heap out of memory, expected done
✗ a seed folder holding no wax source builds a native executable: got , expected Hello
✗ a seed folder holding no wax source compiles hello and a program using a library module: got , expected Hello
✗ a type without the trait's operation is refused naming the trait: got "refused by argument type\nrefused by argument type", expected "refused by argument type"
✗ effects of an untyped function nothing calls is refused naming its parameter's types: got [], expected ["x may be int"]
✗ lib/exact.wax compiles alone: got this list has no item at this place
✗ lib/exact_reals.wax compiles alone: got lib/extra/real_field.wax line 34:1: no enum the program declares has this case: algebraic
✗ lib/extra/exact_roots.wax compiles alone: got lib/extra/exact_roots.wax line 2:12: nothing defines Real, neither the program nor the library; did you mean Read?: Real
✗ lib/extra/real_field.wax compiles alone: got hint: lib/extra/real_field.wax line 681:47: the nearer text does not take (exact) as it is, so this calls the other:
✗ lib/math.wax compiles alone: got this list has no item at this place
✗ lib/polynomials.wax compiles alone: got this list has no item at this place
✗ lib/reals.wax compiles alone: got this list has no item at this place
✗ lib/roots.wax compiles alone: got this list has no item at this place
✗ samples/laws/kitchensink.wax compiles: got /home/user/wax/samples/laws/kitchensink.wax line 255:10: ⌋ comes from math, which kitchensink cannot use: name it otherwise: test ⌊3.7⌋ == 3, expected 
✗ samples/numbers/quadratic.wax prints its kept text: got <  --- status 1, said: show: no show takes this value's type , expected 
✗ test_draw_elsewhere.wax compiled and ran
✗ test_operators.wax compiled and ran
✗ test_site.wax compiled and ran
✗ test_use_page.wax compiled and ran
✗ test_wgsl.wax compiled and ran
✗ the native wax runs wax's compiler from its source: got , expected Hello
✗ the norm bars ‖x‖ give an absolute value: got line 4:54: no * takes (Real, function); the nearest:, expected it compiles
✗ use name finds the library's own module before its folders': got "cannot read library_root/types.wasm/lib/roots.wax", expected "root"
✗ wax build works from a folder outside the tree: got , expected Hello
✗ wax format closes a pair of signs: got "use math\n\nprint ‖ - 5‖ + ⌊2.7⌋", expected "use math\n\nprint ‖-5‖ + ⌊2.7⌋"
✗ wax's compiler run from its source uses a library module: got , expected yes
✗ ⌈2.2⌉: got line 15:20: ⌉ comes from math, which test_number_wanted cannot use: name it otherwise: check("⌈2.2⌉", ⌈2.2⌉, 3), expected it compiles
✗ ⌊2.7⌋: got line 14:20: ⌋ comes from math, which test_number_wanted cannot use: name it otherwise: check("⌊2.7⌋", ⌊2.7⌋, 2), expected it compiles
