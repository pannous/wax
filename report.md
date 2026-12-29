# Cloud landing suite: land-cloud-unused-pure-value-count3

## Setup warnings
none

- Branch: land-cloud-unused-pure-value-count3 5e08c7a "test: count the hints of unused values"; first parent 7dba3c5; origin/main ee3091e
- Areas asked: hintcensus0 hintcensus1 hintcensus2 hintcensus3 hintcensus4 hintcensus5
- Areas run: hintcensus0..5 (all six ran; each has a result file). Areas run, not whole suite. Samples not asked.
- Baseline: ee3091e, 3 hours old: 6444 ✓, 289 ✗ in 501 tests (holds no hintcensus test files)
- This run: wax tests: 0 ✓, 176 ✗, 0 ⊘ skipped in 6 tests, 1730 s; failed: wax/test_hintcensus0.sh wax/test_hintcensus1.sh wax
- Newly failing by name: 0 against a baseline that lacks these files; all 176 ✗ lines are NEW (hintcensus0: 30, 1: 31, 2: 26, 3: 28, 4: 31, 5: 30). Newly passing: 0.
- Typical NEW lines (HINTFAIL, one per source file with a hint): lib/draw.wax, lib/host/native/paint.wax, lib/host/window_state.wax (gpu.wax line 1272:93 'a definition is named by a word...'), wax/types/maps.wax (hashed), wax/types/texts.wax (list), test/test_pair_wanted.wax (typing stage reads only kernel forms), test/test_quotient_wanted.wax. Full lines in results.txt.
- Native wax built: yes (hello green, 13 ✓, 8 s). Compiler packed: yes (wax1-308cbb677fe41ce0, 7.2M).
- Setup: 31 s; hello+pack+run: about 33 min (run itself 1730 s).

NEWLY FAILING (first 20 NEW lines):
✗ HINTFAIL lib/draw.wax: lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(array.name + " is float values, and the compute sha
✗ HINTFAIL lib/host/native/paint.wax: hint: lib/host/native/paint.wax line 9:2: the nearer paint does not take (list<int>, int, int) as it is, so this calls the other:
✗ HINTFAIL lib/host/window_state.wax: lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(array.name + " is float values, and the compute sha
✗ HINTFAIL lib/pga_draw.wax: lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(array.name + " is float values, and the compute sha
✗ HINTFAIL lib/wgsl_translation.wax: lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(array.name + " is float values, and the compute sha
✗ HINTFAIL samples/acceleration/gpu_f16.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/advanced/filled_circle.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/clustering/emeans.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/geometry/pga_visual.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/gpu/gpu_visualizer.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/gpu/ocean.wax: hint: samples/gpu/ocean.wax line 178:8: min here calls the function: the nearer min is a Quantity: far = min((origin.y + top) / -ray.y, far_away)
✗ HINTFAIL samples/gpu/stripes.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/graphics/fluid_25d.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/graphics/gallery/hyperboloid.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/graphics/load_bmp.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/graphics/paint_text.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/graphics/tree_study.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/numbers/collatz.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL samples/web/hello_div.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
✗ HINTFAIL test/test_colors_elsewhere.wax: data/wax-tests/wax1-308cbb677fe41ce0/bin/wax-seed/lib/host/native/gpu.wax line 1272:93: a definition is named by a word, and this name reads as a value (null, yes, a number …): rename it: given_up(a
