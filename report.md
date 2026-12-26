# Cloud landing suite: land-cloud-library-shaped-once

## Setup warnings
none

Branch: land-cloud-library-shaped-once e23b164 "feature(minor): a used module is shaped once, not in every compile"; first parent 67d946c; main 381efe3
Areas asked: (none) - whole suite. Areas run: whole suite (487 tests).
Baseline: 9a34e26, 10 minutes old (at 67d946c)
Run:   wax tests: 6057 ✓, 347 ✗, 20 ⊘ skipped in 487 tests, 7502 s
Base:  wax tests: 6057 ✓, 338 ✗, 20 ⊘ skipped in 487 tests, 7132 s

## NEWLY FAILING (9, all in test_samples.sh; samples folder present)
✗ samples/geometry/pga_point_line_distance.wax prints its kept text
✗ samples/geometry/pga_ray_plane.wax prints its kept text
✗ samples/geometry/pga_skew_lines.wax prints its kept text
✗ samples/geometry/pga_sphere_cut.wax prints its kept text
✗ samples/graphics/load_bmp.wax prints its kept text
✗ samples/graphics/load_jpeg.wax prints its kept text
✗ samples/math/common.wax prints its kept text
✗ samples/sound/harmony.wax prints its kept text
✗ samples/text/regexes.wax prints its kept text

Details (got text):
✗ samples/geometry/pga_ray_plane.wax prints its kept text: got <  --- status 1, said: /home/user/wax/samples/geometry/pga_ray_plane.wax line 15:14: nothing defines ⋎, neither the program nor the library: hit = (start ⋎ through) ⋏ ground , expected 
✗ samples/graphics/load_bmp.wax prints its kept text: got <  --- status 1, said: /home/user/wax/samples/graphics/load_bmp.wax line 7:11: nothing defines mirror, neither as a function nor as a field of Picture; did you mean error?: evening = mirror picture |> tint(rgb(255, 120, 60), 0.3) , expected 
✗ samples/text/regexes.wax prints its kept text: got <  --- status 1, said:   print(t: text), line 17 of types.wasm   print(x: T) as ø, line 23 of prelude.wax define print(a: text, b: function, c: text) to take them: print "abc" matches "a.c" , expected 

NEW lines: 0. NEWLY PASSING: 0. NOT RUN: none.
Native wax built: yes (hello green 13 ✓). Compiler packed: yes (5.0M). Setup 39 s; run 125 min (7502 s).
