# Cloud landing run: land-cloud-dir-of-map

## Setup warnings
none

- Branch: land-cloud-dir-of-map @ ee95130 "chore: cloud run of dir-of-map on main"; first parent 8edeba7; main 9a183bf
- Areas: from the commit (cloud-areas line), not the whole suite.
  Areas asked: library map_helpers maps_page reflection_page reflection_wanted
  Areas run: same five (test_library_names_wanted, test_map_helpers, test_maps_page, test_reflection_page, test_reflection_wanted)
- Baseline: 9a34e26, 88 minutes old: 6057 ✓, 338 ✗, 20 ⊘ in 487 tests
- This run: 205 ✓, 3 ✗, 0 ⊘ in 6 tests, 752 s
- NEWLY FAILING: 0 by name against the baseline's lines.
- NEW (the baseline holds no test_reflection_page.wax at all), 1 line, in test_reflection_page.wax: "compiled and ran": line 73:38: no dir takes (map<text, int or text>); the nearest: dir(self: Spot)/Mixer/Place; a define of dir(a: map<text, int or text>) is needed (check "dir of a map lists its keys").
- Old reds, in the baseline: test_reflection_wanted.wax: dir({a: 1, b: 2}) (no dir takes map<text,int>), f.name (nothing defines name for a function).
- run.sh also lists the two reds above as "regressions, red and not in test/reds.txt".
- NEWLY PASSING: 0 in the files that ran.
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (/tmp/build.tar.xz, 5.1M).
- Setup: 32 s. Run: about 13 min (752 s).
