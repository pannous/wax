# Cloud landing suite: land-cloud-map-as-generic

## Setup warnings
none

- Branch: land-cloud-map-as-generic, 2d7149a, "test: a map as a class with letters, whole suite"
- First parent: 2bb1900; main: 8e783c6
- Areas asked: (none, no cloud-areas line) — whole suite; Areas run: whole suite (504 test files, all with results)
- Baseline: e135642 (2 hours ago): 6709 ✓, 273 ✗ in 504 tests
- This run: 6679 ✓, 281 ✗, 23 skipped in 504 tests, 10443 s
- Native wax built: yes (hello green); compiler packed: yes (wax1-abbac64093c43026, /tmp/build.tar.xz)
- Setup 10749-10469 = ~280 s; run ~174 min
- Samples folder present.

## NEWLY FAILING (8)
✗ an item of a list of functions is a function: got [yes, yes], expected [yes, no]
✗ samples/web/component_binding.wax compiles: got /home/user/wax/data/wax-tests/wax1-abbac64093c43026/bin/wax-seed/lib/markup.wax line 164:80: this gives Signal<Signal<any>> or Signal<T>, the name holds Signal<text>: state(start: T, name: text = ""): Signal<T> := kept_state(name, signal(start)) a 
✗ samples/web/component_binding.wax prints its kept text: got <  --- status 1, said: /home/user/wax/samples/web/component_binding.wax line 8:1: this calls λ (line 8 of component_binding.wax), which wax refuses: html{ Greeter("Ann") Greeter("Bob") } /home/user/wax/samples/web/component_binding.wax
✗ samples/web/component_totals.wax compiles: got /home/user/wax/data/wax-tests/wax1-abbac64093c43026/bin/wax-seed/lib/markup.wax line 164:80: this gives Signal<Signal<any>> or Signal<T>, the name holds Signal<int>: state(start: T, name: text = ""): Signal<T> := kept_state(name, signal(start)) a �
✗ samples/web/component_totals.wax prints its kept text: got <  --- status 1, said: /home/user/wax/samples/web/component_totals.wax line 11:1: this calls λ (line 11 of component_totals.wax), which wax refuses: html{ /home/user/wax/samples/web/component_totals.wax line 11:1: this calls λ (line 11
✗ samples/web/keyed_counters.wax compiles: got /home/user/wax/data/wax-tests/wax1-abbac64093c43026/bin/wax-seed/lib/markup.wax line 164:80: this gives Signal<Signal<any>> or Signal<T>, the name holds Signal<int>: state(start: T, name: text = ""): Signal<T> := kept_state(name, signal(start)) a …,
✗ samples/web/keyed_counters.wax prints its kept text: got <  --- status 1, said: /home/user/wax/samples/web/keyed_counters.wax line 12:1: this calls λ (line 12 of keyed_counters.wax), which wax refuses: html{ /home/user/wax/samples/web/keyed_counters.wax line 12:1: this calls λ (line 12 of keye
✗ test_markup.wax compiled and ran
- Samples/markup group: lib/markup.wax line 164:80 "this gives Signal<Signal<any>> or Signal<T>, the name holds Signal<text>" (state(...) := kept_state(name, signal(start)))
- "an item of a list of functions is a function": got [yes, yes], expected [yes, no]

## NEWLY PASSING: 0
NEW (file not in baseline): 0
