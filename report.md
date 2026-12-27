# Cloud landing suite: land-cloud-joined-twentysix

## Setup warnings
none

- Branch: land-cloud-joined-twentysix, b3d1b2b, "test: the following batch with a task as its value"; first parent 5ae186c; main 696ca70
- Areas: from the commit's cloud-areas line (not the whole suite)
- Areas asked: async_wanted channels channels_wanted dynamic effects_refusals_wanted keyword_wanted loops mutability samples sound tasks tasks_wanted thread_wanted version words_without_use 
- Areas run: all asked (20 test files, incl. samples; sound.sh, tasks.wax, effects_refusals_wanted); NOT RUN: none
- Run: wax tests: 236 ✓, 20 ✗, 7 ⊘ skipped in 20 tests, 3228 s (~54 min; samples took ~50 min)
- Baseline (28cd9d7, 26 min old, full suite): 6249 ✓, 311 ✗ in 497 tests
- NEWLY FAILING: none (all 20 red lines are also red in the baseline)
- NEW lines (test file absent in baseline): none
- NEWLY PASSING: none identifiable (result lines carry no file name, compared by test name across the whole baseline)
- Native wax built: yes (hello green, 13 ✓ in 9 s)
- Compiler packed: yes (build.tar.xz, 5.7M)
- Setup: 40 s

Red lines (old reds):
✗ result: got line 51:17: nothing defines result, neither the program nor the library; did you mean rest?: check("result", result, 9), expected it compiles
✗ on ring {1}: got line 19:1: no on takes (function, function); the nearest:, expected it compiles
✗ on ring {2}: got line 20:1: no on takes (function, function); the nearest:, expected it compiles
✗ count ring.listeners: got line 21:41: nothing defines listeners, neither as a function nor as a field of function; did you mean Listener?: check("count ring
✗ interpret held_code: got line 60:30: nothing defines interpret, neither as a function nor as a field of Node: check("interpret held_code", interpret held_co
✗ added(all [1, 2], 10): got line 66:38: no all takes (int, int); the nearest:, expected it compiles
✗ a recursion on a number divided by 2 under a guard ends: got "Div", expected "Pure"
✗ a list written in a function is Allocation: got "Pure", expected "Allocation"
✗ a block parameter's condition reads the list before it: got "/home/user/wax/data/wax-tests/23190/each_in_xs.wax line 1:1: each is a function every program h
✗ gcd falls in the measure @decreasing names, so it ends: got "4\n(Div Fail)", expected "4\nPure"
✗ exec runs a process: IO: got "(State IO FFI Div Fail)", expected "IO"
✗ a function of a C library brought in with use is FFI: got "(State FFI Fail)", expected "FFI"
✗ the math library is Pure: got "Fail", expected "Pure"
✗ running code given at run time is Eval: got "/home/user/wax/data/wax-tests/23190/evaluating.wax line 1:26: nothing defines interpret, neither as a function 
✗ starting and awaiting a task is Async: got "(State IO Div Fail)", expected "Async"
✗ a function names the events it emits: got "/home/user/wax/data/wax-tests/23190/asking.wax line 3:18: effects of price: nothing calls it and net may be int o
✗ an emit used as a value without a handler is refused: got [], expected ["no handler for event tax_rate"]
✗ an emit nobody handles does nothing and warns: got 0, expected 1
✗ a limit that names the event allows its emit: got "/home/user/wax/data/wax-tests/23190/emit_allowed.wax line 1:14: ! tax_rate names no effect: a claim names
✗ a while stepping a machine word may wrap and run on: Div: got "(Div Fail)", expected "Div"
