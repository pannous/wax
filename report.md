# Cloud landing suite: land-cloud-event-names

## Setup warnings
none

- Branch: land-cloud-event-names, 6960c11 "chore: cloud run of event-named-like-library-word on main"; first parent a0d7992; main 67aa4c4
- Areas: cloud-areas line present (24 areas). Areas asked: 24 (see commit); Areas run: all 24 (28 test files incl. their wanted/sh variants). Nothing missing, nothing NOT RUN. Samples folder present and ran.
- Baseline: 505f0d9, 2 hours old: "wax full suite 6220 ✓, 320 ✗ in 497 tests"
- This run: wax tests: 234 ✓, 26 ✗, 0 ⊘ skipped in 28 tests, 392 s
- Native wax built: yes (hello green, 13 ✓). Compiler packed: yes (wax1-98c2692115fabb58, 5.7M). Setup 31 s; run ~6.8 min.

## NEWLY FAILING (by name, vs baseline; 13)
- ✗ test_frames.wax compiled and ran: got wax/prove/laws.wax line 418:126: no names_nothing takes (text, Scope) (calls λ at laws.wax 418/413, refused)
- ✗ test_frames_wanted.wax, test_modules.wax, test_modules_wanted.wax, test_reader.wax, test_tasks.wax, test_timers_wanted.wax, test_effects_refusals_wanted.wax, test_samples.sh (exited 1): same laws.wax line 418:126 names_nothing error (shared cause: prover laws.wax calls names_nothing(text, Scope) but scope.wax line 477 defines names_nothing(name, taking, scope))
- ✗ test_signals.wax compiled and ran: test/test_signals.wax line 90:1: no on takes (text, list<Player>, function); nearest on(event: ListEvent, watched: list<T>, act: ...) in signals.wax lines 79-80 (`on add reds.players { it.team = reds.name }`)
- ✗ interpret held_code (test_dsl_wanted): nothing defines interpret ... expected it compiles
- ✗ quoted = data(n + 1) / quoted == data(n + 1) / held_code = data 6*7: laws.wax 418:126 error resp. "nothing defines quoted" (these are lines of files red in baseline too; names differ)

NEW lines (file absent in baseline): none identified.
Newly passing: not meaningful for an areas run beyond files that ran; none identified among them.
