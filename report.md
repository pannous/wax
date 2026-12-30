INCOMPLETE: laws_proof (no such area: no test/test_laws_proof.wax or test/wax/test_laws_proof.sh exists; the runner refused the full call "no test of laws_proof", so the other 11 areas were run in a second call)

# Cloud landing suite: land-cloud-unsigned-shift

## Setup warnings
none

- Branch: land-cloud-unsigned-shift, f7580164, "test: the cloud's run of unsigned-shift"; first parent f03937c7; main 3cdef11d
- Areas: from the commit's `cloud-areas:` line (not the whole suite).
  Areas asked: numbers numbers_written bits hash random sound color fractions theory_verify language_proof checker_proof laws_proof
  Areas run: numbers numbers_written bits hash random sound color fractions theory_verify language_proof checker_proof (16 test files)
- NOT RUN: laws_proof (does not exist)
- Baseline: 3813c600, 2 hours old (full suite): 6663 ✓, 275 ✗, 23 ⊘ in 503 tests
- This run: wax tests: 499 ✓, 23 ✗, 0 ⊘ skipped in 16 tests, 5241 s (the runner's clock; failed: test_language_proof.sh, test_sound.sh, test_theory_verify.wax, test_theory_verify_wanted.wax). Hello green (13 ✓).
- Native wax built: yes (hello green); compiler packed: yes (wax1-d37b58a695a79549, 7.9M)

## Newly failing (by name, vs baseline; 9)
- ✗ a name promised twice is one promise: a declaration made between the two is not declared again with another value: got divide by zero, expected declared once  (test_language_proof.sh)
- ✗ the kernel takes a count only as its one literal: none below zero, none with a limb out of range, no Large for a small one: got divide by zero, expected a count  (test_language_proof.sh)
- ✗ a file played gives a sound of the file's length: got divide by zero, expected sound file: tone.wav
- ✗ the MIDI outputs are listed, none sounding: got divide by zero, expected yes
- ✗ a tone played muted is saved: half a second at 22050 Hz, mono, 16-bit: got , expected 22094
- ✗ --muted is --mute, said: got got it: --muted is --mute
- ✗ a list of notes held as an any sounds all their pitches
- ✗ a list of notes plays one after the other, a chord at once
- ✗ a saved sound reads back as a sample of its rate, channels and frames
(the sound ones may be the sandbox having no audio/MIDI; the "divide by zero" ones in language_proof are suspect for this branch)
- NEW lines (test file absent from baseline): none identified
- Newly passing: not reliably computed (baseline holds the whole suite; areas-only comparison by name gave 259, mostly files not run)
