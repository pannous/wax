#!/usr/bin/env python3
from pathlib import Path
path = Path("runtime.lean"); text = path.read_text()
def r(old, new):
    global text
    assert text.count(old) == 1, (text.count(old), old[:90]); text = text.replace(old, new)
start = text.index("/-- A call of one of the runtime's words with two of the program's ints")
end = text.index("/-- An int the machine is said to have leaves the runtime room")
old = text[start:end]
tail = old[old.index("    obtain ⟨torder, tkept, spares⟩ := later.1\n"):old.index("  · exact absurd same_out.symm (fell.no_value _)")]
tail = "\n".join(line[2:] if line.startswith("    ") else line for line in tail.split("\n"))
H = "(layout.heap (machine (functions := functions) (first := first) kept apart))"
new = """/-- Where a body of the runtime's, run on the program's store, comes to what its forms do: the program's own things stay as they are, and of the big
    ints it keeps there are at most those the forms made more. -/
theorem runtime_returned {gives : Ty} {inner : State} {body : Form} {good : List Int → Value → Prop} (ready : """ + H + """.ready s)
    (does : ∃ last out value more, Ends Kernel.inWords inner body last out ∧ called out = .value value ∧ Kernel.Numbering last (s.ints ++ more) ∧ (∀ n ∈ more, inWord n = true ∨ n ∈ kept) ∧ good (s.ints ++ more) value)
    (returned : Returned Kernel.inWords (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) s.turned)) gives inner body s.turned own under rest d after outcome) :
    ∃ (s' : Memory) (vs : List val) (value : Value), """ + H + """.Quiet s s' ∧ good s'.ints value ∧
      Stands (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))) s'.turned gives value vs ∧ Within d (s', own) (under ++ pushed vs) rest after outcome := by
  obtain ⟨order, keeps, _, _, _, _, inside⟩ := ready
  obtain ⟨last, out, value, more, ends, is_value, numbering', new, right⟩ := does
  obtain ⟨state', t, ending, ends', said⟩ := returned
  obtain ⟨same, same_out⟩ := ends_once ends ends'
  subst same; subst same_out
  rcases said with said | ⟨later, held', ⟨value', vs, is, stands, h⟩ | ⟨_, fell⟩⟩
  · rw [is_value] at said; cases said
  · cases is_value.symm.trans is
""" + "\n".join(("  " + l if l.strip() else l) for l in tail.split("\n")) + """  · exact absurd (is_value) (fell.no_value _)
"""
new += old[:old.index("  have few := Counts.few")]
new += """  have few := Counts.few allowed ready.2.2
  obtain ⟨_, _, state, ready', held, numbering, _⟩ := id ready
  obtain ⟨va, is_a, stands_a⟩ := word_read (numbers := runtime_from s.turned) (fun _ _ h => h) one
  obtain ⟨vb, is_b, stands_b⟩ := word_read (numbers := runtime_from s.turned) (fun _ _ h => h) two
  obtain ⟨function, last, out, defined, fits, ends, _, value, more, is_value, numbering', new, right⟩ := does numbering few is_a is_b
  obtain ⟨body, defined', _, returned⟩ := (calls_meet (carries s.turned) d short).1 (state := state) (s := s.turned) (values := [va, vb]) (vs := [int64 v, int64 u]) known at_address
    ⟨ready'.1, ready'.2.1, Spares.same⟩ (held_alike (one := runtime) (two := runtime_from s.turned) rfl held) (takes ▸ .cons (one := [int64 u]) (more := [int64 v]) stands_a (.cons (more := []) stands_b .nil)) h
  cases defined.symm.trans defined'
  exact runtime_returned ready ⟨last, out, value, more, ends, is_value, numbering'.grown ⟨[], by simp⟩ rfl, new, right⟩ returned
"""
path.write_text(text[:start] + new + text[end:])
path = Path("forms.lean"); text = path.read_text()
r("/-- The forms run in turn give these values. -/", """/-- A form ends in one way only. -/
theorem ends_once {program : Program} {state after after' : State} {form : Form} {one other : Outcome} (h : Ends program state form after one) (g : Ends program state form after' other) : after = after' ∧ one = other := by
  obtain ⟨ended, depth, gives⟩ := h
  obtain ⟨ended', depth', gives'⟩ := g
  have d := run_from program depth depth' _ _ (by rw [gives]; exact ended)
  have d' := run_from program depth' depth _ _ (by rw [gives']; exact ended')
  rw [Nat.add_comm, d', gives, gives'] at d
  cases d; exact ⟨rfl, rfl⟩

/-- The forms run in turn give these values. -/""")
path.write_text(text)
