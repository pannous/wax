s=open('runs.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,(a,s.count(a)); s=s.replace(a,b)
r("  have whole : Step (z, instructions) (z, given) := .pure step\n","  have whole : Step (z, instructions) (z, given) := .pure step\n  obtain ⟨d, rfl⟩ := h.some\n")
r("  have whole : Step (z, instructions) (z, given) := .read step\n","  have whole : Step (z, instructions) (z, given) := .read step\n  obtain ⟨d, rfl⟩ := h.some\n")
r("∀ {stack rest after outcome},\n    Within d next","∀ {d stack rest after outcome},\n    Within d next")
r("intro stack rest after outcome h\n","intro d stack rest after outcome h\n")
r("leaves h => exact .label (by simpa using ih","leaves h => exact .label (by simpa using ih")
import re
s=re.sub(r"(inside leaves h => exact \.\w+ \(.*\)) leaves h\n", r"\1 leaves (h.higher (Nat.le_succ _))\n", s)
i=s.index("/-- Every run of the specification that finishes")
s=s[:i]+'''/-- A run of this many of the specification's steps. -/
inductive Takes : Nat → config → config → Prop where
  | none : Takes 0 start start
  | step : Step start next → Takes n next stop → Takes (n + 1) start stop
theorem takes_of_steps (run : Steps start stop) : ∃ n, Takes n start stop := by
  induction run with
  | refl => exact ⟨0, .none⟩
  | trans step _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n + 1, .step step ih⟩

/-- Every run of the specification that finishes, whatever the order of its steps, has the outcome `Within` gives, no higher
    than its steps are many. -/
theorem ends_of_steps (run : Takes n start stop) : ∀ {result}, stop.2 = result_to_instrs result → Within (n + 1) start.1 [] start.2 stop.1 (finished result) := by
  induction run with
  | none =>
    intro result final
    rw [final]
    cases result with
    | VALS stack => exact ends_stack (values_of _)
    | THROW_REF exception => exact .value (by simp [instr_is_val]) .thrown
    | TRAP => exact .trap
  | step step _ ih =>
    intro result final
    simpa using ends_before (rest := []) step (by simpa using ih final)

end Language.Wasm
'''
r("specification's relation of single steps, `Ends` gives","specification's relation of single steps, `Within` gives")
r("with a rule of their own in `Ends`","with a rule of their own in `Within`")
open('runs.lean','w').write(s)
