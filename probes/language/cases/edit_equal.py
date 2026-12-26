#!/usr/bin/env python3
from pathlib import Path
def change(name, pairs):
    path = Path(name); text = path.read_text()
    for old, new in pairs:
        assert text.count(old) == 1, (name, text.count(old), old[:80])
        text = text.replace(old, new)
    path.write_text(text)
change("instructions.lean", [
 ("  | .REF_AS_NON_NULL => fun z held", """  | .REF_EQ => fun z held after given => ∃ one two r r', held = [one, two] ∧ instr_is_ref one = some r ∧ instr_is_ref two = some r' ∧ after = z ∧
      ((r = r' ∧ given = [.CONST (.I32 1)]) ∨ (r ≠ r' ∧ given = [.CONST (.I32 0)]))
  | .REF_AS_NON_NULL => fun z held"""),
 ("    case ref_as_non_null_null =>", """    case ref_eq_null both => exact ⟨_, _, _, _, rfl, by assumption, by assumption, rfl, .inl ⟨both.1.trans both.2.symm, rfl⟩⟩
    case ref_eq_true => exact ⟨_, _, _, _, rfl, by assumption, by assumption, rfl, .inl ⟨rfl, rfl⟩⟩
    case ref_eq_false => exact ⟨_, _, _, _, rfl, by assumption, by assumption, rfl, .inr ⟨by assumption, rfl⟩⟩
    case ref_as_non_null_null =>"""),
])
sound = Path("sound.lean").read_text()
start = sound.index("    have start : Good heap (fun _ => none) (takes.length + declared.length) (entered 0 body.parameters signature.takes)")
end = sound.index("    exact ⟨body, defined, by omega, body_meets carries", start)
change("sound.lean", [
 (sound[start:end], ""),
 ("exact ⟨body, defined, by omega, body_meets carries (by omega) (calls less) (applies less) gives_size fits_type compiled ready start ends",
  "exact ⟨body, defined, by omega, body_meets carries (by omega) (calls less) (applies less) gives_size fits_type compiled ready (stand.entered some_values (by omega) parameters (by omega) objects) ends"),
 ("/-- A function's body, run in the function's own frame:", """/-- A function starts with its arguments in its parameters' places. -/
theorem StandAll.entered {state : State} {names : List String} {types : List Ty} {declared : List local_} (stand : StandAll heap s types values vs) (some_values : ∀ type ∈ types, type ≠ .nothing) (count : size = types.length) (parameters : names.length = types.length) (few : types.length < 2 ^ 32)
    (objects : Held heap state.objects state.globals s) :
    Good heap (fun _ => none) (size + declared.length) (entered 0 names types) { state with locals := names.zip values } s ((vs.reverse.map some ++ declared.map fun l => default_val l.t).toArray) := by
  refine ⟨by simp [(stand.length some_values).1, count], objects, fun name place type there => ?_⟩
  obtain ⟨name, value, v, rfl, is, more⟩ := entered_holds (from_place := 0) (locals := (vs.reverse.map some ++ declared.map fun l => default_val l.t).toArray) stand some_values parameters (by omega) (fun i v h => by
    have inside := (List.getElem?_eq_some_iff.mp h).1
    simp only [Nat.zero_add, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, h]; rfl) name place type there
  exact ⟨value, v, is, more⟩

/-- A function's body, run in the function's own frame:"""),
])
