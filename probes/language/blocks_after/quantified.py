#!/usr/bin/env python3
"""The two counts the shortcuts' equations speak of, among the constants the checker keeps."""
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
M, N = 'FOR_M () -> Quantified', 'FOR_N () -> Quantified'
def kept(k): return f'shared% "{k}" ∈ "{k}"'
CHANGES = {
 "tells": [
  ("structure Constants (objects", '/-- A count an equation speaks of: which variable, and its name where it is bound. -/\ndef Quantifies (objects : List Object) (id : Int) (binder : String) (value : Value) : Prop := ∃ address, value = .object address ∧ objects[address]? = some (.record "Quantified" [("id", .int id), ("binder", .text binder)])\ntheorem Quantifies.seen {objects others : List Object} {id : Int} {binder : String} {value : Value} (h : Quantifies objects id binder value) (sees : Sees objects others) : Quantifies others id binder value :=\n  let ⟨address, is, there⟩ := h; ⟨address, is, sees there (by nofun)⟩\nstructure Constants (objects', 1),
  ('= some (Level.held (.successor .zero))\ntheorem Constants.seen', f'= some (Level.held (.successor .zero))\n  first : ∃ value, shared.lookup ({kept(M)}) = some value ∧ Quantifies objects 1 "m" value\n  second : ∃ value, shared.lookup ({kept(N)}) = some value ∧ Quantifies objects 2 "n" value\ntheorem Constants.seen', 1),
  ("h.prop.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.level⟩", "h.prop.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.level, h.first.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.second.imp fun _ is => ⟨is.1, is.2.seen sees⟩⟩", 1)],
 "checker_constants": [
  ("fun _ => [.list [.text \"u\", .text \"v\"]], .object⟩]", "fun _ => [.list [.text \"u\", .text \"v\"]], .object⟩" + "".join(f',\n  ⟨key% "{k}", kept% "{k}", fun _ => [.record "Quantified" [("id", .int {i}), ("binder", .text "{b}")]], .object⟩' for k, i, b in [(M, 1, "m"), (N, 2, "n")]) + "]", 1),
  ("fun state => ?_, fun state => ?_, by simp⟩ <;> refine ends_as", "fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, by simp⟩ <;> refine ends_as", 1),
  ("    simp [Level.held]\n  · straight []\n", "    simp [Level.held]\n  · straight []\n  · straight []\n    refine Calls.of_does (function := _) (by known) (by rfl) ?_\n    straight []\n  · straight []\n    refine Calls.of_does (function := _) (by known) (by rfl) ?_\n    straight []\n", 1),
  ("rintro (rfl | rfl | rfl | rfl | rfl | rfl)", "rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)", 1),
  ('    · one_constant "QUOTIENT_LEVELS () -> list<text>"\n', f'    · one_constant "QUOTIENT_LEVELS () -> list<text>"\n    · one_constant "{M}"\n    · one_constant "{N}"\n', 1)],
 "program_start": [
  ("⟨f, f_is, f_⟩, -⟩ := each", "⟨f, f_is, f_⟩, ⟨g, g_is, g_⟩, ⟨i, i_is, i_⟩, -⟩ := each", 1),
  ("rfl, rfl⟩⟩, e_is⟩, ⟨_, f_is", "rfl, rfl⟩⟩, e_is, ⟨_, g_is, ⟨_, rfl, g_ 0 _ rfl⟩⟩, ⟨_, i_is, ⟨_, rfl, i_ 0 _ rfl⟩⟩⟩, ⟨_, f_is", 1)],
 "grounds": [
  ('∈ "QUOTIENT_LEVELS () -> list<text>"]', f'∈ "QUOTIENT_LEVELS () -> list<text>", {kept(M)}, {kept(N)}]', 1),
  ("⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩", "⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩", 1),
  ("exact constants.level\n", "exact constants.level\n  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.first\n  · dsimp only; rw [same _ (by simp [ground_keys])]; exact constants.second\n", 1)],
 "doors": [
  ("theorem refused_door :", '''theorem quantified_kept {state : State} {value : Value} {key : String} (known_ : exported.function key = some ⟨key, [], .kept key form⟩) (is : state.globals.lookup key = some value) : Calls exported key [] state (fun outcome after => outcome = .value value ∧ after = state) := by
  refine Calls.of_does (function := _) known_ (by rfl) ?_
  straight [is]
theorem quantified_left {s : Setting} {beside : List (Nat × Object)} {value : Value} {id : Int} {binder : String} (h : Quantifies (s.seen objects) id binder value) (fine : Fine G s beside globals objects) (after : State) (g : after.globals = globals) (o : after.objects = objects) : Left G s beside objects after (.plain (.record "Quantified" [("id", .int), ("binder", .text)])) value := by
  sorry
theorem refused_door :''', 1)],
}
for name, changes in CHANGES.items():
    path = KNOT / f"{name}.lean"; text = path.read_text()
    for old, new, count in changes:
        assert text.count(old) == count, (name, old[:80], text.count(old), count)
        text = text.replace(old, new)
    path.write_text(text)
