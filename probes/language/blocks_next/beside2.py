#!/usr/bin/env python3
"""The roll has places beside its parts, each with what is there."""
import runpy, pathlib
def edit(name, pairs):
    path = pathlib.Path(name); text = path.read_text()
    for old, new in pairs:
        assert text.count(old) == 1, (name, text.count(old), old[:90])
        text = text.replace(old, new)
    path.write_text(text)
edit("enrolled.lean", [
 ("| taken | called | heldAs\nderiving", "| taken | called | heldAs | beside\nderiving"),
 (".called, .heldAs]\n", ".called, .heldAs, .beside]\n"),
 ("  waits : Bool\ndef spread", "  waits : Bool\n  /-- what else changes: places of the environment's records and of lists being filled, each with what is there -/\n  beside : List (Nat × Object) := []\ndef spread"),
 ("  | .heldAs => spread r.heldAs\n", "  | .heldAs => spread r.heldAs\n  | .beside => r.beside.map (·.1)\n"),
 ("  speaks : Speaks world seen fields\n", "  speaks : Speaks world r.beside seen fields\n  /-- what is assumed is asked of no one -/\n  given : fields.lookup \"given\" = some (.function (key% \"λ (fn λ, text, Term) -> bool\") [])\n"),
 ("objects keys values r.heldAs.1 r.heldAs.2\n/-- An env", "objects keys values r.heldAs.1 r.heldAs.2\n  | .beside => ∀ one ∈ r.beside, objects[one.1]? = some one.2 ∧ one.2 ≠ .hidden\n/-- An env"),
 ("{ h with speaks := h.speaks.seen sees }", "{ h with speaks := h.speaks.seen sees fun _ among => among }"),
 ("  | called | heldAs => obtain ⟨keys, values, is⟩ := h; exact ⟨keys, values, MapHeld.still is same⟩\n", "  | called | heldAs => obtain ⟨keys, values, is⟩ := h; exact ⟨keys, values, MapHeld.still is same⟩\n  | beside => exact fun one among => ⟨(same _ (List.mem_map_of_mem among)).trans (h one among).1, (h one among).2⟩\n"),
 (" listed, each, is.speaks,\n", " listed, each,\n    is.speaks.seen (fun there _ => there) fun one among => rolled_has (Roll.own_is.mpr ⟨.beside, List.mem_map_of_mem among⟩) (h.facts .beside one among).1,\n"),
 ("(h : Speaks world seen fields) (field", "{roll : List (Nat × Object)} (h : Speaks world roll seen fields) (field"),
 ("\"integers\"]) : Speaks world seen (", "\"integers\"]) : Speaks world roll seen ("),
 ("h.courses, h.promised, h.ids, h.outer, h.core, h.axioms, h.taken, h.called, h.heldAs]\ntheorem", "h.courses, h.promised, h.ids, h.outer, h.core, h.axioms, h.taken, h.called, h.heldAs, h.given]\ntheorem"),
 ("h.courses, h.promised, h.ids, h.outer, h.core, h.axioms, h.taken, h.called, h.heldAs]\n/-- In", "h.courses, h.promised, h.ids, h.outer, h.core, h.axioms, h.taken, h.called, h.heldAs, h.given]\n/-- In"),
 ("is.speaks, is.strict⟩⟩", "is.speaks, is.given, is.strict⟩⟩"),
 ("| taken | called | heldAs => exact h\n", "| taken | called | heldAs | beside => exact h\n"),
])
edit("admitting.lean", [("is.speaks, is.strict⟩", "is.speaks, is.given, is.strict⟩")])
edit("licensing.lean", [("  case taken => obtain ⟨_, _, mapped⟩ := h; exact spreads (m := r.taken)", "  case beside =>\n    obtain ⟨one, member, rfl⟩ := List.mem_map.mp among\n    exact ⟨_, h one member⟩\n  case taken => obtain ⟨_, _, mapped⟩ := h; exact spreads (m := r.taken)")])
edit("quotients_noted.lean", [("have speaks : Speaks (world.making maker) (r.seen", "have speaks : Speaks (world.making maker) r.beside (r.seen"),
 ("is.called, is.heldAs]\n", "is.called, is.heldAs, is.given]\n")])
edit("fresh_environment.lean", [("rfl, rfl, ?_, ?_⟩⟩\n", "rfl, rfl, ?_, rfl, ?_⟩⟩\n"), ("  | log => exact ⟨[], (fresh 0)", "  | beside => exact fun _ none_ => absurd none_ (by simp [Roll.new])\n  | log => exact ⟨[], (fresh 0)")])
edit("opening.lean", [
 ("says : Numbers world counting (s.seen state.objects) numbers)\n    (is :", "says : Numbers world counting s.outside (s.seen state.objects) numbers)\n    (is :"),
 ("  obtain ⟨address, _, _, successor, _, _, _, _, _, rfl, record, -, -, held, -⟩ := says\n", "  obtain ⟨address, fields, _, _, _, rfl, record, -, -, ⟨successor, reads, held⟩, -⟩ := says\n"),
 ("  straight [part_is (hide_sees record (by nofun)), List.lookup]\n  ending", "  straight [part_is (record _ h.shows), reads]\n  ending"),
 ("(says : Numbers world counting (s.seen state.objects) numbers) (hx", "(says : Numbers world counting s.outside (s.seen state.objects) numbers) (hx"),
 ("    · obtain ⟨address, _, zero_, _, _, _, _, _, _, rfl, record, -, held, -⟩ := says\n      straight [part_is (hide_sees record (by nofun)), List.lookup]\n", "    · obtain ⟨address, fields, _, _, _, rfl, record, -, ⟨zero_, zero_reads, held⟩, -⟩ := says\n      straight [part_is (record _ h.shows), zero_reads]\n"),
 ("(says.seen since1.sees)", "(says.outside since1)"),
 ("(says.seen (since.then since1).sees)", "(says.outside (since.then since1))"),
 ("  rcases speaks with ⟨rfl, -⟩ | ⟨record, number, zero, successor, truth, yes, no, equality, shortcuts, counting, rfl, there, known, -, says⟩\n", "  rcases speaks with ⟨rfl, -⟩ | ⟨counting, known, -, says⟩\n"),
 ("  straight [fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓(numbers_there _).calls]\n", "  obtain ⟨record, rfl⟩ : ∃ record, numbers = .object record := let ⟨record, _, _, _, _, is, _⟩ := says; ⟨record, is⟩\n  straight [fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓(numbers_there _).calls]\n"),
 ("⟨record, number, zero, successor, truth, yes, no, equality, shortcuts, rfl, by exact there, says⟩", "(by exact says)"),
])
p = pathlib.Path("opening.lean"); t = p.read_text()
a = t.index("/-- What is said of counts in the environment. -/"); b = t.index("theorem successor_bare", a)
t = t[:a] + '''/-- What stands outside a check stays outside. -/
theorem Numbers.outside {counting : Counting} {types types' : List Term} {s : Site} {before after : List Object} {value : Value} (h : Numbers world counting s.outside (s.seen before) value) (since : Since world types s before types' after) : Numbers world counting s.outside (s.seen after) value :=
  h.seen since.sees fun _ among => among
''' + t[b:]
p.write_text(t)
