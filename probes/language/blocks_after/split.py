#!/usr/bin/env python3
"""The literals keep the truths' recursor: the model's changes, each replacement counted."""
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
CHOOSES = '''/-- The constant is the recursor of a type of two cases without fields, the first `no`, the second `yes`: after the motive come what it gives at each. -/
def World.Chooses (world : World) (no yes : Term) (split : Int) : Prop := ∃ at_no at_yes names type facts, no = .constant at_no [] ∧ yes = .constant at_yes [] ∧ world.declared split = some ⟨names, type, .recursor facts⟩ ∧
  facts.cases = [at_no, at_yes] ∧ facts.fields = [0, 0] ∧ facts.shared = 3 ∧ facts.indices = 0
/-- The term is that recursor, at some levels. -/
def Choosing (world : World) (objects : List Object) (no yes : Term) (value : Value) : Prop := ∃ id levels, Held objects (.constant id levels) value ∧ world.Chooses no yes id
'''
FIELDS = '["text", "truth", "yes_case", "no_case"]'
SPLIT = '["text", "truth", "split", "yes_case", "no_case"]'
CHANGES = {
 "tells": [
  ("/-- What each constant the checker keeps once is; a check begins when all of them are kept. -/\n/-- A count an", "/-- A count an", 1),
  ("structure Constants (objects", "/-- What each constant the checker keeps once is; a check begins when all of them are kept. -/\nstructure Constants (objects", 1),
  ("/-- What the environment says of literals, of counts,", CHOOSES + "/-- What the environment says of literals, of counts,", 1),
  ("∃ address text truth yes no b y n t, literals", "∃ address text truth split yes no b y n t, literals", 1),
  ('("truth", truth), ("yes_case"', '("truth", truth), ("split", split), ("yes_case"', 1),
  ("∧ Held objects t truth) ∧", "∧ Held objects t truth ∧ Choosing world objects n y split) ∧", 1),
  ("rintro ⟨address, text, truth, yes, no, b, y, n, t, is, there, hb, hy, hn, z, w, ht⟩", "rintro ⟨address, text, truth, split, yes, no, b, y, n, t, is, there, hb, hy, hn, z, w, ht, id, levels, hs, chooses⟩", 1),
  ("exact ⟨address, text, truth, yes, no, b, y, n, t, is, sees there (by nofun), hb.seen sees, hy.seen sees, hn.seen sees, z, w, ht.seen sees⟩", "exact ⟨address, text, truth, split, yes, no, b, y, n, t, is, sees there (by nofun), hb.seen sees, hy.seen sees, hn.seen sees, z, w, ht.seen sees, id, levels, hs.seen sees, chooses⟩", 1)],
 "texting": [("⟨record, text, truth, yes, no, b, y, n, _, rfl, there, -, hy, hn, -, known, -⟩", "⟨record, text, truth, _, yes, no, b, y, n, _, rfl, there, -, hy, hn, -, known, -⟩", 1)],
 "concluding": [("⟨record, text, truth, yes, no, b, y, n, _, rfl, there,", "⟨record, text, truth, _, yes, no, b, y, n, _, rfl, there,", 1)],
 "grounds": [(FIELDS, SPLIT, 1),
  ('("truth", c), ("yes_case", d)', '("truth", c), ("split", f), ("yes_case", d)', 2),
  ("{b c d e : Value} : objects[address]? = some (.record \"Literals\"", "{b c d e f : Value} : objects[address]? = some (.record \"Literals\"", 1),
  ("∀ value ∈ [b, c, d, e], ∃ term", "∀ value ∈ [b, c, f, d, e], ∃ term", 2),
  ("→ ∃ address b c d e,", "→ ∃ address b c d e f,", 1),
  ('atom_is "Literals"; rename_i there each _; exact ⟨_, _, _, _, _, _, rfl, there, each⟩', 'atom_is "Literals"; rename_i there each _; exact ⟨_, _, _, _, _, _, _, rfl, there, each⟩'.replace("_, _, _, _, _, _, _,", "_, _, _, _, _, _,"), 1)],
 "derived": [(FIELDS, SPLIT, 1)],
 "infer": [('("Literals", "truth", term), ', '("Literals", "truth", term), ("Literals", "split", term), ', 1)],
 "grounds_read": [
  ("obtain ⟨address, _, _, _, _, rfl, there, each⟩ := atom.literals_is", "obtain ⟨address, _, _, _, _, _, rfl, there, each⟩ := atom.literals_is", 1),
  ("⟨address, text, truth, yes, no, b, y, n, t, rfl, there, hb, hy, hn, -, -, ht⟩", "⟨address, text, truth, _, yes, no, b, y, n, t, rfl, there, hb, hy, hn, -, -, ht, _, _, hs, -⟩", 1),
  ("rintro value (rfl | rfl | rfl | rfl) <;> first | exact", "rintro value (rfl | rfl | rfl | rfl | rfl) <;> first | exact ⟨_, hs⟩ | exact", 1)],
}
for name, changes in CHANGES.items():
    path = KNOT / f"{name}.lean"; text = path.read_text()
    for old, new, count in changes:
        assert text.count(old) == count, (name, old[:80], text.count(old), count)
        text = text.replace(old, new)
    path.write_text(text)
