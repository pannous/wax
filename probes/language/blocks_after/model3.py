#!/usr/bin/env python3
"""The model changes for counts and ints in the modules that type the forms, each replacement counted."""
import re
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
RECORD = '"Literals" [("number", a), ("text", b), ("truth", c), ("yes_case", d), ("no_case", e)]'
CHANGES = {
 "grounds": [
  ('["number", "text", "truth", "yes_case", "no_case"]', '["text", "truth", "yes_case", "no_case"]', 1),
  (RECORD, RECORD.replace('("number", a), ', ""), 2),
  ("{a b c d e : Value} : objects[address]? = some (.record \"Literals\"", "{b c d e : Value} : objects[address]? = some (.record \"Literals\"", 1),
  ("∀ value ∈ [a, b, c, d, e], ∃ term", "∀ value ∈ [b, c, d, e], ∃ term", 2),
  ('AtomOf s objects "Literals" value → ∃ address a b c d e,', 'AtomOf s objects "Literals" value → ∃ address b c d e,', 1)],
 "grounds_read": [
  ("obtain ⟨address, _, _, _, _, _, rfl, there, each⟩ := atom.literals_is", "obtain ⟨address, _, _, _, _, rfl, there, each⟩ := atom.literals_is", 1),
  ("rcases literal with rfl | ⟨address, number, text, truth, yes, no, a, b, y, n, t, rfl, there, ha, hb, hy, hn, -, -, -, ht⟩", "rcases literal with rfl | ⟨address, text, truth, yes, no, b, y, n, t, rfl, there, hb, hy, hn, -, -, ht⟩", 1),
  ("rintro value (rfl | rfl | rfl | rfl | rfl) <;> first | exact ⟨_, ha⟩ | exact", "rintro value (rfl | rfl | rfl | rfl) <;> first | exact", 1),
  ("⟨rfl, -⟩ | ⟨counting, -, -, says⟩", "⟨rfl, -⟩ | ⟨counting, -, says⟩", 1),
  ("rcases some_ with rfl | ⟨address, rfl⟩", "rcases some_ with ⟨rfl, -⟩ | ⟨address, rfl⟩", 1),
  ("obtain ⟨type, natural, negative, sum, minus, above, there, each, -⟩ := splits _ rfl", "obtain ⟨type, natural, negative, sum, minus, above, _, _, there, each, -⟩ := splits _ rfl", 1)],
 "infer": [('("Literals", "number", term), ', "", 1)],
 "derived": [('(← among field ["number", "text", "truth", "yes_case", "no_case"])', '(← among field ["text", "truth", "yes_case", "no_case"])', 1)],
}
for name, changes in CHANGES.items():
    path = KNOT / f"{name}.lean"; text = path.read_text()
    for old, new, count in changes:
        assert text.count(old) == count, (name, old[:80], text.count(old), count)
        text = text.replace(old, new)
    path.write_text(text)
