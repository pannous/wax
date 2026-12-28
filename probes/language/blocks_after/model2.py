#!/usr/bin/env python3
"""The proofs that read what is said of literals and counts, brought to the changed model."""
import pathlib
KNOT = pathlib.Path(__file__).parent / "knot"
CHANGES = {
 "concluding": [("⟨record, number, text, truth, yes, no, a, b, y, n, _, rfl, there, -, held, -, -, -, known, -⟩", "⟨record, text, truth, yes, no, b, y, n, _, rfl, there, held, -, -, known, -⟩", 1), ("(whole.literals _ (.inr known))", "(whole.literals _ known)", 1)],
 "texting": [("⟨record, number, text, truth, yes, no, a, b, y, n, _, rfl, there, -, -, hy, hn, -, -, known, -⟩", "⟨record, text, truth, yes, no, b, y, n, _, rfl, there, -, hy, hn, -, known, -⟩", 1)],
 "firing": [("⟨counting, known, -, says⟩", "⟨counting, known, says⟩", 1)],
 "opening": [("⟨counting, known, -, says⟩", "⟨counting, known, says⟩", 1)],
 "spelling": [
  ("have concludes {type : Term} {y : Value} (known : world.number = some type) (hy : Held (s.seen objects4) type y)", "have concludes {counting : Counting} {y : Value} (known : world.counting = some counting) (hy : Held (s.seen objects4) counting.number y)", 1),
  ("((whole.literals _ (.inl known)).anywhere types4)", "((whole.counting _ known _ (by simp)).anywhere types4)", 1),
  ("  rcases speaks' with ⟨rfl, -⟩ | ⟨counting, -, known, record,", "  rcases speaks' with ⟨rfl, -⟩ | ⟨counting, known, record,", 1),
  ("⟨literals, numbers, quotients, literals_is, numbers_is, -, speaks, speaks', -⟩", "⟨literals, numbers, quotients, -, numbers_is, -, -, speaks', -⟩", 1)]}
for name, changes in CHANGES.items():
    path = KNOT / f"{name}.lean"; text = path.read_text()
    for old, new, count in changes:
        assert text.count(old) == count, (name, old[:80], text.count(old), count)
        text = text.replace(old, new)
    if name == "spelling":
        a = text.index("  · rcases speaks with rfl | ⟨record, number, _"); b = text.index("  · straight [↓(inverted _).calls, fields, Site.fields, List.lookup, environment_is, part, literals_is, numbers_is, ↓(counts_missing (.inr")
        text = text[:a] + "  · straight [↓(inverted _).calls, fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓numbers_absent.calls]\n    exact ⟨refused_never (by rfl), by easily⟩\n" + text[b:].replace("part, literals_is, numbers_is, ↓(counts_missing (.inr ⟨⟨record, rfl⟩, rfl⟩)).calls, ↓(placed _).calls, ↓(kept_ _).calls,", "part, numbers_is, ↓(numbers_there _).calls,", 1)
    path.write_text(text)
