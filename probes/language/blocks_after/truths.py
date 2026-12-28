#!/usr/bin/env python3
"""The counts' truths are the world's, and the equations' words are at any levels: each replacement counted."""
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
CHANGES = {
 "tells": [('Reads objects fields "equality" equality ∧ world.Equality equality\n', 'Reads objects fields "equality" equality ∧ world.Equality equality ∧ world.truths = some (counting.yes, counting.no)\n', 1)],
 "environment_doors": [("i, j, id, levels, block, k, l, m⟩ := h", "i, j, ⟨id, levels, block, k, l, m⟩, t⟩ := h", 1), ("i, j, id, levels, block, k, within.block l, m⟩", "i, j, ⟨id, levels, block, k, within.block l, m⟩, within.truths t⟩", 1)],
 "bound_shortcuts": [
  ("  signs : kind = .difference", "  split : world.Chooses x.counting.no x.counting.yes x.split\n  signs : kind = .difference", 1),
  ("∃ id, known one = .constant id [] ∧ world.shortcut id one", "∃ id levels, known one = .constant id levels ∧ world.shortcut id one", 1)],
}
for name, changes in CHANGES.items():
    path = KNOT / f"{name}.lean"; text = path.read_text()
    for old, new, count in changes:
        assert text.count(old) == count, (name, old[:80], text.count(old), count)
        text = text.replace(old, new)
    path.write_text(text)
