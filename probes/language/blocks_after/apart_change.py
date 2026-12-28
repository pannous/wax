"""The environment's own places stand outside a check, and a world grows by a block: one change over the drafts."""
import re
from pathlib import Path
K = Path(__file__).parent / "knot"
def change(name, *pairs):
    file = K / f"{name}.lean"; text = file.read_text()
    for old, new, *count in pairs:
        n = count[0] if count else 1
        assert text.count(old) == n, (name, text.count(old), old[:90])
        text = text.replace(old, new)
    file.write_text(text)

