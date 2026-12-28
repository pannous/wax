#!/usr/bin/env python3
"""The keys the typing keeps apart take names of their own, beside those of checker_constants."""
import re
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
NEW = {"constant_keys": "ground_keys", "kept_apart": "kept_beside"}
for name in "grounds grounds_read doors environment_doors checker_doors derived typings logic_made".split():
    file = KNOT / f"{name}.lean"; text = file.read_text(); count = 0
    for old, new in NEW.items(): text, n = re.subn(rf"\b{old}\b", new, text); count += n
    file.write_text(text); print(name, count)
