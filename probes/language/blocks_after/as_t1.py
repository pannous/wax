#!/usr/bin/env python3
"""Tests a draft on other imports than its own, while those are being made: as_t1.py <module> <import>..."""
import re, sys
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
module, *imports = sys.argv[1:]
text = re.sub(r"^import \w+\n", "", (KNOT / f"{module}.lean").read_text(), flags=re.M)
(KNOT / "t1.lean").write_text("".join(f"import {one}\n" for one in imports) + text)
