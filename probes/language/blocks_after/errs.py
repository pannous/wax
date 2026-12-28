#!/usr/bin/env python3
"""What Lean says, without the contexts: python3 errs.py < said"""
import re, sys
WIDE = 420
keep = 0
for line in sys.stdin:
    head = re.match(r"\S+\.lean:\d+:\d+: |\S+ rests on|\S+ is not made", line)
    if "linter" in line or line.startswith(("Hint", "Note", "  [apply]")): continue
    if head: keep = 9 if "error" in line else 1
    elif line.startswith("⊢"): keep = 14
    elif re.match(r"^[a-zA-Z_✝'₀-₉ ]+ : ", line) or (re.match(r"^  +", line) and keep <= 0): keep = 0 if keep < 9 else keep
    if keep > 0: print(line.rstrip()[:WIDE]); keep -= 1
