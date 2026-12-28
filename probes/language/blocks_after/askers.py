#!/usr/bin/env python3
"""The functions handed a function value that may go on for ever, by what the program's forms say."""
import re
from pathlib import Path
forms = {}
for line in (Path(__file__).parent / "knot/terms_forms.lean").read_text().split("\n"):
    m = re.match(r'⟨"([^"]*)", \[.*?\], (.*)⟩', line)
    if m: forms[m[1]] = m[2]
short = lambda k: re.sub(r" \d+ \d+:\d+", "", re.sub(r"\d+#\d+ ", "", k))
KEY = r'\.(?:call|function) "([^"]*)"'
STARTS = ["key_place", "key_slotted", "deeper", "stepped", "declaration_of", "sort_level", "levels_declared", "hypothesis_of", "numeral_rule", "quoted_rule", "level_at_most"]
calls = {k: {c for c in re.findall(KEY, f) if "refused (" not in c and "raise (" not in c} for k, f in forms.items()}
found = {k for k in forms if any(short(k).startswith(s + " (") for s in STARTS)}
while True:
    more = {k for k, c in calls.items() if k not in found and c & found}
    if not more: break
    found |= more
askers = {}
for k, f in forms.items():
    # a call with a function value among its own arguments
    stack = []; i = 0
    for m in re.finditer(r'\.call "([^"]*)" \[|\.function "([^"]*)" \[|\[|\]', f):
        if m[0] == "]": stack.pop()
        else:
            if m[2] is not None and m[2] in found:
                holder = next((s for s in reversed(stack) if s), None)
                askers.setdefault(short(holder or "?"), set()).add(short(k))
            stack.append(m[1])
for a, ks in sorted(askers.items()): print(a, "<-", "; ".join(sorted(x[:60] for x in ks))[:200])
