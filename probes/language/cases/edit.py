"""Replacements in drafts, each found exactly as often as said."""
import sys
def edits(path, *pairs):
    s = open(path).read()
    for pair in pairs:
        a, b, n = (*pair, 1) if len(pair) == 2 else pair
        found = s.count(a)
        if found != n:
            sys.exit(f"{path}: {found} times, not {n}: {a[:120]!r}")
        s = s.replace(a, b)
    open(path, "w").write(s)
