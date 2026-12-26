#!/usr/bin/env python3
"""The cycles of the exported checker's functions left when the named ones are taken out."""
import re, sys
SOURCE = "/Volumes/Worktrees/language-proof/probes/language/cases/knot/terms_forms.lean"
QUOTED = r'"((?:[^"\\]|\\.)*)"'

def main():
    calls = {}
    text = open(SOURCE).read()
    for part in re.split(r"\n\s*(?=⟨\")|, (?=⟨\"[^\"]*\", \[[^\]]*\], )", text):
        found = re.match(r"⟨" + QUOTED, part.strip())
        if found:
            calls[found[1]] = {k for _, k in re.findall(r"\.(call|function) " + QUOTED, part)}
    short = lambda k: re.sub(r"#\d+|\b\d+ \d+:\d+", "", k)
    cut = sys.argv[1:]
    left = {k: v for k, v in calls.items() if not any(re.sub(r"^\d+#\d+ ", "", k).startswith(c + " (") for c in cut)}
    changed = True
    while changed:
        changed = False
        for k in list(left):
            if not (left[k] & left.keys()) or not any(k in v for v in left.values()):
                del left[k]; changed = True
    for k, v in left.items():
        print(re.sub(r"\d+#\d+ | \d+ \d+:\d+", "", k), "→", ", ".join(re.sub(r"\d+#\d+ | \(.*", "", c) for c in v & left.keys()))
main()
