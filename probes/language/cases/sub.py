#!/usr/bin/env python3
"""sub.py file <<< 'old\n=====\nnew[\n#####\n...]': replaces each old, there exactly once, by its new."""
import sys

file = sys.argv[1]
text = open(file).read()
for edit in sys.stdin.read().rstrip("\n").split("\n#####\n"):
    old, new = edit.split("\n=====\n")
    if text.count(old) != 1:
        sys.exit(f"{text.count(old)} times: {old[:100]}")
    text = text.replace(old, new)
open(file, "w").write(text)
