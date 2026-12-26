#!/usr/bin/env python3
"""The exported functions whose keys start so, places left out: short.py <forms.lean> <start of a key>..."""
import re, sys
LONGEST = 9000
functions = []
for line in open(sys.argv[1]):
    if line.startswith('⟨"'):
        functions.append(re.sub(r'"(\d+)#\d+ ([^"]*)"', lambda m: '"' + re.sub(r' \d+ \d+:\d+', '', m[2]) + '"', line.rstrip()))
for start in sys.argv[2:]:
    for function in functions:
        if function[2:].startswith(start):
            print(function[:LONGEST], '\n')
