#!/usr/bin/env python3
"""Gives each generated <x>_forms.lean's Program its third field."""
import glob
import re

for file in glob.glob("*_forms.lean"):
    text = open(file).read()
    text, count = re.subn(r"^(\], .*)⟩$", r"\1, none⟩", text, count=1, flags=re.M)
    print(file, count)
    open(file, "w").write(text)
