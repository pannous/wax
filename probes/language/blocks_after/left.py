#!/usr/bin/env python3
"""Which modules an asked draft still waits for: left.py <module>..."""
import re, sys
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
def imports(name): return [m for m in re.findall(r"^import (\w+)$", (KNOT / f"{name}.lean").read_text(), re.M) if (KNOT / f"{m}.lean").exists()]
def main():
    fresh = {}
    def stamp(name):
        if name not in fresh:
            olean = KNOT / f"{name}.olean"
            below = [stamp(m) for m in imports(name)]
            made = olean.stat().st_mtime if olean.exists() else 0
            fresh[name] = made if None not in below and made >= max([(KNOT / f"{name}.lean").stat().st_mtime, *below]) else None
        return fresh[name]
    for asked in sys.argv[1:]: stamp(asked)
    print(len(fresh), "modules, waiting:", " ".join(n for n, made in fresh.items() if made is None))
main()
