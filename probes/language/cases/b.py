#!/usr/bin/env python3
"""Compiles a draft module of knot/ and every module it rests on that is older than its source or its imports: b.py <module>..."""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
AT_ONCE = 3

def imports(name):
    return [m for m in re.findall(r"^import (\w+)$", (KNOT / f"{name}.lean").read_text(), re.M) if (KNOT / f"{m}.lean").exists()]
def made(name):
    olean = KNOT / f"{name}.olean"
    return olean.stat().st_mtime if olean.exists() else 0

def main():
    needs = {}
    def walk(name):
        if name not in needs:
            needs[name] = imports(name)
            for other in needs[name]: walk(other)
    for asked in sys.argv[1:]: walk(asked)
    left, bad = set(needs), []
    with ThreadPoolExecutor(AT_ONCE) as pool:
        while left and not bad:
            ready = [n for n in left if not left & set(needs[n])]
            if not ready: sys.exit(f"these import each other in a circle: {sorted(left)}")
            stale = [n for n in ready if made(n) < max([(KNOT / f"{n}.lean").stat().st_mtime] + [made(m) for m in needs[n]])]
            for name, said in pool.map(lambda n: (n, subprocess.run(["bash", "l.sh", n, "400000"], capture_output=True, text=True, cwd=KNOT.parent).stdout), stale):
                if "error" in said or "not made" in said:
                    bad.append(name); print(name, "FAILS")
                else: print(name, "made", flush=True)
            left -= set(ready)
    print("all made" if not bad else f"stopped at {bad}")
main()
