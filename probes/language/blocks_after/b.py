#!/usr/bin/env python3
"""Compiles a draft module of knot/ and every module it rests on that is older than its source or its imports; what rests on a failing one is left out: b.py <module>..."""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
KNOT = Path(__file__).parent / "knot"
AT_ONCE = 2

def imports(name):
    return [m for m in re.findall(r"^import (\w+)$", (KNOT / f"{name}.lean").read_text(), re.M) if (KNOT / f"{m}.lean").exists()]
def made(name):
    olean = KNOT / f"{name}.olean"
    return olean.stat().st_mtime if olean.exists() else 0
def said_of(name):
    return name, subprocess.run(["bash", "l.sh", name, "400000"], capture_output=True, text=True, cwd=KNOT.parent).stdout

def main():
    needs = {}
    def walk(name):
        if name not in needs:
            needs[name] = imports(name)
            for other in needs[name]: walk(other)
    for asked in sys.argv[1:]: walk(asked)
    left, bad, resting = set(needs), [], set()
    with ThreadPoolExecutor(AT_ONCE) as pool:
        while left:
            onto_bad = {n for n in left if set(needs[n]) & (set(bad) | resting)}
            if onto_bad:
                resting |= onto_bad; left -= onto_bad
                continue
            ready = [n for n in left if not left & set(needs[n])]
            if not ready: sys.exit(f"these import each other in a circle: {sorted(left)}")
            stale = [n for n in ready if made(n) < max([(KNOT / f"{n}.lean").stat().st_mtime] + [made(m) for m in needs[n]])]
            for name, said in pool.map(said_of, stale):
                if "error" in said or "not made" in said:
                    bad.append(name); print(name, "FAILS", flush=True)
                else: print(name, "made", flush=True)
            left -= set(ready)
    print("all made" if not bad else f"failing: {bad}; resting on them: {sorted(resting)}")
main()
