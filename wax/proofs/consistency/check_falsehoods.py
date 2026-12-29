#!/usr/bin/env python3
"""Checks falsehood_declared.lean beside the drafts of the checker theorem, whose `World.Came` it speaks of: check_falsehoods.py <empty folder> [--jobs 3]
The drafts are written to the folder at the commit of take_rules.py and compiled there with Lean 4.34.1, those that `history` needs and no other."""
import argparse
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from take_rules import lines_of

HERE = Path(__file__).parent
LEAN = ["lean", "+leanprover/lean4:v4.34.1"]
THEOREMS = "falsehood_declared"
# what a draft's proof has to be told for Lean to take it: a module, and pairs of its words and those put for them; no definition is touched
REPAIRS = {"shapes": [("| typed _ there at_ before =>", "| @typed _ at_id _ _ there at_ before =>"), ("typedBy_later (types.take _) (types.drop _) is'", "typedBy_later (types.take (at_id - 1).toNat) (types.drop (at_id - 1).toNat) is'")]}


def needed(module, texts):
    """The drafts this one imports, each after those it imports itself, and then this one."""
    if module in texts:
        return
    text = (HERE / f"{module}.lean").read_text() if module == THEOREMS else "\n".join(lines_of(module)) + "\n"
    for old, new in REPAIRS.get(module, []):
        if text.count(old) != 1:
            raise SystemExit(f"{module}: {text.count(old)} places to repair, one expected")
        text = text.replace(old, new)
    imports = [name for name in re.findall(r"^import (\S+)", text, re.M) if name != "Lean"]
    for name in imports:
        needed(name, texts)
    texts[module] = (text, imports)


def compile_all(folder, jobs):
    texts, made = {}, {}
    needed(THEOREMS, texts)
    folder.mkdir(parents=True, exist_ok=True)

    def compiled(module):
        text, imports = texts[module]
        if not all(made[name].result() for name in imports):
            return False
        source, result = folder / f"{module}.lean", folder / f"{module}.olean"
        if result.exists() and source.read_text() == text:
            return True
        source.write_text(text)
        run = subprocess.run([*LEAN, "-R", ".", "-o", result.name, source.name], cwd=folder, capture_output=True, text=True, env={**os.environ, "LEAN_PATH": str(folder.resolve())})
        if run.returncode or module == THEOREMS:
            print(run.stdout + run.stderr)
        return run.returncode == 0

    # a module waits only for those that went to the workers before it
    with ThreadPoolExecutor(jobs) as workers:
        for module in texts:
            made[module] = workers.submit(compiled, module)
    return [module for module, done in made.items() if not done.result()]


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("folder", type=Path)
    options.add_argument("--jobs", type=int, default=3)
    given = options.parse_args()
    failed = compile_all(given.folder, given.jobs)
    raise SystemExit(f"not compiled: {', '.join(failed)}" if failed else 0)
