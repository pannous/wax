#!/usr/bin/env python3
"""Checks came_alone.lean and came_linked.lean beside the drafts of the checker theorem, whose `World.Came` they speak of: check_drafts.py <empty folder> [--jobs 3]
The drafts are written to the folder at the commit of take_rules.py and compiled there with Lean 4.34.1, those that `history` needs and no other."""
import argparse
import os
import re
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from take_rules import lines_of

HERE = Path(__file__).parent
LEAN = ["lean", "+leanprover/lean4:v4.34.1"]
THEOREMS = ["came_alone", "came_linked"]
# what is said over the rules taken is said here over the drafts they were taken from
SHARED = ["alone", "links", "patterns", "linked"]


def needed(module, texts):
    """The drafts this one imports, each after those it imports itself, and then this one."""
    if module in texts:
        return
    text = (HERE / f"{module}.lean").read_text().replace("import rules_taken", "import history") if module in THEOREMS + SHARED else "\n".join(lines_of(module)) + "\n"
    imports = [name for name in re.findall(r"^import (\S+)", text, re.M) if name != "Lean"]
    for name in imports:
        needed(name, texts)
    texts[module] = (text, imports)


def compile_all(folder, jobs):
    texts = {}
    for module in THEOREMS:
        needed(module, texts)
    folder.mkdir(parents=True, exist_ok=True)

    def compiled(module):
        text, _ = texts[module]
        source, result = folder / f"{module}.lean", folder / f"{module}.olean"
        if result.exists() and source.read_text() == text:
            return True
        source.write_text(text)
        run = subprocess.run([*LEAN, "-R", ".", "-o", result.name, source.name], cwd=folder, capture_output=True, text=True, env={**os.environ, "LEAN_PATH": str(folder.resolve())})
        if run.returncode or module in THEOREMS:
            print(run.stdout + run.stderr)
        return run.returncode == 0

    # a module goes to a worker once all it imports is compiled; one that is never reached is not compiled either
    started, done, running = set(), set(), {}
    with ThreadPoolExecutor(jobs) as workers:
        while True:
            for module, (_, imports) in texts.items():
                if module not in started and done.issuperset(imports):
                    started.add(module)
                    running[workers.submit(compiled, module)] = module
            if not running:
                return [module for module in texts if module not in done]
            for one in wait(running, return_when=FIRST_COMPLETED).done:
                module = running.pop(one)
                if one.result():
                    done.add(module)


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("folder", type=Path)
    options.add_argument("--jobs", type=int, default=3)
    given = options.parse_args()
    failed = compile_all(given.folder, given.jobs)
    raise SystemExit(f"not compiled: {', '.join(failed)}" if failed else 0)
