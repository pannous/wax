#!/usr/bin/env python3
"""Checks came_promises.lean and came_linked.lean beside the rules of main, whose `World.Came` they speak of: check_rules.py <empty folder> [--jobs 3]
The rules are written to the folder at the commit of take_rules.py and compiled there with Lean 4.34.1, those that `history` needs and no other.
Some of them read the forms of wax/proofs/language/checker.wax, which wax writes: `wax` is to be on the path, its seed beside it (scripts/cloud-toolchain.sh)."""
import argparse
import os
import re
import shutil
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from take_rules import COMMIT, LANGUAGE, lines_of

HERE = Path(__file__).parent
LEAN = ["lean", "+leanprover/lean4:v4.34.1"]
THEOREMS = ["came_promises", "came_linked"]
# what is said over the rules taken is said here over the rules they were taken from
SHARED = ["links", "patterns", "equality", "linked"]
# the forms of the checker's program, and what the modules that import nothing are read after, as test/wax/lean_modules.sh puts them together
FORMS = "terms_forms"
FIRST = {"names": "Lean", "words": "names", FORMS: "forms"}
HEAP = ["--heap-mb", "4096"]


def forms_of(folder):
    """The checker's program as the emitter takes it, written once by wax out of the files of that commit."""
    written = folder / "forms" / "checker.lean"
    if not written.exists():
        tree = folder.resolve() / "forms" / "tree"
        tree.mkdir(parents=True, exist_ok=True)
        files = subprocess.run(["git", "archive", COMMIT, "wax"], check=True, capture_output=True, cwd=HERE.parents[2]).stdout
        subprocess.run(["tar", "-x", "-C", tree], check=True, input=files, stderr=subprocess.DEVNULL)
        wax = shutil.which("wax")
        if not wax:
            raise SystemExit("no wax on the path: scripts/cloud-toolchain.sh installs it")
        exporter = tree / "forms_exported.wasm"
        subprocess.run([wax, *HEAP, "wax.wasm", tree / "wax/prove/forms_exported.wax", exporter], check=True, cwd=Path(wax).resolve().parent / "wax-seed")
        forms = subprocess.run([wax, *HEAP, exporter, f"{tree}/wax/", tree / LANGUAGE / "checker.wax"], check=True, capture_output=True, text=True).stdout
        written.write_text(forms)
    return written.read_text()


def text_of(module, folder):
    if module in THEOREMS + SHARED:
        return (HERE / f"{module}.lean").read_text().replace("import rules_taken", "import history")
    text = forms_of(folder) if module == FORMS else "\n".join(lines_of(module)) + "\n"
    return f"import {FIRST[module]}\n{text}" if module in FIRST else text


def needed(module, texts, folder):
    """The rules this one imports, each after those it imports itself, and then this one."""
    if module in texts:
        return
    text = text_of(module, folder)
    imports = [name for name in re.findall(r"^import (\S+)", text, re.M) if name != "Lean"]
    for name in imports:
        needed(name, texts, folder)
    texts[module] = (text, imports)


def compile_all(folder, jobs):
    folder.mkdir(parents=True, exist_ok=True)
    texts = {}
    for module in THEOREMS:
        needed(module, texts, folder)

    # what was compiled anew: what imports it is stale, whatever its own text
    anew = set()

    def compiled(module):
        text, imports = texts[module]
        source, result = folder / f"{module}.lean", folder / f"{module}.olean"
        if result.exists() and source.read_text() == text and anew.isdisjoint(imports):
            return True
        anew.add(module)
        result.unlink(missing_ok=True)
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
