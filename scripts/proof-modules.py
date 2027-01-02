#!/usr/bin/env python3
"""proof-modules.py [--into <folder>] <module>…: these Lean modules of the language proof and all they import, each built
again only where its text, or that of one it imports, changed. They lie in data/lean/modules, or in the folder given; a
<module>.own.lean there stands in place of the tree's source, for a trial. What Lean said is in <module>.said.
Run it through scripts/job-slot.sh: one module takes up to 7 GB. It needs WasmPi compiled in data/lean/wasmpi."""

import hashlib
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LANGUAGE = ROOT / "wax/proofs/language"
SOURCES = [LANGUAGE / part for part in (".", "kernel", "checker", "wasm", "tool", "laws")] + [ROOT / "wax/proofs/consistency"]
MODULES = ROOT / "data/lean/modules"
LIBRARY = ROOT / "data/lean/wasmpi/.lake/build/lib/lean"
IMPORTED = re.compile(r"^(?:public )?import ([\w.]+)", re.M)
# what test/wax/lean_modules.sh writes before these two
PREFIX = {"names": "import Lean\n", "words": "import names\n"}


def source(name, folder):
    places = [folder / f"{name}.own.lean"] + [part / f"{name}.lean" for part in SOURCES]
    return next((place for place in places if place.exists()), None)


def compiled(name, folder, text):
    """Whether Lean takes the module; its errors are printed."""
    (folder / f"{name}.lean").write_text(text)
    ran = subprocess.run(
        ["nice", "lean", "-o", f"{name}.olean", f"{name}.lean"],
        cwd=folder,
        env={**os.environ, "LEAN_PATH": f"{LIBRARY}:."},
        capture_output=True,
        text=True,
    )
    said = ran.stdout + ran.stderr
    (folder / f"{name}.said").write_text(said)
    good = ran.returncode == 0
    wanted = "sorry" if good else "error"
    print(f"{name} {'built' if good else 'FAILS'}", *[line for line in said.splitlines() if wanted in line], sep="\n  ", flush=True)
    return good


def built(name, folder, done):
    """Whether a module stands, and the key of its text and of all it imports."""
    if name in done:
        return done[name]
    path = source(name, folder)
    if path is None:  # one of Lean's or WasmPi's own
        return True, name
    text = PREFIX.get(name, "") + path.read_text()
    below = [built(needed, folder, done) for needed in IMPORTED.findall(text)]
    key = hashlib.sha256("\n".join([text] + [of for _, of in below]).encode()).hexdigest()
    good = all(fine for fine, _ in below)
    stamp = folder / f"{name}.key"
    if good and not ((folder / f"{name}.olean").exists() and stamp.exists() and stamp.read_text() == key):
        stamp.unlink(missing_ok=True)
        good = compiled(name, folder, text)
        if good:
            stamp.write_text(key)
    done[name] = (good, key)
    return done[name]


def main():
    given = sys.argv[1:]
    folder = MODULES
    if given[:1] == ["--into"] and len(given) > 1:
        folder = pathlib.Path(given[1]).resolve()
        given = given[2:]
    unknown = [name for name in given if source(name, folder) is None]
    if not given or unknown:
        sys.exit(f"no module {', '.join(unknown)}" if unknown and not unknown[0].startswith("-") else __doc__)
    folder.mkdir(parents=True, exist_ok=True)
    done = {}
    sys.exit(0 if all([built(name, folder, done)[0] for name in given]) else 1)


main()
