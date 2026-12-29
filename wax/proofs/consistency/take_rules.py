#!/usr/bin/env python3
"""Takes the kernel's rules, unchanged, out of the drafts of the checker theorem into rules_taken.lean: take_rules.py [--check]
rules.lean goes in whole. Of the modules about emitted code it rests on, only the definitions it uses go in, each as it is written there."""
import argparse
import subprocess
from pathlib import Path

COMMIT = "ee995ce8fb0407e0cf77608e3705e1022ca7a1d1"
FOLDER = "probes/language/blocks_after/knot"
TAKEN = Path(__file__).parent / "rules_taken.lean"
# what is taken before the rules, and after them: a module and the first words of each definition
BEFORE = [
    ("named", ["inductive Level"]),
    ("trees", ["inductive Term", "def Term.loose", "def Term.placed"]),
    ("leveled", ["def Level.given", "def Term.given"]),
    ("placed", ["def Term.enclosed"]),
    ("reducing", ["def Term.applied"]),
    ("opened", ["def Term.under"]),
    ("limbs", ["def worth"]),
]
AFTER = [("fresh_environment", ["def World.empty"]), ("reaching", ["def Hypotheses.none"]), ("history", ["def falsehood"])]


def lines_of(module):
    source = f"{COMMIT}:{FOLDER}/{module}.lean"
    return subprocess.run(["git", "show", source], check=True, capture_output=True, text=True, cwd=TAKEN.parent).stdout.splitlines()


def definition(lines, head):
    """The definition that begins with these words: its line and every indented line after it."""
    starts = [at for at, line in enumerate(lines) if line.startswith((head + " ", head + ":"))]
    if len(starts) != 1:
        raise SystemExit(f"{head}: {len(starts)} definitions, one expected")
    end = starts[0] + 1
    while end < len(lines) and lines[end].startswith(" "):
        end += 1
    return "\n".join(lines[starts[0]:end])


def definitions(wanted):
    return "\n\n".join(definition(lines_of(module), head) for module, heads in wanted for head in heads)


def taken():
    rules = "\n".join(line for line in lines_of("rules") if not line.startswith("import "))
    opened = "namespace Language.Kernel\n\n{}\n\nend Language.Kernel\n"
    note = f"/- Taken by take_rules.py from {FOLDER} at {COMMIT}. Not to be edited. -/"
    return "\n".join([note, opened.format(definitions(BEFORE)), rules, "", opened.format(definitions(AFTER))])


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--check", action="store_true", help="say whether rules_taken.lean is what would be taken, and write nothing")
    if not options.parse_args().check:
        TAKEN.write_text(taken())
    elif TAKEN.read_text() != taken():
        raise SystemExit(f"{TAKEN} differs from the rules at {COMMIT}")
