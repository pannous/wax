#!/usr/bin/env python3
"""Takes the kernel's rules, unchanged, out of the checker's modules beside this folder into rules_taken.lean: take_rules.py [--check]
rules.lean goes in whole. Of every other module only the definitions the statement needs go in, each as it is written there."""
import argparse
import re
from pathlib import Path

LANGUAGE = Path(__file__).parent.parent / "language"
# where a module of the rules may lie
FOLDERS = [LANGUAGE / "checker", LANGUAGE / "kernel", LANGUAGE]
TAKEN = Path(__file__).parent / "rules_taken.lean"
# a name of the rules that this Lean reads as a word of its own is written in quotes: the name is the same
RESERVED = re.compile(r"(?<![\w.«])(given)(?![\w.»'])")
KINDS = ["inductive", "structure", "def", "abbrev", "theorem"]
# what is taken before the rules, and after them: each row a module and the names of its definitions
BEFORE = """
named: Level
trees: Term | Term.loose | Term.placed
leveled: Level.given | Term.given
placed: Term.enclosed
reducing: Term.applied
opened: Term.under
limbs: worth
"""
AFTER = """
opened: Term.replaced
turned_back: Term.instead
limbs: Bounded | Topped
reaching: Hypotheses.none
fitting: typedBy | Fit
stands: World.Whole
growing: Term.named | Term.Founded | Term.Among | World.with | World.Settled | World.Free | Licensed
gathering: Term.uses
dependence: Dependence | Dependences | Dependences.Names | Dependences.Reaches | Dependences.with
depending: Uses
history: Kind.By | World.empty | falsehood | World.Truths
bound_shortcuts: Counting.Of
shortcut_noted: World.numbering
grown: Entry | World.grown | World.Opens
quotient_types: Quotients.u | Quotients.v | Quotients.former | Quotients.quotiented | Quotients.of | Quotients.lift | Quotients.induct | Quotients.entries
quotient_settled: Quotients.parts
growing: World.Within | World.Within.single | World.Within.known | Shortcut.Gives.wider | mutual Becomes.wider | World.with_here | World.with_apart | World.with_block_apart | World.with_within
"""
# the variables the theorems taken speak of
VARIABLES = "variable {world larger : World} {block : Option Block}\n\n"


def lines_of(module):
    for folder in FOLDERS:
        source = folder / f"{module}.lean"
        if source.exists():
            return source.read_text().splitlines()
    raise SystemExit(f"{module}.lean lies in none of {', '.join(map(str, FOLDERS))}")


def definition(lines, name):
    """The definition or theorem of this name: its line and every indented line after it. One of several stated together, `mutual name`, is taken with them all; one that its module states inside a namespace, `Space.name`, is taken with its full name."""
    together = name.startswith("mutual ")
    name = name.removeprefix("mutual ")
    space, _, own = name.rpartition(".")
    inside = f"namespace {space}" in lines
    stated = own if inside else name
    heads = tuple(f"{kind} {stated}{after}" for kind in KINDS for after in (" ", ":"))
    starts = [at for at, line in enumerate(lines) if line.startswith(heads)]
    if len(starts) != 1:
        raise SystemExit(f"{name}: {len(starts)} definitions, one expected")
    if together:
        first = max(at for at, line in enumerate(lines[:starts[0]]) if line == "mutual")
        return "\n".join(lines[first:lines.index("end", first) + 1])
    end = starts[0] + 1
    while end < len(lines) and lines[end].startswith(" "):
        end += 1
    whole = "\n".join(lines[starts[0]:end])
    return whole.replace(f" {stated}", f" {name}", 1) if inside else whole


def definitions(wanted):
    taken = []
    for row in wanted.strip().splitlines():
        module, names = row.split(": ")
        lines = lines_of(module)
        taken += [definition(lines, name) for name in names.split(" | ")]
    return "\n\n".join(taken)


def taken():
    rules = "\n".join(line for line in lines_of("rules") if not line.startswith("import "))
    opened = "namespace Language.Kernel\n\n{}\n\nend Language.Kernel\n"
    note = "/- Taken by take_rules.py from wax/proofs/language. Not to be edited. -/"
    text = "\n".join([note, opened.format(definitions(BEFORE)), rules, "", opened.format(VARIABLES + definitions(AFTER))])
    return RESERVED.sub(r"«\1»", text)


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--check", action="store_true", help="say whether rules_taken.lean is what would be taken, and write nothing")
    if not options.parse_args().check:
        TAKEN.write_text(taken())
    elif TAKEN.read_text() != taken():
        raise SystemExit(f"{TAKEN} differs from the rules: take_rules.py takes them anew")
