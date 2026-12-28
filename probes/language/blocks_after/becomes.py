#!/usr/bin/env python3
"""The repaired rules: computing goes forwards only (`Becomes`), and two terms are equal over a third only where one becomes it. Run once, in knot/."""
import re
def split(text, head, tail):
    a = text.index(head); b = text.index(tail, a); return text[:a], text[a:b], text[b:]
STEPS = ["beta","zeta","delta","iota","field","lifted","induced","joined","compared","none","next","shortcut","expanded","only"]
def constructors(block):
    """the pieces of an inductive, each `  | name` with the lines before the next (its doc before it)"""
    pieces = re.split(r"(?m)^(?=  (?:\| |/-))", block)
    return pieces
r = open("rules.lean").read()
before, eq, after = split(r, "/-- Which terms are equal by definition. -/", "/-- What type a term has. -/")
pieces = constructors(eq)
head, rest = pieces[0], pieces[1:]
name = lambda p: (re.match(r"  \| (\w+)", p) or [None, None])[1]
moved, kept, doc = [], [], ""
for p in rest:
    if name(p) is None: doc += p; continue
    if name(p) in STEPS: moved.append(doc + p)
    elif name(p) != "past": kept.append(doc + p)
    doc = ""
step = "".join(moved)
# the conclusion of each step is `Becomes`
lines = []
for piece in moved:
    i = piece.rindex("Equal world hypotheses"); lines.append(piece[:i] + "Becomes world hypotheses" + piece[i+len("Equal world hypotheses"):])
step = "".join(lines)
step = step.replace("Equal world hypotheses type ((Term.constant", "Becomes world hypotheses type ((Term.constant").replace("Equal world hypotheses sort (.sort level)", "Becomes world hypotheses sort (.sort level)")
step = re.sub(r"  /- (computing|counts|by type) -/\n", "", step)
becomes = """/-- What a term computes to, each step forwards: what has a type becomes only what has that type. -/
inductive Becomes (world : World) : Hypotheses → Term → Term → Prop
  | here (term : Term) : Becomes world hypotheses term term
  | past : (∀ id ∈ next.frees, Reached hypotheses one id) → Becomes world hypotheses one next → Becomes world hypotheses next other → Becomes world hypotheses one other
  | apply : Becomes world hypotheses function function' → Becomes world hypotheses argument argument' → Becomes world hypotheses (.apply function argument) (.apply function' argument')
  | projection : Becomes world hypotheses of of' → Becomes world hypotheses (.projection owner field of) (.projection owner field of')
""" + step + """  /- a count and the case it stands for, read back -/
  | first : world.counting = some counting → literal.count = some 0 → Becomes world hypotheses counting.zero literal
  | successor : world.counting = some counting → literal.count = some (n + 1) → smaller.count = some n → Becomes world hypotheses (.apply counting.successor smaller) literal
"""
equal = "".join(kept).replace("Equal world hypotheses type ((Term.constant", "Becomes world hypotheses type ((Term.constant")
equal = equal.replace("  | sort : one.Same", "  | computed : (∀ id ∈ next.frees, Reached hypotheses one id) → Becomes world hypotheses one next → Equal world hypotheses next other → Equal world hypotheses one other\n  | sort : one.Same", 1)
equal = re.sub(r"  /- (computing|counts) -/\n", "", equal)
after = after.replace("Equal world hypotheses type (.pi domain body)", "Becomes world hypotheses type (.pi domain body)").replace("Equal world hypotheses sort (.sort level)", "Becomes world hypotheses sort (.sort level)").replace("Equal world (hypotheses.with key domain) sort' (.sort level')", "Becomes world (hypotheses.with key domain) sort' (.sort level')").replace("Equal world hypotheses type ((Term.constant", "Becomes world hypotheses type ((Term.constant")
open("rules.lean", "w").write(before + becomes + head + equal + after)
