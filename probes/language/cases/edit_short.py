#!/usr/bin/env python3
from pathlib import Path
def r(text, old, new, count=1):
    assert text.count(old) == count, (text.count(old), old[:90]); return text.replace(old, new)
p = Path("calls.lean"); t = p.read_text()
s = t.index("def Heap.Equates"); e = t.index("/-- A function that throws its text twice")
part = r(t[s:e], "heap.ready s → heap.text s v a", "d ≤ 2 ^ 62 → heap.ready s → heap.text s v a")
t = t[:s] + part + t[e:]
t = r(t, "/-- The function at this place answers whether the two texts it is called with are one. -/", "/-- The function at this place answers whether the two texts it is called with are one, in a run of less than 2^62 steps. -/")
p.write_text(t)
p = Path("patterns.lean"); t = p.read_text()
s = t.index("theorem equal_ends"); e = t.index("mutual", s)
part = r(t[s:e], "(ready : heap.ready s)", "(short : d ≤ 2 ^ 62) (ready : heap.ready s)")
part = r(part, "equates ready one", "equates short ready one")
t = t[:s] + part + t[e:]
s = t.index("theorem tested_ends"); e = t.index("\nend", s)
part = t[s:e]
part = r(part, "→ heap.ready s →", "→ d ≤ 2 ^ 62 → heap.ready s →", 2)
part = part.replace("outcome, is, ready,", "outcome, is, short, ready,").replace("is, count, ready,", "is, count, short, ready,")
part = r(part, "parts_is count ready", "parts_is count short ready")
part = r(part, "test_is ready stands", "test_is short ready stands")
part = r(part, "(by simpa using count) later1.later.1", "(by simpa using count) short later1.later.1")
part = r(part, "equal_is ready holds", "equal_is short ready holds")
part = r(part, "is, _, _, _, _, _ | .name _,", "is, _, _, _, _, _, _ | .name _,")
part = r(part, "is, _, _, _, _, _ => by simp [tested] at is", "is, _, _, _, _, _, _ => by simp [tested] at is")
part = r(part, "count, _, _, _, _ => by simp at count", "count, _, _, _, _, _ => by simp at count")
t = t[:s] + part + t[e:]
p.write_text(t)
p = Path("sound.lean"); t = p.read_text()
t = r(t, "theorem arms_meet {state : State} {values : Option valtype} {ty : Ty} (serves", "theorem arms_meet {state : State} {values : Option valtype} {ty : Ty} (short : top ≤ 2 ^ 62) (serves")
t = r(t, "tested_ends serves tagged _ tests ready", "tested_ends serves tagged _ tests (Nat.le_trans low short) ready")
t = r(t, "equates later1.1 one two h", "equates (by omega) later1.1 one two h")
t = r(t, "arms_meet carries.serves", "arms_meet short carries.serves")
p.write_text(t)
