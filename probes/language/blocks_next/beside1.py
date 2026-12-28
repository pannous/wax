#!/usr/bin/env python3
"""Tells what the environment says of counts from its own places."""
import re, pathlib
def edit(name, pairs):
    path = pathlib.Path(name); text = path.read_text()
    for old, new in pairs:
        assert text.count(old) == 1, (name, text.count(old), old[:90])
        text = text.replace(old, new)
    path.write_text(text)
t = pathlib.Path("tells.lean").read_text()
def cut(start, end):
    global t
    a = t.index(start); b = t.index(end, a)
    piece = t[a:b]; t = t[:a] + t[b:]
    return piece
shows = cut("/-- The objects seen are these, and those of the roll stand as it says. -/", "/-- The places that are owned, each with what is there. -/")
old = cut("/-- The functions bound to shortcuts are the world's. -/", "/-- A type's declaration has the facts of the world's block. -/")
new = shows + '''/-- A roll that has all of another shows what the other shows. -/
theorem Shows.fewer {roll others : List (Nat × Object)} {seen objects : List Object} (h : Shows others seen objects) (all : ∀ one ∈ roll, one ∈ others) : Shows roll seen objects := ⟨h.sees, fun one among => h.roll one (all one among)⟩
/-- An object that stands among the seen or on the roll. -/
def Stood (roll : List (Nat × Object)) (seen : List Object) (address : Nat) (object : Object) : Prop := ∀ objects, Shows roll seen objects → objects[address]? = some object
theorem Stood.seen {roll others : List (Nat × Object)} {seen seen' : List Object} {address : Nat} {object : Object} (h : Stood roll seen address object) (sees : Sees seen seen') (all : ∀ one ∈ roll, one ∈ others) : Stood others seen' address object :=
  fun _ shows => h _ ((shows.fewer all).before sees)
/-- The functions bound to shortcuts are the world's. -/
def Bounds (world : World) (roll : List (Nat × Object)) (objects : List Object) (value : Value) : Prop := ∃ address items, value = .object address ∧ Stood roll objects address (.list items) ∧
  ∀ item ∈ items, ∃ bound function statements id, ∃ shortcut : Shortcut, item = .object bound ∧ objects[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case shortcut.named []), ("statements", statements)]) ∧
    Named objects id function ∧ id ≠ 0 ∧ world.shortcut id = some shortcut ∧ ∃ terms, AllHeld objects terms statements
theorem Bounds.seen {world : World} {roll others' : List (Nat × Object)} {objects others : List Object} {value : Value} (h : Bounds world roll objects value) (sees : Sees objects others) (all : ∀ one ∈ roll, one ∈ others') : Bounds world others' others value := by
  obtain ⟨address, items, rfl, there, each⟩ := h
  exact ⟨address, items, rfl, there.seen sees all, fun item among => let ⟨bound, function, statements, id, shortcut, is, record, named, a, b, terms, held⟩ := each item among; ⟨bound, function, statements, id, shortcut, is, sees record (by nofun), named.seen sees, a, b, terms, held.seen sees⟩⟩
/-- The field holds the term. -/
def Reads (objects : List Object) (fields : List (String × Value)) (name : String) (term : Term) : Prop := ∃ value, fields.lookup name = some value ∧ Held objects term value
theorem Reads.seen {objects others : List Object} {fields : List (String × Value)} {name : String} {term : Term} (h : Reads objects fields name term) (sees : Sees objects others) : Reads others fields name term :=
  let ⟨value, is, held⟩ := h; ⟨value, is, held.seen sees⟩
/-- What is said of counts in the environment, in a record it changes. -/
def Numbers (world : World) (counting : Counting) (roll : List (Nat × Object)) (objects : List Object) (value : Value) : Prop := ∃ address fields shortcuts truth equality, value = .object address ∧ Stood roll objects address (.record "Numbers" fields) ∧
  Reads objects fields "number" counting.number ∧ Reads objects fields "zero" counting.zero ∧ Reads objects fields "successor" counting.successor ∧ Reads objects fields "yes_case" counting.yes ∧ Reads objects fields "no_case" counting.no ∧
  fields.lookup "shortcuts" = some shortcuts ∧ Bounds world roll objects shortcuts ∧ Reads objects fields "truth" truth ∧ Reads objects fields "equality" equality
theorem Numbers.seen {world : World} {counting : Counting} {roll others' : List (Nat × Object)} {objects others : List Object} {value : Value} (h : Numbers world counting roll objects value) (sees : Sees objects others) (all : ∀ one ∈ roll, one ∈ others') : Numbers world counting others' others value := by
  obtain ⟨address, fields, shortcuts, truth, equality, is, there, a, b, c, d, e, f, g, i, j⟩ := h
  exact ⟨address, fields, shortcuts, truth, equality, is, there.seen sees all, a.seen sees, b.seen sees, c.seen sees, d.seen sees, e.seen sees, f, g.seen sees all, i.seen sees, j.seen sees⟩
/-- What the environment says of the int's two cases. -/
def Splits (world : World) (objects : List Object) (value : Value) : Prop := ∀ address, value = .object address → ∃ type natural negative sum minus above,
  objects[address]? = some (.record "Integers" [("type", type), ("natural", natural), ("negative", negative), ("sum", sum), ("minus", minus), ("not_above", above)]) ∧
  (∀ value ∈ [type, natural, negative, sum, minus, above], ∃ term, Held objects term value) ∧ ∀ counting, world.counting = some counting → Held objects counting.natural natural ∧ Held objects counting.negative negative
theorem Splits.seen {world : World} {objects others : List Object} {value : Value} (h : Splits world objects value) (sees : Sees objects others) : Splits world others value := fun address is =>
  let ⟨type, natural, negative, sum, minus, above, there, each, held⟩ := h address is
  ⟨type, natural, negative, sum, minus, above, sees there (by nofun), fun value among => let ⟨term, is⟩ := each value among; ⟨term, is.seen sees⟩, fun counting known => ⟨(held counting known).1.seen sees, (held counting known).2.seen sees⟩⟩
/-- What the environment says of literals, of counts, of the int's cases and of quotients is the world's. -/
def Speaks (world : World) (roll : List (Nat × Object)) (objects : List Object) (fields : List (String × Value)) : Prop := ∃ literals numbers quotients, fields.lookup "literals" = some literals ∧ fields.lookup "numbers" = some numbers ∧ fields.lookup "quotients" = some quotients ∧
  (literals = .nothing ∨ ∃ address number text truth yes no a b y n t, literals = .object address ∧ objects[address]? = some (.record "Literals" [("number", number), ("text", text), ("truth", truth), ("yes_case", yes), ("no_case", no)]) ∧
    Held objects a number ∧ Held objects b text ∧ Held objects y yes ∧ Held objects n no ∧ (numbers = .nothing → world.number = some a) ∧ world.text = some b ∧ world.truths = some (y, n) ∧ Held objects t truth) ∧
  (numbers = .nothing ∧ world.counting = none ∨ ∃ counting : Counting, world.counting = some counting ∧ world.number = some counting.number ∧ Numbers world counting roll objects numbers) ∧
  (quotients = .nothing ∧ world.made = none ∨ ∃ address former made id, quotients = .object address ∧ objects[address]? = some (.record "Quotients" [("former", former), ("made", made)]) ∧ Named objects id made ∧ world.made = some id) ∧
  ∃ integers, fields.lookup "integers" = some integers ∧ (integers = .nothing ∨ ∃ address, integers = .object address) ∧ Splits world objects integers
theorem Speaks.seen {world : World} {roll others' : List (Nat × Object)} {objects others : List Object} {fields : List (String × Value)} (sees : Sees objects others) (all : ∀ one ∈ roll, one ∈ others') (h : Speaks world roll objects fields) : Speaks world others' others fields := by
  obtain ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k⟩ := h
  refine ⟨literals, numbers, quotients, a, b, c, d.imp id ?_, e.imp id fun ⟨counting, known, number, says⟩ => ⟨counting, known, number, says.seen sees all⟩, f.imp id ?_, integers, i, j, k.seen sees⟩
  · rintro ⟨address, number, text, truth, yes, no, a, b, y, n, t, is, there, ha, hb, hy, hn, x, z, w, ht⟩
    exact ⟨address, number, text, truth, yes, no, a, b, y, n, t, is, sees there (by nofun), ha.seen sees, hb.seen sees, hy.seen sees, hn.seen sees, x, z, w, ht.seen sees⟩
  · rintro ⟨address, former, made, id, is, there, named, known⟩
    exact ⟨address, former, made, id, is, sees there (by nofun), named.seen sees, known⟩
'''
a = t.index("/-- A type's declaration has the facts of the world's block. -/")
t = t[:a] + new + t[a:]
for o, n in [("Founds world seen id value) ∧ Speaks world seen fields ∧", "Founds world seen id value) ∧ Speaks world roll seen fields ∧"), ("founds.seen sees⟩, speaks.seen sees,\n", "founds.seen sees⟩, speaks.seen sees fun _ among => among,\n")]:
    assert t.count(o) == 1, o
    t = t.replace(o, n)
pathlib.Path("tells.lean").write_text(t)
