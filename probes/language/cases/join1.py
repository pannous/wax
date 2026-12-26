#!/usr/bin/env python3
"""Text joining as an operation of the forms, put into the drafts."""
from pathlib import Path

def put(name, *pairs):
    p = Path(name); t = p.read_text()
    for old, new in pairs:
        assert t.count(old) == 1, (name, t.count(old), old[:70])
        t = t.replace(old, new)
    p.write_text(t)

put("forms.lean",
 ('  | "text.equal", [.text a, .text b] => .value (.truth (a = b))\n', '  | "text.equal", [.text a, .text b] => .value (.truth (a = b))\n  | "text.join", [.text a, .text b] => .value (.text (a ++ b))\n'),
 ('/-- The least number of bits of an int a machine', '/-- The least number of bytes no text of a machine has: an array has fewer items. -/\ndef leastUnsaidBytes : Nat := 2 ^ 32\n/-- The least number of bits of an int a machine'),
 ('(leastUnsaidLength ≤ ·.length)\n', '(leastUnsaidLength ≤ ·.length)\n  | "text.join", [.text a, .text b] => leastUnsaidBytes ≤ a.toUTF8.size + b.toUTF8.size\n'))
j = Path("joining.lean").read_text()
at = j.index("def _root_.Language.Wasm.Heap.Joins"); start = j.rindex("/--", 0, at); end = j.index("/--", at) if "/--" in j[at:j.index("theorem joins", at)] else j.index("theorem joins", at)
joins = j[start:end]
Path("joining.lean").write_text(j[:start] + j[end:])
put("calls.lean", ("/-- A function that throws its text twice, as", joins.replace("_root_.Language.Wasm.", "").strip() + "\n\n/-- A function that throws its text twice, as"))
put("patterns.lean",
 ("  equal : Option funcidx\n", "  equal : Option funcidx\n  /-- The function that joins two texts. -/\n  join : Option funcidx\n"),
 ("  equal : ∀ place, places.equal = some place → heap.Equates m place\n", "  equal : ∀ place, places.equal = some place → heap.Equates m place\n  join : ∀ place, places.join = some place → heap.Joins m place\n"))
put("compiled.lean", ("[.truth] (code ++ [.CALL place]) after\n", '[.truth] (code ++ [.CALL place]) after\n  | joined : Compiled m size gives false labels slots forms [.text, .text] code after → m.join = some place →\n      Compiled m size gives last labels slots [.prim "text.join" forms] [.text] (code ++ [.CALL place]) after\n'))
read = '''    | [.prim "text.equal" forms], code => match self false labels slots forms code with
      | some ([.text, .text], after, .CALL place :: rest) => if m.equal = some place then some ([.truth], after, rest) else none
      | _ => none
'''
case = '''    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .same first_is is⟩
'''
put("checks.lean", (read, read + read.replace("text.equal", "text.join").replace("m.equal", "m.join").replace(".truth", ".text")), (case, case + case.replace(".same", ".joined")))
s = Path("sound.lean").read_text()
at = s.index("  | same _ known ih =>"); end = s.index("  | numbering _ all ih =>")
same = s[at:end]
new = '''  | joined _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | text one =>
    cases two with | text two =>
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    have few := Nat.not_le.mp (of_decide_eq_false (said_on_machine carries.machine fits))
    obtain ⟨address, at_address, joins⟩ := carries.serves.join _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, v, later2, is, h⟩ := joins few later1.1 one two h
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 same (by simp)) .nil, .cons (.text is) .nil, later1.trans later2.later, good1.quiet later2, by
      rw [List.singleton_append, pushed_cons]; exact h⟩
'''
Path("sound.lean").write_text(s[:end] + new + s[end:])
put("loaded.lean", ("import texts\n", "import texts\nimport joining\n"),
 ("  refusing : Refusing places\n", "  refusing : Refusing places\n  joining : ∀ place, places.join = some place → ∃ made, places.spelling = some made ∧ Joining functions m made place\n"),
 ("  equal := equal\n", "  equal := equal\n  join place is := let ⟨_, spelled, joining⟩ := half.joining place is; joins half.shaped (half.named.spelling.symm.trans spelled) joining\n"),
 ("  refusing := half.refusing\n", "  refusing := half.refusing\n  joining := half.joining\n"))
