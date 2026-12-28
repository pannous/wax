#!/usr/bin/env python3
"""The joining function read from a module, and of the loaded module of terms."""
from pathlib import Path

def put(name, *pairs):
    p = Path(name); t = p.read_text()
    for old, new, times in pairs:
        assert t.count(old) == times, (name, t.count(old), old[:70])
        t = t.replace(old, new)
    p.write_text(t)

put("decoded.lean",
 ('(names.lookup "equal(text, text) → bool").map UInt32.ofNat, ', '(names.lookup "equal(text, text) → bool").map UInt32.ofNat, (names.lookup "joined(text, text) → text").map UInt32.ofNat, ', 1),
 ("toExpr places.equal, ", "toExpr places.equal, toExpr places.join, ", 1),
 ("          equal := places.equal.filter fun x => !runtime || runs.contains x }", "          equal := places.equal.filter fun x => !runtime || runs.contains x\n          join := places.join.filter fun x => !runtime || runs.contains x }", 1))
put("beginning.lean",
 ("/-- The two halves of the loaded module, whichever", '''/-- The function that joins two texts, and the one it copies their bytes with. -/
noncomputable def joiner : funcidx := module.program.places.join.getD 0
noncomputable def joining : func := (terms.whole.funcs[joiner.toNat - 2]?).getD ⟨0, [], []⟩
noncomputable def copier : funcidx := (joining.body.findSome? fun | .CALL x => some x | _ => none).getD 0
noncomputable def copying : func := (terms.whole.funcs[copier.toNat - 2]?).getD ⟨0, [], []⟩
noncomputable abbrev spelled : Listing := module.program.places.spelling.getD ⟨0, 0⟩
theorem joins : Layout.Joining (left one other).1.FUNCS (left one other).2 spelled joiner :=
  ⟨sumSlow, copier, copySlow, copyOwned,
   coded_from (left_is one other) types_written (place := joining.typeidx_) (declared := joining.locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := copying.typeidx_) (declared := copying.locals) (of_decide_eq_true (by computed)) (by computed) (by computed)⟩
rests_on joins
theorem program_joined : Layout.Joined (left one other).1.FUNCS (left one other).2 module.program.places :=
  fun _ is => ⟨spelled, by rfl, Option.some.inj (is.symm.trans (by rfl : module.program.places.join = some joiner)) ▸ joins one other⟩
/-- The two halves of the loaded module, whichever''', 1),
 ("terms_refusing.1", "terms_refusing.1 (program_joined one other)", 1), ("terms_refusing.2", "terms_refusing.2 (fun _ is => by cases is)", 1))
