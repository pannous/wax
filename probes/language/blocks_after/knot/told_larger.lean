/- What an environment says of literals, of counts and of the int is as true of a larger world. -/
import tells
import growing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {seen : List Object}

theorem Bounds.larger {larger : World} {roll : List (Nat × Object)} {objects : List Object} {value : Value} (within : world.Within larger) (h : Bounds world roll objects value) : Bounds larger roll objects value :=
  let ⟨address, items, is, there, each⟩ := h
  ⟨address, items, is, there, fun item among => let ⟨bound, function, statements, id, shortcut, is, record, named, a, b, rest⟩ := each item among; ⟨bound, function, statements, id, shortcut, is, record, named, a, within.shortcut b, rest⟩⟩
theorem Numbers.larger {larger : World} {counting : Counting} {roll : List (Nat × Object)} {objects : List Object} {value : Value} (within : world.Within larger) (h : Numbers world counting roll objects value) : Numbers larger counting roll objects value := by
  obtain ⟨address, fields, shortcuts, truth, equality, is, there, a, b, c, d, e, f, g, i, j, ⟨id, levels, block, k, l, m⟩, n⟩ := h
  exact ⟨address, fields, shortcuts, truth, equality, is, there, a, b, c, d, e, f, g.larger within, i, j, ⟨id, levels, block, k, within.block l, m⟩, within.truths n⟩
theorem World.Chooses.larger {larger : World} {no yes : Term} {split : Int} (within : world.Within larger) (h : world.Chooses no yes split) : larger.Chooses no yes split :=
  let ⟨at_no, at_yes, names, type, facts, a, b, known, rest⟩ := h
  ⟨at_no, at_yes, names, type, facts, a, b, within.known known (by nofun), rest⟩
/-- What the environment says is said of the world with one more declaration too. -/
theorem Speaks.with {id : Int} {declared : Declared} {block : Option Block} {roll : List (Nat × Object)} {fields : List (String × Value)} (within : world.Within (world.with id declared block)) (h : Speaks world roll seen fields) : Speaks (world.with id declared block) roll seen fields := by
  obtain ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k⟩ := h
  refine ⟨literals, numbers, quotients, a, b, c, d.imp (fun h => h) ?_, e.imp (fun h => h) fun ⟨counting, known, says⟩ => ⟨counting, known, says.larger within⟩, f, integers, i, j, k⟩
  rintro ⟨address, text, truth, split, yes, no, b, y, n, t, is, there, hb, hy, hn, z, w, ht, of, split_id, levels, hs, chooses⟩
  exact ⟨address, text, truth, split, yes, no, b, y, n, t, is, there, hb, hy, hn, z, w, ht, of.wider within, split_id, levels, hs, chooses.larger within⟩
rests_on Speaks.with
end Language.Kernel
