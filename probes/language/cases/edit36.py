exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("checks",[
("set_option maxHeartbeats 1000000 in\ntheorem reads_narrow_is","theorem reads_narrow_is"),
("theorem reads_one_compiled (own_ih","set_option maxHeartbeats 1000000 in\ntheorem reads_one_compiled (own_ih"),
("""    obtain ⟨used, rfl, compiled⟩ := reads_narrow_is ih h
    cases forms with
    | nil => cases h; exact ⟨first ++ [narrow], by simp, .narrowed first_is⟩
    | cons next forms => exact ⟨""","""    cases forms with
    | nil =>
      simp only [reads_narrow, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨first ++ [narrow], by simp, .narrowed first_is⟩
    | cons next forms =>
      obtain ⟨used, rfl, compiled⟩ := reads_narrow_is ih h
      exact ⟨"""),
])
# memory_held as a helper
edit("checks",[
("import slices\n","import slices\nimport held\n"),
("operation ∈ [itemRead, itemAdded, itemSet, itemsSliced] then","operation ∈ [itemRead, itemAdded, itemSet, itemsSliced, memoryHeld] then"),
("abbrev itemRead : String := \"list_item\"\n","abbrev itemRead : String := \"list_item\"\nabbrev memoryHeld : String := \"memory_held\"\n"),
("    | none => false\n  | _ => false\n\n/-- The locals an inner","    | none => false\n  | [.int] => operation == memoryHeld && signature.gives == .nothing && decide (f.locals = [⟨.numtype (.inn .I32)⟩]) && all_alike held_code f.body\n  | _ => false\n\n/-- The locals an inner"),
("  [itemRead, itemAdded, itemSet, itemsSliced, listOwned].all","  [itemRead, itemAdded, itemSet, itemsSliced, listOwned, memoryHeld].all"),
("key ∈ [itemRead, itemAdded, itemSet, itemsSliced, listOwned], program","key ∈ [itemRead, itemAdded, itemSet, itemsSliced, listOwned, memoryHeld], program"),
("(one : key ∈ [itemRead, itemAdded, itemSet, itemsSliced, listOwned])","(one : key ∈ [itemRead, itemAdded, itemSet, itemsSliced, listOwned, memoryHeld])"),
("operation = itemAdded ∨ operation = itemSet) : heap","operation = itemAdded ∨ operation = itemSet ∨ operation = memoryHeld) : heap"),
("(by rcases one with rfl | rfl | rfl | rfl <;> simp)\n","(by rcases one with rfl | rfl | rfl | rfl | rfl <;> simp)\n"),
("""  split at right <;> try cases right
  next item more is =>
  simp only at is""","""  split at right <;> try cases right
  rotate_left
  · next is =>
    simp only at is size count at_address
    subst is
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at right
    obtain ⟨⟨⟨rfl, rfl⟩, locals⟩, same⟩ := right
    exact held_operates serves.memory at_address found type ⟨count, size⟩ (by rw [code, all_alike_is same, ← locals]) home
  next item more is =>
  simp only at is"""),
("  rcases one with rfl | rfl | rfl | rfl\n  · simp only [show (itemRead","  rcases one with rfl | rfl | rfl | rfl | rfl\n  rotate_right\n  · simp [memoryHeld, listOwned, itemRead, itemsSliced, itemAdded, itemSet] at right\n  · simp only [show (itemRead"),
("rcases one with one | one | one | one <;> simp [one]","rcases one with one | one | one | one | one <;> simp [one]"),
])
