exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("compiled",[
("numbers_all m.cases enum first patterns results = true →\n      Compiled m size gives last labels slots [.fits subject patterns results] [.small 32] (one ++ number_code base first) between","numbers_all m.cases enum lowest patterns results = true →\n      Compiled m size gives last labels slots [.fits subject patterns results] [.small 32] (one ++ number_code base lowest) between"),
("    · next same _ => cases same\n","    · exact absurd ‹pattern :: patterns = []› (by simp)\n"),
])
edit("checks",[
("decide (f.locals = [⟨.numtype (.inn .I32)⟩])","one_int f.locals"),
("/-- The type of the place's check: the struct every list is one of. -/","""/-- One local of an int of 32 bits. -/
def one_int : List local_ → Bool | [⟨.numtype (.inn .I32)⟩] => true | _ => false
theorem one_int_is {locals : List local_} (h : one_int locals = true) : locals = [⟨.numtype (.inn .I32)⟩] := by
  unfold one_int at h; split at h
  · rfl
  · cases h

/-- The type of the place's check: the struct every list is one of. -/"""),
("beq_iff_eq, decide_eq_true_eq] at right\n    obtain ⟨⟨⟨rfl, rfl⟩, locals⟩, same⟩ := right\n","beq_iff_eq] at right\n    obtain ⟨⟨⟨rfl, rfl⟩, locals⟩, same⟩ := right\n    have locals := one_int_is locals\n"),
("  · simp [memoryHeld, listOwned, itemRead, itemsSliced, itemAdded, itemSet] at right\n","  · simp [memoryHeld, listOwned, itemRead, itemsSliced, itemAdded, itemSet] at right\n    split at right <;> cases right\n"),
])
