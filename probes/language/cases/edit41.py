exec(open("../edit5.py").read().split('edit("calls"')[0])
mine="""      next inner =>
      split at h <;> try cases h
      next all =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, tail, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih inner
      rw [after_code_is tail]
      exact ⟨first ++ number_code _ _, by simp [number_code], .numbering first_is all⟩
"""
bullet="      rotate_left\n      · "+mine.lstrip().replace("\n      ","\n        ")
edit("checks",[
(mine,""),
("      next inner =>\n      split at h <;> try cases h\n      next is =>\n      split at h <;> try cases h\n      split at h <;> try cases h\n      next read =>\n      dsimp only at h\n      generalize",bullet+"      next inner =>\n      split at h <;> try cases h\n      next is =>\n      split at h <;> try cases h\n      split at h <;> try cases h\n      next read =>\n      dsimp only at h\n      generalize"),
])
line="theorem less32 (a b : u32) : binopTyped (.inn .I32) (.int .SUB) (.I32 a) (.I32 b) = [.I32 (a - b)] := rfl\n"
edit("held",[(line,"")])
edit("helpers",[("theorem doubled32",line+"theorem doubled32")])
edit("sound",[("      have there0 : (.val (number (.I32 made.tag)) :: vs.map .val).toArray[(0 : u32).toNat]? = some (.val (number (.I32 made.tag))) := rfl\n",""),("there, below32, less,","there, less32, less,")])
