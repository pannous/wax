exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
s=open('sound.lean').read()
a=s.index("    · next same => cases same; split at h <;> try cases h\n      next known =>")
b=s.index("theorem row_means")
new='''    · next same =>
      cases same
      split at h
      · next known =>
        obtain ⟨_, name, defined⟩ := carries.constant _ _ known
        exact Language.Forms.Ends.call (values := []) .nil defined rfl (ih h _) (by simp [Language.Forms.called])
      · cases h
    · next same =>
      cases same
      split at h
      · next known one other =>
        split at h
        · next row is =>
          split at h
          · next gives =>
            split at h
            · next asked =>
              cases h
              obtain ⟨name, parameters, apart, count, defined⟩ := carries.operator _ _ known
              refine word_ends defined apart count (.prim (.cons (ih one state) (.cons (ih other state) .nil)) ?_ (by simp))
              have means := row_operates is asked.1 state
              rw [gives] at means
              rw [Program.operate, outgrown_is is, means]
              simp [Nat.not_le.mpr asked.2]
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
'''
s=s[:a]+new+s[b:]
s=s.replace("theorem row_means (right","theorem row_means {row : Row} (right")
s=s.replace("(ih low ready good body).then id fun {_ s1","(ih (stack := []) low ready good body).then id fun {_ s1")
s=s.replace("(outcome := .raised (.text _)) give1 rfl (by simp))","(outcome := .raised (.text _)) give1 (by simp [Program.operate, State.outgrown, State.operate, Language.Forms.operation]) (by simp))")
assert s.count("(Language.Forms.counted_up at_)")==2
s=s.replace("(Language.Forms.counted_up at_)","(Language.Forms.counted_up at_ (by omega))")
open('sound.lean','w').write(s)
