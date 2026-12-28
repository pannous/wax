text=open('bits.lean').read()
start=text.index("  unfold Small at *\n  constructor\n  · exact (Int.le_ediv"); end=text.index("/-- A word shifted to the left is the int")
text=text[:start]+"""  unfold Small at *
  generalize ((2 ^ n : Nat) : Int) = most at *
  exact ⟨(Int.le_ediv_iff_mul_le more).mpr (by omega), (Int.ediv_lt_iff_lt_mul more).mpr (by omega)⟩
"""+text[end:]
open('bits.lean','w').write(text)
