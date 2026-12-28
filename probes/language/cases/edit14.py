from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
def r(a,b):
    global t
    assert t.count(a)>=1,a
    t=t.replace(a,b)
r("  · rw [spliced, ← holds] at *\n    simp [Array.toList_extract, List.extract_eq_take_drop]","""  · rw [spliced, ← holds]
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (l := List.drop _ _) (by rw [List.length_drop]; exact Nat.le_refl _)]""")
r("""    simp only [ByteArray.size, Array.size_append, Array.size_extract, List.size_toArray] at count size all ⊢
    rw [all]; omega""","""    simp only [Array.size_append, Array.size_extract, List.size_toArray] at all
    change Array.size _ = _
    rw [all]
    simp only [ByteArray.size] at count size
    omega""")
r("    simp [ByteArray.copySlice, ByteArray.size]\n  refine","    simp only [ByteArray.copySlice, ByteArray.size, List.size_toArray, Nat.min_self, Nat.zero_add, Nat.sub_zero, Array.extract_size]\n  refine")
r("addrtype.toNumtype","Inn.toNumtype")
p.write_text(t)
