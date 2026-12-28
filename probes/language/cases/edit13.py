from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
def r(a,b):
    global t
    assert t.count(a)>=1,a
    t=t.replace(a,b)
r("import calls\nimport straight\n","import arrays\n")
i=t.index("  · rw [← holds] at fits ⊢\n"); j=t.index("theorem word_there")
t=t[:i]+"""  · rw [spliced, ← holds] at *
    simp [Array.toList_extract, List.extract_eq_take_drop]
  · have all := congrArg Array.size spliced
    simp only [ByteArray.size, Array.size_append, Array.size_extract, List.size_toArray] at count size all ⊢
    rw [all]; omega

"""+t[j:]
r("  refine ⟨_, rfl, ⟨⟨kept.TYPE,","""  have spliced : (ByteArray.copySlice ⟨bytes.toArray⟩ 0 kept.BYTES address (min bytes.length (ByteArray.size ⟨bytes.toArray⟩))).data = kept.BYTES.data.extract 0 address ++ bytes.toArray ++ kept.BYTES.data.extract (address + bytes.length) kept.BYTES.data.size := by
    simp [ByteArray.copySlice, ByteArray.size]
  refine ⟨_, rfl, ⟨⟨kept.TYPE,""")
r("⟨⟨_, pages + n.toNat, by simp [Array.set!_eq_setIfInBounds, inside]; rfl,","⟨⟨_, pages + n.toNat, by rw [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_self_of_lt inside,")
p.write_text(t)
