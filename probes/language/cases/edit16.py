from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
def r(a,b):
    global t
    assert t.count(a)>=1,a
    t=t.replace(a,b)
r("    simp only [ByteArray.size] at count size\n    omega","    have count : kept.BYTES.data.size = world.memory.length := count\n    have size : kept.BYTES.data.size = pages * page := size\n    omega")
r("{ TYPE := { kept'.TYPE with lim :=","{ TYPE := { at_ := .I32, lim :=")
r("place grown, _, ⟨⟨grown,","place grown, UInt32.ofNat (UInt64.ofNat (kept'.BYTES.size / (64 * Ki))).toNat, ⟨⟨grown,")
r(", ?_, word, ?_, bound⟩, seen, answers⟩, one_more h⟩",", ?_, rfl, ?_, bound⟩, seen, answers⟩, one_more h⟩")
r(", Array.extract_size]","]")
r("simp [Inn.toNumtype]","simp")
p.write_text(t)
