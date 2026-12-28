from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
def r(a,b,n=1):
    global t
    assert t.count(a)>=1,a
    t=t.replace(a,b)
r("UInt32.ofNat (number bytes)","UInt32.ofNat (Language.Host.number bytes)")
r("simp only [u32OfBytesLE, number,","simp only [u32OfBytesLE, Language.Host.number,")
r("n = number ((world","n = Language.Host.number ((world")
r("number_bytes four, number, val","number_bytes four, number, val")
r("⟨_, rfl, ⟨_, pages, by simp only [Array.getElem?_modify, there, ite_true, Option.map_some]; rfl, ?_, word, ?_, few⟩, seen, answers⟩",
"⟨_, rfl, ⟨⟨kept.TYPE, ByteArray.copySlice ⟨bytes.toArray⟩ 0 kept.BYTES address (min bytes.length (ByteArray.size ⟨bytes.toArray⟩))⟩, pages, by simp only [Array.getElem?_modify, there, ite_true, Option.map_some], ?_, word, ?_, few⟩, seen, answers⟩")
r("simp [ByteArray.data_copySlice, List.extract_eq_take_drop]","""have fits : address + bytes.length ≤ kept.BYTES.data.size := fits
    simp [ByteArray.copySlice, ByteArray.size, List.extract_eq_take_drop]
    omega""")
r("simp only [ByteArray.size, ByteArray.data_copySlice, Array.size_append, Array.size_extract] at count ⊢\n    simp; omega","simp only [ByteArray.size, ByteArray.copySlice, Array.size_append, Array.size_extract] at count ⊢\n    simp; omega")
p.write_text(t)
