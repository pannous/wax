from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
a="  · simp only [ByteArray.data_append, Array.toList_append, holds, zeros"
assert a in t
t=t.replace(a,"  · change (kept'.BYTES ++ mkZeroBytes (n.toNat * (64 * Ki))).data.toList = _\n"+a.replace("·"," "))
i=t.index(a.replace("·"," ")); rest=t[i:]
rest=rest.replace("  · have : (mkZero","  · change (kept'.BYTES ++ mkZeroBytes (n.toNat * (64 * Ki))).size = _\n    have : (mkZero",1)
p.write_text(t[:i]+rest)
