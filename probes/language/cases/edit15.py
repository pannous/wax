from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
def r(a,b):
    global t
    assert t.count(a)>=1,a
    t=t.replace(a,b)
r("Nat.sub_zero, Array.extract_size]\n  refine","Nat.sub_zero, Array.extract_size]\n    rw [Array.extract_eq_self_of_le (as := bytes.toArray) (by simp)]\n  refine")
r("    change Array.size _ = _\n    rw [all]\n","    refine Eq.trans (b := (ByteArray.data _).size) rfl (all.trans ?_)\n")
r("rw [ibytes_, ibytes_]; simp [wrap__]","rw [ibytes_, ibytes_]\n      simp only [wrap__, Nat.reduceDiv, Nat.reduceSub, Nat.zero_div, ite_true, ite_false, Nat.succ_ne_self, OfNat.ofNat_ne_ofNat, Nat.reducePow, Nat.mod_mod, List.cons.injEq, and_true]\n      apply UInt8.toNat_inj.mp; simp")
r("    simp [Inn.toNumtype, numval.ofBits]","    have small : UInt64.toUInt32 (UInt64.ofNat pages) = UInt32.ofNat pages := by apply UInt32.toNat_inj.mp; simp\n    simp only [Inn.toNumtype, numval.ofBits, small]")
r("  refine ⟨_, _, ⟨⟨_, pages + n.toNat, by rw","""  let grown : meminst := { TYPE := { kept'.TYPE with lim := { kept'.TYPE.lim with min := UInt64.ofNat (pages + n.toNat) } }, BYTES := kept'.BYTES ++ mkZeroBytes (n.toNat * (64 * Ki)) }
  refine ⟨s.MEMS.set! place grown, _, ⟨⟨grown, pages + n.toNat, by rw""")
p.write_text(t)
