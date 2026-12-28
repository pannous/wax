t=open('rows.lean').read()
def rep(a,b):
    global t
    assert t.count(a)==1,(t.count(a),a[:80]); t=t.replace(a,b)
rep("(or_test :: (reversible_test l r o ++ [or_test])))","(or_test :: (result_test o ++ (or_test :: (reversible_test l r o ++ [or_test])))))")
i=t.index("  | shift_left =>\n    refine"); j=t.index("  | product =>\n    refine")
t=t[:i]+"""  | shift_left =>
    generalize wide : WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32 = w
    refine go (int64 w) (fun rest => by rw [← wide]; rfl)
      ⟨WasmIntOps.ior (N := 32) (WasmIntOps.ior (N := 32) (WasmIntOps.ior (N := 32) (operands_word u v) (count_word v)) (result_word w)) (reversible_word u v w), fun h => ?_, fun out _ hl hr ho => ?_⟩
    · obtain ⟨p, back⟩ := (either_fails _ _).mp h
      obtain ⟨p, small⟩ := (either_fails _ _).mp p
      obtain ⟨p, q⟩ := (either_fails _ _).mp p
      obtain ⟨p, p'⟩ := operands_pass.mp p
      obtain ⟨less, count⟩ := count_passes q (value_v p')
      have is := machine_left u v less
      rw [wide] at is
      refine heap.small_whole ready (result_passes.mp small) ?_
      have back := reversible_passes less back
      rw [is] at back ⊢
      rw [left_exact less back, value_u p, count, Language.Forms.shifted_left]
    · rw [Row.test, ite_eq_right (by simp [Row.compares, Row.keeps]), ite_eq_right nofun, ite_eq_right nofun, ite_eq_left rfl, List.append_assoc, straight_operands hl hr, List.append_assoc, straight_count hr]
      show straight out (_ :: stack) ((result_test o ++ (or_test :: (reversible_test l r o ++ [or_test]))) ++ []) = _
      rw [List.append_assoc, straight_result ho]
      show straight out (_ :: stack) ((reversible_test l r o ++ [or_test]) ++ []) = _
      rw [List.append_assoc, straight_reversible hl hr ho]; rfl
"""+t[j:]
rep("variable {heap : Heap functions}\n","""/-- The machine's shifts by a count in its reach. -/
theorem machine_count {v : u64} (less : v.toBitVec.toNat < 64) : (v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64).toBitVec.toNat = v.toBitVec.toNat := by
  have : v.toBitVec.toNat.toUInt32.toNat = v.toBitVec.toNat := by simp [Nat.toUInt32]; omega
  rw [this]; simp [Nat.toUInt64]; omega
theorem machine_left (u v : u64) (less : v.toBitVec.toNat < 64) : (WasmIntOps.ishl (N := 64) u v.toBitVec.toNat.toUInt32).toBitVec = u.toBitVec <<< v.toBitVec.toNat := by
  show (u <<< (v.toBitVec.toNat.toUInt32.toNat.toUInt64 % 64)).toBitVec = _
  rw [UInt64.toBitVec_shiftLeft]
  sorry
theorem machine_right (u v : u64) (less : v.toBitVec.toNat < 64) : (WasmIntOps.ishr_s (N := 64) u v.toBitVec.toNat.toUInt32).toBitVec = u.toBitVec.sshiftRight v.toBitVec.toNat := by
  sorry
theorem count_passes {v : u64} (h : count_word v = 0) (is : v.toBitVec.toInt = b) : v.toBitVec.toNat < 64 ∧ b = v.toBitVec.toNat := by
  have less : v.toBitVec.toNat < 64 := by
    unfold count_word boolToU32 at h
    by_cases big : v ≥ 64
    · simp [big] at h
    · have := UInt64.not_le.mp big
      simpa [UInt64.lt_iff_toNat_lt] using this
  refine ⟨less, ?_⟩
  rw [← is, BitVec.toInt_eq_toNat_of_lt (by omega)]
theorem reversible_passes {u v w : u64} (less : v.toBitVec.toNat < 64) (h : reversible_word u v w = 0) : w.toBitVec.sshiftRight v.toBitVec.toNat = u.toBitVec := by
  rw [← machine_right w v less]
  unfold reversible_word boolToU32 at h
  split at h
  · cases h
  · next same => rw [Bool.not_eq_true, bne_eq_false_iff_eq] at same; rw [same]

variable {heap : Heap functions}
""")
open('rows.lean','w').write(t)
f=open('forms.lean').read()
a="def shifted (a n : Int) : Int := if n < 0 then a >>> (-n).toNat else a * 2 ^ n.toNat\n"
assert f.count(a)==1
f=f.replace(a,a+"""theorem shifted_left (a : Int) (n : Nat) : shifted a n = a * 2 ^ n := by simp [shifted, Int.not_lt.mpr (Int.natCast_nonneg n)]
theorem shifted_right (a : Int) (n : Nat) : shifted a (-n) = a >>> n := by
  cases n with
  | zero => simp [shifted]
  | succ n => rw [shifted, if_pos (by omega)]; simp
""")
open('forms.lean','w').write(f)
