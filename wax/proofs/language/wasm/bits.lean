import forms
import words
namespace Language.Words
open Language.Forms (bitsAnd bitsOr bitsXor)

/-! ### Bit by bit -/

/-- A word as an int: a negative one counts down from -1 by its other bits. -/
theorem whole_of (a : Word) : a.toInt = if a.msb then .negSucc (~~~a).toNat else .ofNat a.toNat := by
  rw [BitVec.toInt_eq_msb_cond]
  split
  · have := a.isLt
    rw [BitVec.toNat_not, Int.negSucc_eq]; omega
  · rfl
/-- Two words' bits combined are the ints' bits combined, however far a sign goes on. -/
theorem and_exact (a b : Word) : (a &&& b).toInt = bitsAnd a.toInt b.toInt := by
  rw [whole_of, whole_of a, whole_of b, BitVec.msb_and]
  cases a.msb <;> cases b.msb <;> simp only [bitsAnd, Bool.and_true, Bool.and_false, if_true, if_false, Bool.false_eq_true, Int.ofNat_eq_natCast, ← BitVec.toNat_and, ← BitVec.toNat_xor, ← BitVec.toNat_or, Int.natCast_inj, Int.negSucc.injEq] <;>
    congr 1 <;> ext i <;> simp <;> cases a[i] <;> cases b[i] <;> rfl
theorem or_exact (a b : Word) : (a ||| b).toInt = bitsOr a.toInt b.toInt := by
  rw [whole_of, whole_of a, whole_of b, BitVec.msb_or]
  cases a.msb <;> cases b.msb <;> simp only [bitsOr, Bool.or_true, Bool.or_false, if_true, if_false, Bool.false_eq_true, Int.ofNat_eq_natCast, ← BitVec.toNat_and, ← BitVec.toNat_xor, ← BitVec.toNat_or, Int.natCast_inj, Int.negSucc.injEq] <;>
    congr 1 <;> ext i <;> simp <;> cases a[i] <;> cases b[i] <;> rfl
theorem xor_exact (a b : Word) : (a ^^^ b).toInt = bitsXor a.toInt b.toInt := by
  rw [whole_of, whole_of a, whole_of b, BitVec.msb_xor]
  cases a.msb <;> cases b.msb <;> simp only [bitsXor, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, Int.ofNat_eq_natCast, ← BitVec.toNat_and, ← BitVec.toNat_xor, ← BitVec.toNat_or, Int.natCast_inj, Int.negSucc.injEq] <;>
    congr 1 <;> ext i <;> simp <;> cases a[i] <;> cases b[i] <;> rfl

/-- A small int's two highest bits are one, so its bits combined with another's give a small int. -/
theorem small_bits (a : Word) : Small a.toInt ↔ a.getLsbD 63 = a.getLsbD 62 := by
  have := doubled_negative a
  rw [← Classical.not_not (a := Small a.toInt), ← this, doubled, BitVec.msb_eq_getLsbD_last]
  simp
theorem and_small {a b : Word} (one : Small a.toInt) (two : Small b.toInt) : Small (a &&& b).toInt := by
  rw [small_bits] at *; simp only [BitVec.getLsbD_and, one, two]
theorem or_small {a b : Word} (one : Small a.toInt) (two : Small b.toInt) : Small (a ||| b).toInt := by
  rw [small_bits] at *; simp only [BitVec.getLsbD_or, one, two]
theorem xor_small {a b : Word} (one : Small a.toInt) (two : Small b.toInt) : Small (a ^^^ b).toInt := by
  rw [small_bits] at *; simp only [BitVec.getLsbD_xor, one, two]
/-- A word shifted to the right is the int shifted, and small where it was. -/
theorem right_exact (a : Word) (n : Nat) : (a.sshiftRight n).toInt = a.toInt >>> n := BitVec.toInt_sshiftRight
theorem right_small {a : Word} (n : Nat) (one : Small a.toInt) : Small (a.sshiftRight n).toInt := by
  rw [right_exact, Int.shiftRight_eq_div_pow]
  have more : (0 : Int) < ((2 ^ n : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos n
  unfold Small at *
  generalize ((2 ^ n : Nat) : Int) = most at *
  exact ⟨(Int.le_ediv_iff_mul_le more).mpr (by omega), (Int.ediv_lt_iff_lt_mul more).mpr (by omega)⟩
/-- A word shifted to the left is the int shifted where shifting it back gives the word. -/
theorem left_exact {a : Word} {n : Nat} (less : n < 64) (back : (a <<< n).sshiftRight n = a) : (a <<< n).toInt = a.toInt * 2 ^ n := by
  have divided : ((2 ^ n : Nat) : Int) ∣ (a <<< n).toInt := by
    have whole : ((2 ^ n : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_of_lt less)
    have low : ((2 ^ n : Nat) : Int) ∣ ((a <<< n).toNat : Int) := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact_mod_cast (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.le_of_lt less))).mpr (Nat.dvd_mul_left ..)
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · exact low
    · exact Int.dvd_sub low whole
  have is := congrArg BitVec.toInt back
  rw [right_exact, Int.shiftRight_eq_div_pow] at is
  rw [← is, show (2 : Int) ^ n = ((2 ^ n : Nat) : Int) by simp, Int.ediv_mul_cancel divided]
rests_on left_exact
rests_on right_exact
rests_on right_small
rests_on and_exact
rests_on or_exact
rests_on xor_exact
rests_on and_small
end Language.Words
