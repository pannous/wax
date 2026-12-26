/- A whole number in a machine word: the guards of the int rows as the emitted code computes them (wax/core/emit/primitives.wax
   not_small, large_factors), and what the machine's instruction gives where they hold. -/
namespace Language.Words

abbrev Word := BitVec 64

/-- An int that runs as its own word (wax/kernel/magnitude.wax SMALL_LIMIT). -/
def Small (value : Int) : Prop := -2^62 ≤ value ∧ value < 2^62

/-- A word flipped by itself doubled: negative where its top two bits differ. -/
def doubled (a : Word) : Word := a ^^^ (a <<< (1 : Word))
/-- A word flipped by its sign: a negative one's bits are flipped. -/
def signed (a : Word) : Word := a ^^^ a.sshiftRight' 63#64

/-- The most a factor's flipped bits may be for the product to be small (FACTOR_LIMIT). -/
def factorLimit : Word := 0x7fffffff#64

theorem doubled_negative (a : Word) : (doubled a).msb = true ↔ ¬ Small a.toInt := by
  have shifted : (a <<< (1 : Word)).msb = a.getLsbD 62 := by
    rw [BitVec.msb_eq_getLsbD_last]; simp
  have bit : a.getLsbD 62 = decide (2^62 ≤ a.toNat % 2^63) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; congr 1; simp only [eq_iff_iff]; omega
  have sign : a.msb = decide (2^63 ≤ a.toNat) := by rw [BitVec.msb_eq_decide]
  have bound := a.isLt
  unfold doubled Small
  rw [BitVec.msb_xor, shifted, bit, sign, BitVec.toInt_eq_toNat_cond]
  by_cases h : 2^63 ≤ a.toNat <;> by_cases g : 2^62 ≤ a.toNat % 2^63 <;> simp only [h, g, decide_true, decide_false] <;> simp <;> split <;> omega

theorem negative (a : Word) : a.slt 0 = a.msb := by
  simp [BitVec.slt_zero_eq_msb]

/-- One operand's guard holds where it is a small int. -/
theorem small_one (a : Word) : (doubled a).slt 0 = false ↔ Small a.toInt := by
  rw [negative, ← Bool.not_eq_true, doubled_negative, Classical.not_not]

/-- Two operands' guard holds where both are small ints. -/
theorem small_two (a b : Word) : (doubled a ||| doubled b).slt 0 = false ↔ Small a.toInt ∧ Small b.toInt := by
  rw [negative, BitVec.msb_or, Bool.or_eq_false_iff, ← negative, ← negative, small_one, small_one]

theorem signed_value (a : Word) : (signed a).toNat = if a.toInt < 0 then (-a.toInt - 1).toNat else a.toInt.toNat := by
  have bound := a.isLt
  have flipped : signed a = if a.msb then ~~~a else a := by
    have kept : signed a = a ^^^ a.sshiftRight 63 := rfl
    rw [kept]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have top : a.getLsbD 63 = a.msb := by rw [BitVec.msb_eq_getLsbD_last]
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_sshiftRight]
    have out : (!decide (64 ≤ i)) = true := by simp; omega
    have filled : (if 63 + i < 64 then a.getLsbD (63 + i) else a.msb) = a.msb := by
      split
      · next h => rw [show 63 + i = 63 by omega, top]
      · rfl
    rw [out, filled]
    cases h : a.msb <;> simp [hi]
  rw [flipped, BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide]
  by_cases h : 2^63 ≤ a.toNat
  · simp only [show (2^(64-1) ≤ a.toNat) by omega, decide_true, ite_true, BitVec.toNat_not]; split <;> split <;> omega
  · simp only [show ¬ (2^(64-1) ≤ a.toNat) by omega, decide_false]; split <;> split <;> simp_all <;> omega

/-- The factors' guard holds only where both lie below 2^31 in size. -/
theorem factors_size (a b : Word) (h : factorLimit.sle (signed a ||| signed b) = false) :
    (-2^31 < a.toInt ∧ a.toInt < 2^31) ∧ (-2^31 < b.toInt ∧ b.toInt < 2^31) := by
  have ha := signed_value a; have hb := signed_value b
  have sa := BitVec.toInt_lt (x := a); have ta := BitVec.le_toInt (x := a)
  have sb := BitVec.toInt_lt (x := b); have tb := BitVec.le_toInt (x := b)
  have la : (signed a).toNat < 2^63 := by rw [ha]; split <;> omega
  have lb : (signed b).toNat < 2^63 := by rw [hb]; split <;> omega
  have joined : (signed a ||| signed b).toNat < 2^63 := by
    rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow la lb
  have low : (signed a ||| signed b).toNat < 0x7fffffff := by
    unfold factorLimit at h
    simp only [BitVec.sle, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond] at h
    split at h <;> split at h <;> simp at * <;> omega
  rw [BitVec.toNat_or] at low
  have pa : (signed a).toNat ≤ (signed a).toNat ||| (signed b).toNat := @Nat.left_le_or (signed a).toNat (signed b).toNat
  have pb : (signed b).toNat ≤ (signed a).toNat ||| (signed b).toNat := @Nat.right_le_or (signed a).toNat (signed b).toNat
  replace pa := Nat.lt_of_le_of_lt pa low; replace pb := Nat.lt_of_le_of_lt pb low
  rw [ha] at pa; rw [hb] at pb
  constructor <;> constructor <;> (split at pa <;> split at pb <;> omega)

/-! ### What the machine computes where the guards hold -/

/-- A word whose value fits is that value: reading a result back as a whole number loses nothing. -/
theorem fits {value : Int} (low : -2^63 ≤ value) (high : value < 2^63) : value.bmod (2^64) = value :=
  Int.bmod_eq_of_le (by omega) (by omega)

theorem sum_exact {a b : Word} (ha : Small a.toInt) (hb : Small b.toInt) : (a + b).toInt = a.toInt + b.toInt := by
  unfold Small at *; rw [BitVec.toInt_add]; exact fits (by omega) (by omega)

theorem difference_exact {a b : Word} (ha : Small a.toInt) (hb : Small b.toInt) : (a - b).toInt = a.toInt - b.toInt := by
  unfold Small at *; rw [BitVec.toInt_sub]; exact fits (by omega) (by omega)

/-- Where the factors' guard holds the machine's product is the product, and a small int, so no word that stands for
    another number: with the limit one higher -2^31 passes, whose square 2^62 is no small int. -/
theorem product_exact {a b : Word} (h : factorLimit.sle (signed a ||| signed b) = false) :
    (a * b).toInt = a.toInt * b.toInt ∧ Small (a.toInt * b.toInt) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := factors_size a b h
  have size : (a.toInt * b.toInt).natAbs ≤ (2^31 - 1) * (2^31 - 1) := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have small : Small (a.toInt * b.toInt) := by unfold Small; omega
  refine ⟨?_, small⟩
  unfold Small at small
  rw [BitVec.toInt_mul]; exact fits (by omega) (by omega)

/-- A quotient toward zero; -2^62 by -1 leaves the small ints, which the result's guard sees. -/
theorem quotient_exact {a b : Word} (ha : Small a.toInt) : (a.sdiv b).toInt = a.toInt.tdiv b.toInt := by
  unfold Small at ha
  have size : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self ..
  rw [BitVec.toInt_sdiv]; exact fits (by omega) (by omega)

theorem remainder_exact (a b : Word) : (a.srem b).toInt = a.toInt.tmod b.toInt := BitVec.toInt_srem a b

theorem below_exact (a b : Word) : a.slt b = decide (a.toInt < b.toInt) := rfl
theorem at_most_exact (a b : Word) : a.sle b = decide (a.toInt ≤ b.toInt) := rfl

rests_on factors_size
rests_on sum_exact
rests_on difference_exact
rests_on product_exact
rests_on quotient_exact
rests_on remainder_exact
rests_on below_exact
rests_on at_most_exact
end Language.Words
