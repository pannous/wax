/- The guards of the int rows as wasm's own operations compute them are the guards of words.lean. -/
import straight
import words
namespace Language.Wasm
open _root_.Wasm Language.Words

theorem signed_int (a : u64) : int64_signed a = a.toBitVec.toInt := by
  simp only [int64_signed, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  split <;> split <;> omega

theorem false_word (b : Bool) : boolToU32 b = 0 ↔ b = false := by cases b <;> simp [boolToU32]

/-- A word flipped by itself doubled, and by its sign, in wasm's operations. -/
def doubled64 (a : u64) : u64 := a ^^^ (a <<< 1)
def signed64 (a : u64) : u64 := a ^^^ (WasmIntOps.ishr_s (N := 64) a 63)

theorem doubled_word (a : u64) : (doubled64 a).toBitVec = doubled a.toBitVec := by
  simp [doubled64, doubled, UInt64.toBitVec_shiftLeft]

theorem sign_shift (a : u64) : (WasmIntOps.ishr_s (N := 64) a 63 : u64).toBitVec = a.toBitVec.sshiftRight' 63#64 := by
  show (if a &&& 0x8000000000000000 == 0 then a >>> 63 else if (63 : u64) == 0 then a else (a >>> 63) ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - 63))).toBitVec = a.toBitVec.sshiftRight 63
  have top : (a &&& 0x8000000000000000 == 0) = !a.toBitVec.msb := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Bool.not_eq_true', ← UInt64.toBitVec_inj, UInt64.toBitVec_and]
    rw [show (0x8000000000000000 : UInt64).toBitVec = BitVec.twoPow 64 63 by rfl, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
    cases h : a.toBitVec.getLsbD 63 <;> simp
  have moved : (a >>> 63).toBitVec = a.toBitVec >>> 63 := by rw [UInt64.toBitVec_shiftRight]; rfl
  have ones : ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - 63)).toBitVec = BitVec.allOnes 64 <<< 1 := by decide
  rw [top]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have inside : (!decide (64 ≤ i)) = true := by simp; omega
  rw [BitVec.getLsbD_sshiftRight, inside, Bool.true_and]
  cases sign : a.toBitVec.msb
  · show (a >>> 63).toBitVec.getLsbD i = _
    rw [moved, BitVec.getLsbD_ushiftRight]
    split
    · rfl
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  · show ((a >>> 63) ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< (64 - 63))).toBitVec.getLsbD i = _
    rw [UInt64.toBitVec_or, moved, ones, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    split
    · cases (show i = 0 by omega); simp
    · rw [BitVec.getLsbD_allOnes]; simp [hi, show ¬ i < 1 by omega, show i - 1 < 64 by omega]

theorem signed_word (a : u64) : (signed64 a).toBitVec = signed a.toBitVec := by
  simp [signed64, signed, sign_shift]

/-- A guard on several words joined falls through where each one's does, and one word's where it is a small int. -/
abbrev passes (a : u64) : Prop := (WasmIntOps.ilt_s (N := 64) a 0 : u32) = 0
theorem passes_sign (a : u64) : passes a ↔ a.toBitVec.msb = false := by
  rw [passes, show (WasmIntOps.ilt_s (N := 64) a 0 : u32) = boolToU32 (decide (int64_signed a < int64_signed 0)) from rfl, false_word, signed_int, signed_int, ← negative]
  rfl
theorem passes_or (a b : u64) : passes (a ||| b) ↔ passes a ∧ passes b := by
  simp only [passes_sign, UInt64.toBitVec_or, BitVec.msb_or, Bool.or_eq_false_iff]
theorem passes_small (a : u64) : passes (doubled64 a) ↔ Small a.toBitVec.toInt := by
  rw [passes_sign, doubled_word, ← negative, small_one]
/-- The factors' guard holds where both lie below 2^30 in size. -/
theorem factors_pass (a b : Word) (one : -2 ^ 30 ≤ a.toInt ∧ a.toInt < 2 ^ 30) (two : -2 ^ 30 ≤ b.toInt ∧ b.toInt < 2 ^ 30) : factorLimit.sle (signed a ||| signed b) = false := by
  have la : (signed a).toNat < 2 ^ 30 := by rw [signed_value]; split <;> omega
  have lb : (signed b).toNat < 2 ^ 30 := by rw [signed_value]; split <;> omega
  have joined : (signed a ||| signed b).toNat < 2 ^ 30 := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow la lb
  unfold factorLimit
  simp only [BitVec.sle, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
  have limit : (0x7fffffff#64).toNat = 0x7fffffff := rfl
  rw [ite_eq_left (by omega), limit]; split <;> omega
/-- The guard of a product falls through where the factors' own holds. -/
theorem factors_word (a b : u64) : (WasmIntOps.ige_s (N := 64) (signed64 a ||| signed64 b) 0x7fffffff : u32) = 0 ↔ factorLimit.sle (signed a.toBitVec ||| signed b.toBitVec) = false := by
  rw [show (WasmIntOps.ige_s (N := 64) (signed64 a ||| signed64 b) 0x7fffffff : u32) = boolToU32 (decide (int64_signed (signed64 a ||| signed64 b) ≥ int64_signed 0x7fffffff)) from rfl,
    false_word, signed_int, signed_int, ← signed_word, ← signed_word, ← UInt64.toBitVec_or]
  rfl

/-- The word of a whole number that fits one. -/
theorem word_of_int (fits : -2 ^ 63 ≤ n ∧ n < 2 ^ 63) : (int64_of_int n).toBitVec.toInt = n := by
  simp only [int64_of_int, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec]
  split <;> simp only [UInt64.toNat_ofNat'] <;> split <;> omega
/-- The machine's quotient and remainder: none for a divisor of 0, and none for the lowest word's quotient by -1. -/
theorem quotient_word {u v : u64} (some_divisor : v.toBitVec.toInt ≠ 0) (range : -2 ^ 63 < u.toBitVec.toInt) :
    ∃ w, binopTyped (.inn .I64) (.int (.DIV .S)) (.I64 u) (.I64 v) = [.I64 w] ∧ w.toBitVec.toInt = u.toBitVec.toInt.tdiv v.toBitVec.toInt := by
  have high := @BitVec.toInt_lt 64 u.toBitVec
  have size := Int.natAbs_tdiv_le_natAbs u.toBitVec.toInt v.toBitVec.toInt
  refine ⟨int64_of_int (u.toBitVec.toInt.tdiv v.toBitVec.toInt), ?_, word_of_int (by omega)⟩
  have not_top : u.toBitVec.toInt.tdiv v.toBitVec.toInt ≠ 9223372036854775808 := by omega
  simp [binopTyped, ibinop_i64, WasmIntOps.idiv_s, signed_int, some_divisor, not_top]
theorem remainder_word {u v : u64} (some_divisor : v.toBitVec.toInt ≠ 0) :
    ∃ w, binopTyped (.inn .I64) (.int (.REM .S)) (.I64 u) (.I64 v) = [.I64 w] ∧ w.toBitVec.toInt = u.toBitVec.toInt.tmod v.toBitVec.toInt := by
  have high := @BitVec.toInt_lt 64 v.toBitVec
  have low := @BitVec.le_toInt 64 v.toBitVec
  have size : (u.toBitVec.toInt.tmod v.toBitVec.toInt).natAbs < v.toBitVec.toInt.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  refine ⟨int64_of_int (u.toBitVec.toInt.tmod v.toBitVec.toInt), ?_, word_of_int (by omega)⟩
  simp [binopTyped, ibinop_i64, WasmIntOps.irem_s, signed_int, some_divisor]
theorem by_zero {operation : ibinop} {u v : u64} (is : v.toBitVec.toInt = 0) (divides : operation = .DIV .S ∨ operation = .REM .S) : binopTyped (.inn .I64) (.int operation) (.I64 u) (.I64 v) = [] := by
  rcases divides with rfl | rfl <;> simp [binopTyped, ibinop_i64, WasmIntOps.idiv_s, WasmIntOps.irem_s, signed_int, is]
end Language.Wasm
