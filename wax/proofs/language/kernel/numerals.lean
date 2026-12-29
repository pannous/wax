/- What decimal digits spell, and the text they are. -/
import forms
namespace Language.Kernel.Runtime
open Language.Forms
/-- The number that digits spell, the highest first. -/
def spelled (ds : List Nat) : Nat := ds.foldl (fun number digit => number * 10 + digit) 0
def Decimal (ds : List Nat) : Prop := ∀ digit ∈ ds, digit < 10
/-- The text of these digits. -/
def numeral (ds : List Nat) : String := String.ofList (ds.map Nat.digitChar)
theorem spelled_more {ds : List Nat} {digit : Nat} : spelled (ds ++ [digit]) = spelled ds * 10 + digit := by simp [spelled]
theorem spelled_from (ds : List Nat) (n : Nat) : ds.foldl (fun number digit => number * 10 + digit) n = n * 10 ^ ds.length + spelled ds := by
  induction ds generalizing n with
  | nil => simp [spelled]
  | cons digit ds ih => rw [spelled, List.foldl_cons, List.foldl_cons, ih, ih (0 * 10 + digit), List.length_cons, Nat.pow_succ]; grind
theorem spelled_append {front back : List Nat} : spelled (front ++ back) = spelled front * 10 ^ back.length + spelled back := by
  rw [spelled, List.foldl_append, spelled_from]; rfl
theorem spelled_below {ds : List Nat} (decimal : Decimal ds) : spelled ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [spelled]
  | cons digit ds ih =>
    have low := decimal digit (by simp)
    have rest := ih fun d is => decimal d (by simp [is])
    have := spelled_append (front := [digit]) (back := ds)
    rw [List.singleton_append] at this
    rw [this, show spelled [digit] = digit by simp [spelled], List.length_cons, Nat.pow_succ]
    have : digit * 10 ^ ds.length ≤ 9 * 10 ^ ds.length := Nat.mul_le_mul_right _ (by omega)
    omega
theorem digit_bytes : ∀ digit < 10, [Nat.digitChar digit].utf8Encode.toList = [UInt8.ofNat (48 + digit)] ∧ (Nat.digitChar digit).utf8Size = 1 := by decide +kernel
theorem bytes_from (bytes : ByteArray) (i : Nat) (before : List UInt8) : ByteArray.toList.loop bytes i before = before.reverse ++ bytes.data.toList.drop i := by
  induction i, before using ByteArray.toList.loop.induct bytes with
  | case1 i before less ih =>
    have inside : i < bytes.data.toList.length := less
    unfold ByteArray.toList.loop; rw [ite_eq_left less, ih, List.drop_eq_getElem_cons inside]
    simp [ByteArray.get!, getElem!_pos bytes.data i less]
  | case2 i before more =>
    unfold ByteArray.toList.loop; rw [ite_eq_right more, List.drop_eq_nil_of_le (Nat.not_lt.mp more)]; simp
theorem bytes_are (bytes : ByteArray) : bytes.toList = bytes.data.toList := by unfold ByteArray.toList; simp [bytes_from]
/-- Each digit is one byte. -/
theorem numeral_bytes {ds : List Nat} (decimal : Decimal ds) : (numeral ds).toUTF8.toList = ds.map fun digit => UInt8.ofNat (48 + digit) := by
  show (String.ofList _).toByteArray.toList = _
  rw [String.toByteArray_ofList]
  induction ds with
  | nil => decide +kernel
  | cons digit ds ih =>
    have joined (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by simp [bytes_are]
    rw [List.map_cons, List.utf8Encode_cons, joined, (digit_bytes digit (decimal digit (by simp))).1, ih fun d is => decimal d (by simp [is])]; rfl
theorem numeral_size {ds : List Nat} (decimal : Decimal ds) : (numeral ds).toUTF8.size = ds.length := by
  have := congrArg List.length (numeral_bytes decimal)
  rw [bytes_are, List.length_map] at this
  exact this
theorem filling_numeral {ds : List Nat} (decimal : Decimal ds) (n : Nat) (within : n ≤ ds.length) :
    filling n (ds.map Nat.digitChar) = some ((ds.take n).map Nat.digitChar, (ds.drop n).map Nat.digitChar) := by
  induction ds generalizing n with
  | nil => obtain rfl : n = 0 := by simpa using within
           rfl
  | cons digit ds ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have one := (digit_bytes digit (decimal digit (by simp))).2
      simp only [List.map_cons, filling, one, show 1 ≤ n + 1 by omega, ite_true, Nat.add_sub_cancel]
      rw [ih (fun d is => decimal d (by simp [is])) n (by simpa using within)]; rfl
/-- A part of a numeral is the numeral of its digits there. -/
theorem viewed_numeral {ds : List Nat} (decimal : Decimal ds) {start stop : Nat} (order : start ≤ stop) (within : stop ≤ ds.length) :
    viewed (numeral ds) start stop = some (numeral ((ds.take stop).drop start)) := by
  unfold viewed numeral
  rw [ite_eq_left ⟨by omega, by omega⟩, String.toList_ofList, show (start : Int).toNat = start by omega, filling_numeral decimal start (by omega), Option.bind_some]
  show Option.map _ (filling _ _) = _
  rw [show ((stop : Int) - start).toNat = stop - start by omega,
    filling_numeral (fun d is => decimal d (List.mem_of_mem_drop is)) _ (by simp; omega)]
  simp [List.drop_take]
/-- A number's digits. -/
def decimals (n : Nat) : List Nat := if n < 10 then [n] else decimals (n / 10) ++ [n % 10]
theorem decimals_decimal (n : Nat) : Decimal (decimals n) := by
  induction n using decimals.induct with
  | case1 n low => unfold decimals; simp [low, Decimal]
  | case2 n high ih => unfold decimals; rw [ite_eq_right high]; intro d is; rcases List.mem_append.mp is with is | is; exact ih d is; simp at is; omega
theorem decimals_spell (n : Nat) : spelled (decimals n) = n := by
  induction n using decimals.induct with
  | case1 n low => unfold decimals; simp [low, spelled]
  | case2 n high ih => unfold decimals; rw [ite_eq_right high, spelled_more, ih]; omega
theorem decimals_some (n : Nat) : decimals n ≠ [] := by unfold decimals; split <;> simp
theorem decimals_length {n k : Nat} (positive : 0 < k) (low : n < 10 ^ k) : (decimals n).length ≤ k := by
  induction n using decimals.induct generalizing k with
  | case1 n small => unfold decimals; rw [ite_eq_left small]; exact positive
  | case2 n high ih =>
    unfold decimals; rw [ite_eq_right high]
    obtain _ | _ | k := k
    · omega
    · omega
    · have := ih (k := k + 1) (by omega) (by rw [Nat.pow_succ] at low; omega)
      simp; omega
theorem numeral_is (n : Nat) : toString n = numeral (decimals n) := by
  show Nat.repr n = _
  unfold numeral Nat.repr
  congr 1
  induction n using decimals.induct with
  | case1 n low => unfold decimals; rw [ite_eq_left low, Nat.toDigits_of_lt_base low]; rfl
  | case2 n high ih => unfold decimals; rw [ite_eq_right high, List.map_append, ← ih, Nat.toDigits_of_base_le (by decide) (by omega)]; rfl
end Language.Kernel.Runtime
