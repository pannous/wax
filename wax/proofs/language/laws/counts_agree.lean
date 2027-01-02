/-! ### The count words are Lean's own

A second kernel of Lean's computes these words on numerals by itself (wax/prove/lean_terms.wax LEAN_COMPUTED). What it computes is what wax's definitions
above, as `wax verify --lean` writes them, give of every two counts: also of a division by 0 and of a difference below it. -/
namespace Wax
noncomputable def truth : «bool» → Bool := fun b => «bool».rec false true b
theorem add_is (a b : Nat) : «·add» a b = a + b := by
  induction b with
  | zero => rfl
  | succ b is => exact congrArg Nat.succ is
theorem predecessor_is (a : Nat) : «·predecessor» a = a - 1 := by cases a <;> rfl
theorem subtract_is (a b : Nat) : «·subtract» a b = a - b := by
  induction b with
  | zero => rfl
  | succ b is => exact (congrArg «·predecessor» is).trans (predecessor_is _)
theorem multiply_is (a b : Nat) : «·multiply» a b = a * b := by
  induction b with
  | zero => rfl
  | succ b is => exact (add_is _ _).trans (congrArg (· + a) is)
theorem power_is (a b : Nat) : «·power» a b = a ^ b := by
  induction b with
  | zero => rfl
  | succ b is => exact (multiply_is _ _).trans (congrArg (· * a) is)
theorem equals_is (a b : Nat) : truth («·equals» a b) = Nat.beq a b := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a is => cases b with | zero => rfl | succ b => exact is b
theorem at_most_is (a b : Nat) : truth («·at_most» a b) = Nat.ble a b := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a is => cases b with | zero => rfl | succ b => exact is b
theorem chosen {α : Type} (b : «bool») (no yes : α) : «bool».rec (motive := fun _ => α) no yes b = if truth b = true then yes else no := by cases b <;> rfl
theorem step (a b : Nat) : «·remainder» a b = a % b ∧ «·divide» a b = a / b := by
  induction a with
  | zero => exact ⟨(Nat.zero_mod b).symm, (Nat.zero_div b).symm⟩
  | succ a is =>
    have left : «·remainder» (a + 1) b = if truth («·equals» («·remainder» a b + 1) b) = true then 0 else «·remainder» a b + 1 := chosen _ _ _
    have right : «·divide» (a + 1) b = if truth («·equals» («·remainder» a b + 1) b) = true then «·divide» a b + 1 else «·divide» a b := chosen _ _ _
    have same : truth («·equals» («·remainder» a b + 1) b) = true ↔ a % b + 1 = b := by rw [equals_is, is.1]; exact Nat.beq_eq ▸ Iff.rfl
    rw [left, right, is.1, is.2] at *
    simp only [same]
    have whole := Nat.div_add_mod a b
    rcases Nat.eq_zero_or_pos b with rfl | some_
    · simp
    have less := Nat.mod_lt a some_
    split
    · next one =>
      have at_ : a + 1 = b * (a / b + 1) := by rw [Nat.mul_add]; omega
      exact ⟨by rw [at_, Nat.mul_mod_right], by rw [at_, Nat.mul_div_cancel_left _ some_]⟩
    · next one =>
      have at_ : a + 1 = a % b + 1 + b * (a / b) := by omega
      have low : a % b + 1 < b := by omega
      exact ⟨by rw [at_, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low], by rw [at_, Nat.add_mul_div_left _ _ some_, Nat.div_eq_of_lt low, Nat.zero_add]⟩
theorem remainder_is (a b : Nat) : «·remainder» a b = a % b := (step a b).1
theorem divide_is (a b : Nat) : «·divide» a b = a / b := (step a b).2
end Wax
