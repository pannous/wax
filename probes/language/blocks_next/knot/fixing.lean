/-!
# The equations that fix a shortcut fix it on every two counts

A shortcut computes `add(2, 3)` at once. The kernel binds one to a function only beside theorems about that function
(`shortcut_statements` in `wax/kernel/numbers.wax`). Here: whatever the number type, its zero, its successor and the
truths are, a function for which those equations hold gives, on the counts `a` and `b`, what the shortcut gives.
A count is its number of successors of zero, as a literal is.
-/

namespace Language.Kernel.Fixing

section
variable {Number Truth Whole : Type u} (zero : Number) (next : Number → Number) (yes no : Truth)

/-- the number a literal stands for -/
def counted : Nat → Number
  | 0 => zero
  | n + 1 => next (counted n)
local notation "⌜" n "⌝" => counted zero next n

theorem add_fixed {add : Number → Number → Number} (none : ∀ m, add m zero = m) (one : ∀ m k, add m (next k) = next (add m k)) (a b : Nat) : add ⌜a⌝ ⌜b⌝ = ⌜a + b⌝ := by
  induction b with
  | zero => exact none _
  | succ b before => exact (one ..).trans (congrArg next before)

theorem subtract_fixed {subtract : Number → Number → Number} (none : ∀ m, subtract m zero = m) (low : ∀ k, subtract zero k = zero) (both : ∀ m k, subtract (next m) (next k) = subtract m k) :
    ∀ a b : Nat, subtract ⌜a⌝ ⌜b⌝ = ⌜a - b⌝
  | a, 0 => none _
  | 0, b + 1 => (low _).trans (by rw [Nat.zero_sub]; rfl)
  | a + 1, b + 1 => (both ..).trans ((subtract_fixed none low both a b).trans (by rw [Nat.add_sub_add_right]))

theorem multiply_fixed {add multiply : Number → Number → Number} (adds : ∀ a b : Nat, add ⌜a⌝ ⌜b⌝ = ⌜a + b⌝) (none : ∀ m, multiply m zero = zero) (one : ∀ m k, multiply m (next k) = add (multiply m k) m) (a b : Nat) :
    multiply ⌜a⌝ ⌜b⌝ = ⌜a * b⌝ := by
  induction b with
  | zero => exact none _
  | succ b before => exact (one ..).trans (by rw [before, adds, Nat.mul_succ])

theorem power_fixed {multiply power : Number → Number → Number} (multiplies : ∀ a b : Nat, multiply ⌜a⌝ ⌜b⌝ = ⌜a * b⌝) (none : ∀ m, power m zero = next zero) (one : ∀ m k, power m (next k) = multiply (power m k) m) (a b : Nat) :
    power ⌜a⌝ ⌜b⌝ = ⌜a ^ b⌝ := by
  induction b with
  | zero => exact none _
  | succ b before => exact (one ..).trans (by rw [before, multiplies, Nat.pow_succ])

theorem equal_fixed {equal : Number → Number → Truth} (none : equal zero zero = yes) (more : ∀ m, equal (next m) zero = no) (less : ∀ k, equal zero (next k) = no) (both : ∀ m k, equal (next m) (next k) = equal m k) :
    ∀ a b : Nat, equal ⌜a⌝ ⌜b⌝ = if a = b then yes else no
  | 0, 0 => none
  | a + 1, 0 => more _
  | 0, b + 1 => less _
  | a + 1, b + 1 => (both ..).trans ((equal_fixed none more less both a b).trans (by simp only [Nat.add_right_cancel_iff]))

theorem at_most_fixed {within : Number → Number → Truth} (low : ∀ k, within zero k = yes) (more : ∀ m, within (next m) zero = no) (both : ∀ m k, within (next m) (next k) = within m k) :
    ∀ a b : Nat, within ⌜a⌝ ⌜b⌝ = if a ≤ b then yes else no
  | 0, b => (low _).trans (ite_eq_left (Nat.zero_le b)).symm
  | a + 1, 0 => (more _).trans (ite_eq_right (Nat.not_succ_le_zero a)).symm
  | a + 1, b + 1 => (both ..).trans ((at_most_fixed low more both a b).trans (by simp only [Nat.add_le_add_iff_right]))

/-- `divide` and `rest` by their recursion equations: where the rest's successor reaches the divisor, the rest is zero again and the quotient one more. `split` is a truth's choice of a value. -/
theorem divide_fixed {equal : Number → Number → Truth} {divide rest : Number → Number → Number} {split : Truth → Number → Number → Number} (equals : ∀ a b : Nat, equal ⌜a⌝ ⌜b⌝ = if a = b then yes else no)
    (splits_yes : ∀ x y, split yes x y = x) (splits_no : ∀ x y, split no x y = y)
    (none : ∀ k, divide zero k = zero) (one : ∀ m k, divide (next m) k = split (equal (next (rest m k)) k) (next (divide m k)) (divide m k))
    (none' : ∀ k, rest zero k = zero) (one' : ∀ m k, rest (next m) k = split (equal (next (rest m k)) k) zero (next (rest m k))) (a b : Nat) :
    divide ⌜a⌝ ⌜b⌝ = ⌜a / b⌝ ∧ rest ⌜a⌝ ⌜b⌝ = ⌜a % b⌝ := by
  induction a with
  | zero => exact ⟨(none _).trans (by rw [Nat.zero_div]; rfl), (none' _).trans (by rw [Nat.zero_mod]; rfl)⟩
  | succ a before =>
    have reach : equal (next (rest ⌜a⌝ ⌜b⌝)) ⌜b⌝ = if a % b + 1 = b then yes else no := by rw [before.2]; exact equals (a % b + 1) b
    refine ⟨(one ..).trans ?_, (one' ..).trans ?_⟩ <;> rw [reach]
    · by_cases full : a % b + 1 = b
      · rw [ite_eq_left full, splits_yes, before.1]
        have : (a + 1) / b = a / b + 1 := by
          have whole := Nat.div_add_mod a b
          have all : a + 1 = b * (a / b + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [all, Nat.mul_div_cancel_left _ (by omega)]
        rw [this]; rfl
      · rw [ite_eq_right full, splits_no, before.1]
        have : (a + 1) / b = a / b := by
          rcases Nat.eq_zero_or_pos b with none | some_
          · subst none; simp
          · have low := Nat.mod_lt a some_
            have whole := Nat.div_add_mod a b
            exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.mul_comm, Nat.one_mul]; omega)
        rw [this]
    · by_cases full : a % b + 1 = b
      · rw [ite_eq_left full, splits_yes]
        have : (a + 1) % b = 0 := by
          have whole := Nat.div_add_mod a b
          exact Nat.mod_eq_zero_of_dvd ⟨a / b + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
        rw [this]; rfl
      · rw [ite_eq_right full, splits_no, before.2]
        have : (a + 1) % b = a % b + 1 := by
          rcases Nat.eq_zero_or_pos b with none | some_
          · subst none; simp
          · have low := Nat.mod_lt a some_
            have whole := Nat.div_add_mod a b
            have : a + 1 = b * (a / b) + (a % b + 1) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [this]; rfl

theorem difference_fixed {difference : Number → Number → Whole} {natural negative : Number → Whole} (none : difference zero zero = natural zero) (more : ∀ m, difference (next m) zero = natural (next m))
    (less : ∀ k, difference zero (next k) = negative k) (both : ∀ m k, difference (next m) (next k) = difference m k) :
    ∀ a b : Nat, difference ⌜a⌝ ⌜b⌝ = if b ≤ a then natural ⌜a - b⌝ else negative ⌜b - a - 1⌝
  | 0, 0 => none
  | a + 1, 0 => (more _).trans (ite_eq_left (Nat.zero_le _)).symm
  | 0, b + 1 => (less _).trans (ite_eq_right (Nat.not_succ_le_zero b)).symm
  | a + 1, b + 1 => (both ..).trans ((difference_fixed none more less both a b).trans (by simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]))
end
end Language.Kernel.Fixing
