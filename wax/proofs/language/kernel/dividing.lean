/- What long division of the library's big sizes (wax/kernel/magnitude.wax) is made of, in the machine's words alone. -/
import product
import sizes
import comparing
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000

/-! ### Its words -/
/-- A quotient of a number that is not negative by any positive one. -/
theorem share_is {a b : Int} (one : 0 ≤ a ∧ a < 2 ^ 61) (two : 0 < b ∧ b ≤ 2 ^ 61) : Gives inWords (key% "÷ (int, int) -> int") [.int a, .int b] (.int (a / b)) := by
  have low := Int.tmod_nonneg b one.1
  have high := Int.tmod_lt_of_pos a two.1
  have a_small : inWord a = true := small
  have b_small : inWord b = true := small
  have r : inWord (a.tmod b) = true := small
  have is : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg one.1
  have least : 0 ≤ a / b := Int.ediv_nonneg one.1 (Int.le_of_lt two.1)
  have most : a / b ≤ a := Int.ediv_le_self b one.1
  have q : inWord (a.tdiv b) = true := by rw [is]; exact small
  have one_small : inWord 1 = true := small
  have more : inWord (a.tdiv b + 1) = true := by rw [is]; exact small
  have less : inWord (a.tdiv b - 1) = true := by rw [is]; exact small
  have := (euclidean_is (kept := a.tdiv b) (at_positive := a.tdiv b - 1) (at_negative := a.tdiv b + 1) r two.1 b_small)
  rw [ite_eq_left low] at this
  rw [← is]
  small_does [↓small_same.calls, show ¬ b = 0 by omega, a_small, b_small, q, Int.natAbs_tmod a b ▸ word_said r, Int.natAbs_tdiv a b ▸ word_said q, ↓(small_sum q one_small more).calls, ↓(small_difference q one_small less).calls, ↓this.calls]
section
variable {a b : Int} {state : State} {post : Post}
theorem share_does (h : 0 ≤ a ∧ a < 2 ^ 61 ∧ 0 < b ∧ b ≤ 2 ^ 61) : Calls inWords (key% "÷ (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a / b))) state := (share_is ⟨h.1, h.2.1⟩ h.2.2).calls _ _
theorem least_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) : Calls inWords (key% "min (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (min a b))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
  omega
/-- The top limb. -/
theorem last_does (limbs : List Nat) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 31) (some_limb : 0 < limbs.length) {address : Nat} (there : state.objects[address]? = some (.list (digits limbs))) :
    Calls inWords (key% "last (list<int>) -> int") [.object address] state post ↔ post (.value (.int (limbs[limbs.length - 1]?.getD 0 : Nat))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [↓limbs_count limbs few, there, ↓limb_does limbs bounded few]
theorem zero_does (limbs : List Nat) (few : limbs.length < 2 ^ 31) {address list : Nat} (record : state.objects[address]? = some (.record "Magnitude" [("limbs", .object list)])) (there : state.objects[list]? = some (.list (digits limbs))) :
    Calls inWords (key% "is_zero (Magnitude) -> bool") [.object address] state post ↔ post (.value (.truth (limbs.length = 0))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [State.part, Object.fields, record]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓limbs_count limbs few, there]
end
/-- A list's limbs, the last first. -/
theorem turned {limbs : List Nat} {address : Nat} {state : State} (there : state.objects[address]? = some (.list (digits limbs))) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 30) :
    Calls inWords (key% "reverse (list<int>) -> list<int>") [.object address] state (New state (Fresh state.objects.length (digits limbs.reverse))) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓limbs_count limbs (Nat.lt_trans few (by decide)), there, ↓range_does]
  refine (range_listed (first := 1) (last := limbs.length) (count := limbs.length) (by simp) (by omega) few (by omega) (by omega)).new ?_
  rintro _ more ⟨places, rfl, _, listed⟩
  limbs_do []
  have opposite (item : Int) (held : item ∈ onward 1 limbs.length) (added : List Object) (now : State) (post : Post) (is : now.objects = (state.objects ++ [.record "Range" [("from", .int 1), ("last", .int limbs.length)]] ++ more) ++ added) :
      Calls inWords (key% "λ (fn λ<list<int>>, int) -> int") [.int item] now post [(variable% "xs" ∈ "reverse (list<int>) -> list<int>", .object address)] ↔ post (.value (.int (limbs.getD (limbs.length - item).toNat 0 : Nat))) now := by
    have within : 1 ≤ item ∧ item ≤ limbs.length := by simp [onward] at held; omega
    have there' : now.objects[address]? = some (.list (digits limbs)) := by rw [is]; exact kept _ (kept _ (kept _ there))
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    limbs_do [↓limbs_count limbs (Nat.lt_trans few (by decide)), there', ↓limb_does limbs bounded (Nat.lt_trans few (by decide))]
    congr 2; omega
  refine (mapped (fun item => (limbs.getD (limbs.length - item).toNat 0 : Nat)) listed (by simp [onward]; omega) (by simp [onward]; intro place _; exact small) opposite).new ?_
  rintro _ rest ⟨out, rfl, after, made⟩
  have is : numbers ((onward 1 limbs.length).map fun item : Int => ((limbs.getD (limbs.length - item).toNat 0 : Nat) : Int)) = digits limbs.reverse := by
    apply List.ext_getElem
    · simp [numbers, onward, digits]
    · intro place one two
      simp [digits] at two
      simp [numbers, onward, digits]
      rw [show ((limbs.length : Int) - (1 + (place : Int))).toNat = limbs.length - 1 - place by omega, List.getElem?_eq_getElem (by omega)]; rfl
  rw [is] at made
  exact ⟨nofun, _, _, rfl, by simp only [List.append_assoc]; rfl, _, rfl, by simp at after; omega, by simpa using made⟩

/-! ### Its numbers -/
theorem Fits.less {n m : Nat} (h : Fits n) (less : m ≤ n) : Fits m := fun k is => h k (Nat.le_trans is less)
theorem fits_limb {n : Nat} (low : n < 1000000000) : Fits n := by
  intro k is
  cases k with
  | zero => omega
  | succ k =>
    have := Nat.pow_le_pow_right (show 0 < 1000000000 by decide) (show 1 ≤ k + 1 by omega)
    omega
/-- A limb guessed from the two top limbs over the divisor's top one is no less than the quotient. -/
theorem guess_enough {ds rs : List Nat} {q : Nat} (some_limb : 0 < ds.length) (top : 0 < ds.getD (ds.length - 1) 0) (few : rs.length ≤ ds.length + 1) (bounded : Bounded rs) (is : q * worth ds ≤ worth rs) :
    q ≤ (rs.getD ds.length 0 * 1000000000 + rs.getD (ds.length - 1) 0) / ds.getD (ds.length - 1) 0 := by
  obtain ⟨n, length⟩ : ∃ n, ds.length = n + 1 := ⟨ds.length - 1, by omega⟩
  rw [length] at top few ⊢
  simp only [Nat.add_sub_cancel] at *
  have split := worth_next ds n
  rw [List.take_of_length_le (by omega)] at split
  have one := worth_next rs n
  have two := worth_next rs (n + 1)
  rw [List.take_of_length_le (by omega)] at two
  have low := worth_below (limbs := rs.take n) (bounded.take n)
  have low : worth (rs.take n) < 1000000000 ^ n := Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by simp; omega))
  rw [Nat.le_div_iff_mul_le top]
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := 1000000000 ^ n)
  generalize ds.getD n 0 = d at *
  generalize rs.getD n 0 = u at *
  generalize rs.getD (n + 1) 0 = v at *
  have : q * (1000000000 ^ n * d) ≤ q * worth ds := Nat.mul_le_mul_left _ (by omega)
  rw [show 1000000000 ^ n * (q * d) = q * (1000000000 ^ n * d) by ac_rfl]
  simp only [Nat.pow_succ, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm v] at *
  omega
/-- One limb of the quotient more. -/
theorem quotient_step {quotient rest left next divisor whole : Nat} (same : quotient * divisor + rest = whole) (one : left = next + 1000000000 * rest) :
    (left / divisor + 1000000000 * quotient) * divisor + left % divisor = next + 1000000000 * whole := by
  have parts := Nat.div_add_mod' left divisor
  rw [← same, Nat.add_mul, Nat.mul_assoc]; omega
/-- Both numbers scaled alike have the quotient they had. -/
theorem quotient_scaled {quotient rest scale x y : Nat} (some_scale : 0 < scale) (same : quotient * (y * scale) + rest = x * scale) (less : rest < y * scale) : quotient = x / y := by
  have some_y : 0 < y := by apply Nat.pos_of_ne_zero; rintro rfl; simp at less
  rw [← Nat.mul_div_mul_right x y some_scale, ← same]
  rw [Nat.mul_comm quotient, Nat.mul_add_div (by omega), Nat.div_eq_of_lt less, Nat.add_zero]
/-- What a round of long division reads: with D the divisor and next + 10^9 * r the rest now, both of them limbs, the guess is a limb that is no less than the quotient's. -/
theorem guessed {ds ls : List Nat} {next r u v w : Nat} (next_low : next < 1000000000) (less : r < worth ds) (is : worth ls = next + 1000000000 * r) (dbounded : Bounded ds) (lbounded : Bounded ls) (ltopped : Topped ls)
    (some_ds : 0 < ds.length) (some_w : 0 < w) (u_low : u < 1000000000) (v_low : v < 1000000000) (w_is : ds[ds.length - 1]? = some w) (u_is : ls[ds.length]?.getD 0 = u) (v_is : ls[ds.length - 1]?.getD 0 = v) :
    ∃ share g : Nat, ((u : Int) * 1000000000 + v) / w = share ∧ share < 2 ^ 61 ∧ min (share : Int) 999999999 = g ∧ g < 1000000000 ∧ worth ls / worth ds ≤ g := by
  have low : worth ls / worth ds < 1000000000 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have few : ls.length ≤ ds.length + 1 := longer (high := 0 :: ds) ltopped (by simpa [Bounded] using dbounded) (by simp only [worth]; omega)
  have enough := guess_enough (q := worth ls / worth ds) some_ds (by simpa [w_is] using some_w) few lbounded (Nat.div_mul_le_self ..)
  simp only [List.getD_eq_getElem?_getD, w_is, u_is, v_is, Option.getD_some] at enough
  have cast : ((u : Int) * 1000000000 + v) / w = ((u * 1000000000 + v) / w : Nat) := by simp
  have most := Nat.div_le_self (u * 1000000000 + v) w
  rw [cast]
  generalize (u * 1000000000 + v) / w = share at *
  exact ⟨share, min share 999999999, rfl, by omega, by omega, by omega, by omega⟩
end Language.Kernel.Runtime
