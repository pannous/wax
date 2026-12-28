/- The whole numbers of wax's kernel (wax/kernel/numbers.wax, defined by it over its counts) are Lean's: each row it
   computes laws with gives what Lean's Int gives. -/
namespace Wax

theorem add_is : ∀ a b : Nat, «·add» a b = a + b
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (add_is a b)

theorem predecessor_is : ∀ a : Nat, «·predecessor» a = a - 1
  | 0 => rfl
  | _ + 1 => rfl

theorem subtract_is : ∀ a b : Nat, «·subtract» a b = a - b
  | _, 0 => rfl
  | a, b + 1 => by
    show «·predecessor» («·subtract» a b) = _
    rw [subtract_is a b, predecessor_is]; rfl

theorem multiply_is : ∀ a b : Nat, «·multiply» a b = a * b
  | _, 0 => rfl
  | a, b + 1 => by
    show «·add» («·multiply» a b) a = _
    rw [multiply_is a b, add_is]; rfl

/-- wax's yes and no as Lean's. -/
def truth : «bool» → Bool
  | .«yes» => true
  | .«no» => false

theorem truth_one {a b : «bool»} (h : truth a = truth b) : a = b := by cases a <;> cases b <;> simp_all [truth]

theorem equals_is : ∀ a b : Nat, truth («·equals» a b) = decide (a = b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    show truth («·equals» a b) = _
    rw [equals_is a b]; simp

theorem remainder_is : ∀ a b : Nat, «·remainder» a b = a % b
  | 0, b => (Nat.zero_mod b).symm
  | a + 1, b => by
    show «bool».rec (motive := fun _ => Nat) (Nat.succ («·remainder» a b)) Nat.zero («·equals» (Nat.succ («·remainder» a b)) b) = _
    have e := equals_is (Nat.succ («·remainder» a b)) b
    rw [remainder_is a b] at e ⊢
    cases h : «·equals» (Nat.succ (a % b)) b <;> rw [h] at e <;> simp [truth] at e
    · show a % b + 1 = _
      rw [Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod a b).symm]
      by_cases z : b = 0
      · subst z; simp
      · exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt a (Nat.pos_of_ne_zero z); omega)).symm
    · show 0 = _
      rw [Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod a b).symm, e, Nat.mod_self]

theorem divide_is : ∀ a b : Nat, «·divide» a b = a / b
  | 0, b => (Nat.zero_div b).symm
  | a + 1, b => by
    show «bool».rec (motive := fun _ => Nat) («·divide» a b) (Nat.succ («·divide» a b)) («·equals» (Nat.succ («·remainder» a b)) b) = _
    have e := equals_is (Nat.succ («·remainder» a b)) b
    rw [remainder_is a b] at e ⊢; rw [divide_is a b, Nat.succ_div]
    cases h : «·equals» (Nat.succ (a % b)) b <;> rw [h] at e <;> simp [truth] at e
    · have : ¬ b ∣ a + 1 := by
        intro d; have m := Nat.mod_eq_zero_of_dvd d
        rw [Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod a b).symm] at m
        by_cases z : b = 0
        · subst z; simp at m
        · rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt a (Nat.pos_of_ne_zero z); omega)] at m; omega
      simp [this]
    · have : b ∣ a + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod a b).symm, e, Nat.mod_self]
      simp [this]

/-- wax's int as Lean's, and back. -/
def whole : «int» → Int
  | .«natural» n => (n : Int)
  | .«negative» n => Int.negSucc n
def ofWhole : Int → «int»
  | .ofNat n => .«natural» n
  | .negSucc n => .«negative» n

@[simp] theorem whole_ofWhole (n : Int) : whole (ofWhole n) = n := by cases n <;> rfl
@[simp] theorem ofWhole_whole (n : «int») : ofWhole (whole n) = n := by cases n <;> rfl

theorem minus_is (a : «int») : whole («·minus» a) = -whole a := by
  cases a with
  | «natural» n => cases n <;> rfl
  | «negative» n => rfl

theorem counts_subtracted_is (a b : Nat) : whole («·counts_subtracted» a b) = (a : Int) - b := by
  show whole (Nat.rec (motive := fun _ => «int») (.«natural» («·subtract» a b)) (fun n _ => .«negative» n) («·subtract» b a)) = _
  rw [subtract_is, subtract_is]
  cases h : b - a with
  | zero => show ((a - b : Nat) : Int) = _; omega
  | succ n => show Int.negSucc n = _; omega

theorem sum_is (a b : «int») : whole («·sum» a b) = whole a + whole b := by
  cases a <;> cases b
  · show ((«·add» _ _ : Nat) : Int) = _; rw [add_is]; rfl
  · show whole («·counts_subtracted» _ _) = _; rw [counts_subtracted_is]; simp only [whole]; omega
  · show whole («·counts_subtracted» _ _) = _; rw [counts_subtracted_is]; simp only [whole]; omega
  · show Int.negSucc («·add» _ _ + 1) = _; rw [add_is]; simp only [whole]; omega

theorem subtracted_is (a b : «int») : whole («·subtracted» a b) = whole a - whole b := by
  show whole («·sum» a («·minus» b)) = _; rw [sum_is, minus_is]; omega

theorem turned (n : Nat) : whole (Nat.rec (motive := fun _ => «int») (.«natural» Nat.zero) (fun m _ => .«negative» m) n) = -(n : Int) := by
  cases n <;> rfl

theorem times_is (a b : «int») : whole («·times» a b) = whole a * whole b := by
  cases a with
  | «natural» m => cases b with
    | «natural» n => show ((«·multiply» m n : Nat) : Int) = _; rw [multiply_is]; exact Int.natCast_mul m n
    | «negative» n =>
      refine (turned («·multiply» m (n + 1))).trans ?_
      rw [multiply_is, Int.natCast_mul]; show _ = (m : Int) * Int.negSucc n; rw [Int.negSucc_eq, Int.mul_neg]; rfl
  | «negative» m => cases b with
    | «natural» n =>
      refine (turned («·multiply» (m + 1) n)).trans ?_
      rw [multiply_is, Int.natCast_mul]; show _ = Int.negSucc m * (n : Int); rw [Int.negSucc_eq, Int.neg_mul]; rfl
    | «negative» n =>
      show ((«·multiply» (m + 1) (n + 1) : Nat) : Int) = Int.negSucc m * Int.negSucc n
      rw [multiply_is, Int.natCast_mul, Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl

theorem not_above_is (a b : «int») : truth («·not_above» a b) = decide (whole a ≤ whole b) := by
  have d := subtracted_is b a
  show truth («int».rec (motive := fun _ => «bool») (fun _ => .«yes») (fun _ => .«no») («·subtracted» b a)) = _
  cases h : «·subtracted» b a with
  | «natural» n =>
    rw [h] at d; change (n : Int) = _ at d
    symm; show decide _ = true; rw [decide_eq_true_iff]; omega
  | «negative» n =>
    rw [h] at d; change Int.negSucc n = _ at d
    symm; show decide _ = false; rw [decide_eq_false_iff_not]; omega

theorem below_is (a b : «int») : truth («·below» a b) = decide (whole a < whole b) := by
  show truth («·not_above» («·sum» a (.«natural» 1)) b) = _
  rw [not_above_is, sum_is, show whole (.«natural» 1) = 1 from rfl, decide_eq_decide]; omega

theorem equal_is (a b : «int») : truth («·equal_integers» a b) = decide (whole a = whole b) := by
  show truth («·equals» («·add» («·ups» a) («·downs» b)) («·add» («·ups» b) («·downs» a))) = _
  rw [equals_is, add_is, add_is]
  have split (n : «int») : whole n = («·ups» n : Int) - («·downs» n : Int) := by
    cases n
    · show (_ : Int) = (_ : Int) - ((0 : Nat) : Int); simp [whole, «·ups»]
    · show Int.negSucc _ = ((0 : Nat) : Int) - ((_ + 1 : Nat) : Int); omega
  rw [split a, split b]; simp only [decide_eq_decide]; omega

theorem quotient_is (a b : «int») : whole («·truncated_quotient» a b) = (whole a).tdiv (whole b) := by
  cases a with
  | «natural» m => cases b with
    | «natural» n => show ((«·divide» m n : Nat) : Int) = _; rw [divide_is]; rfl
    | «negative» n => show whole («·minus» (.«natural» («·divide» m (n + 1)))) = _; rw [minus_is, divide_is]; rfl
  | «negative» m => cases b with
    | «natural» n => show whole («·minus» (.«natural» («·divide» (m + 1) n))) = _; rw [minus_is, divide_is]; rfl
    | «negative» n => show ((«·divide» (m + 1) (n + 1) : Nat) : Int) = _; rw [divide_is]; rfl

theorem remainders_is (a b : «int») : whole («·truncated_remainder» a b) = (whole a).tmod (whole b) := by
  cases a with
  | «natural» m => cases b with
    | «natural» n => show ((«·remainder» m n : Nat) : Int) = _; rw [remainder_is]; rfl
    | «negative» n => show ((«·remainder» m (n + 1) : Nat) : Int) = _; rw [remainder_is]; rfl
  | «negative» m => cases b with
    | «natural» n => show whole («·minus» (.«natural» («·remainder» (m + 1) n))) = _; rw [minus_is, remainder_is]; rfl
    | «negative» n => show whole («·minus» (.«natural» («·remainder» (m + 1) (n + 1)))) = _; rw [minus_is, remainder_is]; rfl

end Wax
