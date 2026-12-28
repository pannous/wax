/- What `beta` gives is reached by the calculus's own single steps. -/
import reducing
namespace Language.Kernel
open Language.Forms

/-- One β step at the head: a function applied to an argument is its body with the argument for its variable. -/
inductive Term.Steps : Term → Term → Prop
  | beta (domain body argument : Term) : Steps (.apply (.lambda domain body) argument) (body.placed [argument] 0)
  | head {function after : Term} (argument : Term) : Steps function after → Steps (.apply function argument) (.apply after argument)
/-- Any number of such steps. -/
inductive Term.Reaches : Term → Term → Prop
  | here (term : Term) : Reaches term term
  | step {term next last : Term} : Steps term next → Reaches next last → Reaches term last

theorem Term.Steps.applied {function after : Term} (step : function.Steps after) (given : List Term) : (function.applied given).Steps (after.applied given) := by
  induction given generalizing function after with
  | nil => exact step
  | cons value given ih => exact ih (.head value step)

theorem Term.placed_empty (term : Term) : ∀ depth, term.placed [] depth = term := by
  induction term with
  | bound index => intro depth; simp [Term.placed]
  | _ => intro depth; simp_all [Term.placed]

/-- Arguments placed at once are the first one placed, then the others. -/
theorem Term.placed_cons {value : Term} {values : List Term} (closed : value.loose = 0) (term : Term) : ∀ depth, term.placed (value :: values) depth = (term.placed [value] (depth + values.length)).placed values depth := by
  induction term with
  | bound index =>
    intro depth
    by_cases low : index < depth
    · simp [Term.placed, low, show index < depth + values.length by omega]
    · by_cases mid : index < depth + values.length
      · have at_ : values.length - (index - depth) = values.length - 1 - (index - depth) + 1 := by omega
        simp only [Term.placed, low, mid, ↓reduceIte, List.length_cons, Nat.add_sub_cancel, show index - depth < values.length + 1 by omega, show index - depth < values.length by omega, at_, List.getElem?_cons_succ]
      · by_cases top : index = depth + values.length
        · subst top
          simp only [Term.placed, low, mid, ↓reduceIte, List.length_cons, Nat.add_sub_cancel_left, Nat.sub_self, Nat.lt_succ_self, List.length_nil, Nat.zero_add, Nat.add_sub_cancel, List.getElem?_cons_zero, Option.getD_some, Nat.zero_lt_one]
          rw [Term.placed_none (by omega)]
        · simp [Term.placed, low, mid, show ¬ index - depth < values.length + 1 by omega, show ¬ index - (depth + values.length) < 1 by omega, show ¬ index - 1 < depth by omega, show ¬ index - 1 - depth < values.length by omega]
          omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth; simp [Term.placed, ih depth, jh (depth + 1), Nat.add_right_comm]
  | letIn _ _ _ ih jh kh => intro depth; simp [Term.placed, ih depth, jh depth, kh (depth + 1), Nat.add_right_comm]
  | apply _ _ ih jh => intro depth; simp [Term.placed, ih depth, jh depth]
  | projection _ _ _ ih => intro depth; simp [Term.placed, ih depth]
  | _ => intro depth; rfl

theorem Term.within_placed {values : List Term} {count : Nat} : ∀ {term : Term} {depth : Nat}, count ≤ term.binders → (term.placed values depth).within count = (term.within count).placed values (depth + count) ∧ count ≤ (term.placed values depth).binders := by
  induction count with
  | zero => intro term depth _; exact ⟨by rw [Term.within_none, Term.within_none]; rfl, by omega⟩
  | succ count ih =>
    intro term depth low
    cases term with
    | lambda domain body =>
      obtain ⟨one, two⟩ := ih (term := body) (depth := depth + 1) (by simpa [Term.binders] using low)
      exact ⟨by simpa [Term.placed, Term.within, Nat.add_assoc, Nat.add_comm 1] using one, by simpa [Term.placed, Term.binders] using two⟩
    | _ => simp [Term.binders] at low

theorem Term.reaches_after {given : List Term} (closed : ∀ value ∈ given, value.loose = 0) : ∀ {function : Term} {count : Nat}, count ≤ function.binders → count ≤ given.length →
    (function.applied given).Reaches (((function.within count).placed (given.take count) 0).applied (given.drop count)) := by
  induction given with
  | nil => intro function count _ few; cases (by simpa using few : count = 0); simp only [Term.within_none, List.take_nil, List.drop_nil, Term.placed_empty]; exact .here _
  | cons value given ih =>
    intro function count low few
    cases count with
    | zero => simp only [Term.within_none, List.take_zero, List.drop_zero, Term.placed_empty]; exact .here _
    | succ count =>
      cases function with
      | lambda domain body =>
        have low : count ≤ body.binders := by simpa [Term.binders] using low
        obtain ⟨inner, still⟩ := Term.within_placed (values := [value]) (depth := 0) low
        refine .step ((Term.Steps.beta domain body value).applied given) ?_
        have rest := ih (fun one inside => closed one (.tail _ inside)) still (by simpa using few)
        rw [inner] at rest
        simp only [Term.within, List.take_succ_cons, List.drop_succ_cons]
        rw [Term.placed_cons (closed value (.head _)) (body.within count)]
        rwa [List.length_take, Nat.min_eq_left (by simpa using few)]
      | _ => simp [Term.binders] at low

/-- What `beta` gives is reached from the applied function by single β steps at the head. -/
theorem beta_steps {function : Term} {given : List Term} (closed : ∀ value ∈ given, value.loose = 0) : (function.applied given).Reaches (function.given_all given) :=
  Term.reaches_after closed (by omega) (by omega)
rests_on beta_steps
end Language.Kernel
