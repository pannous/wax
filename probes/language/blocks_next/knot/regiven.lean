/- A term closed over variables and given those variables again is the term itself; and what fits with values put in its loose variables fits as it was. -/
import enclosing
import blocks
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types types' : List Term} {s : Site}

/-- The term starts with so many binders of a function type. -/
def Term.Binders : Nat → Term → Prop
  | count + 1, .pi _ body => body.Binders count
  | 0, _ => True
  | _, _ => False
theorem Term.Binders.enclosed {id : Int} : ∀ {count : Nat} {term : Term} {depth : Nat}, term.Binders count → (term.enclosed id false depth).Binders count ∧ (term.enclosed id false depth).under count = (term.under count).enclosed id false (depth + count)
  | 0, term, depth, _ => ⟨by cases h : term.enclosed id false depth <;> trivial, by rw [Term.under_none, Term.under_none]; rfl⟩
  | count + 1, .pi domain body, depth, h => by
    have ⟨binders, is⟩ := Term.Binders.enclosed (id := id) (depth := depth + 1) (show body.Binders count from h)
    exact ⟨binders, by simp only [Term.enclosed, Term.under]; rw [is]; congr 1; omega⟩
/-- What stands under the binders of a term closed over these variables, and how many of them are loose there. -/
theorem Term.over_under : ∀ (entered : List (Int × Term)) {body : Term}, body.loose = 0 → (Term.over false entered body).Binders entered.length ∧ ((Term.over false entered body).under entered.length).loose ≤ entered.length ∧
    ((Term.over false entered body).under entered.length).placed (entered.map fun one => .free one.1) 0 = body
  | [], body, whole => ⟨by cases body <;> trivial, by rw [show Term.over false [] body = body from rfl, List.length_nil, Term.under_none]; omega, by
      rw [show Term.over false [] body = body from rfl, List.length_nil, Term.under_none]; exact Term.placed_none (by omega)⟩
  | (id, domain) :: rest, body, whole => by
    obtain ⟨binders, low, is⟩ := Term.over_under rest whole
    have ⟨binders', under_⟩ := Term.Binders.enclosed (id := id) (depth := 0) binders
    have closes (term : Term) : ∀ depth, term.loose ≤ rest.length + depth → (term.enclosed id false (rest.length + depth)).loose ≤ rest.length + depth + 1 ∧
        (term.enclosed id false (rest.length + depth)).placed (.free id :: rest.map fun one => .free one.1) depth = term.placed (rest.map fun one => .free one.1) depth := by
      induction term with
      | free held =>
        intro depth _
        by_cases same : held = id
        · subst same; simp [Term.enclosed, Term.placed, Term.loose]
        · simp [Term.enclosed, Term.placed, Term.loose, same]
      | bound index =>
        intro depth low
        simp only [Term.loose] at low
        refine ⟨by simp only [Term.enclosed, Term.loose]; omega, ?_⟩
        simp only [Term.enclosed, Term.placed, List.length_cons, List.length_map]
        by_cases inner : index < depth
        · simp [inner]
        · have one : index - depth < rest.length + 1 := by omega
          have other : index - depth < rest.length := by omega
          have at_ : rest.length + 1 - 1 - (index - depth) = (rest.length - 1 - (index - depth)) + 1 := by omega
          simp only [inner, one, other, at_, ↓reduceIte, List.getElem?_cons_succ]
      | apply _ _ ih jh => intro depth low; simp only [Term.loose] at low; have := ih depth (by omega); have := jh depth (by omega); simp only [Term.enclosed, Term.placed, Term.loose]; grind
      | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose] at low; have := ih depth (by omega); have := jh (depth + 1) (by omega); simp only [Term.enclosed, Term.placed, Term.loose]; grind
      | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose] at low; have := ih depth (by omega); have := jh depth (by omega); have := kh (depth + 1) (by omega); simp only [Term.enclosed, Term.placed, Term.loose]; grind
      | projection _ _ _ ih => intro depth low; simp only [Term.loose] at low; have := ih depth (by omega); simp only [Term.enclosed, Term.placed, Term.loose]; grind
      | _ => intro depth _; simp [Term.enclosed, Term.placed, Term.loose]
    have close := closes ((Term.over false rest body).under rest.length) 0 (by omega)
    simp only [Term.over, List.length_cons, List.map_cons, Bool.false_eq_true, ↓reduceIte]
    refine ⟨binders', ?_, ?_⟩
    · simp only [Term.under]; rw [under_, Nat.zero_add]; exact close.1
    · simp only [Term.under]; rw [under_, Nat.zero_add]; exact close.2.trans is
rests_on Term.over_under
/-- A case closed over the block's types and given their variables is the case. -/
theorem WrittenBlock.given_over {block : WrittenBlock} {entered : List (Int × Term)} {case : Term} (long : entered.length = block.types.length) (whole : case.loose = 0) : block.given (Term.over false entered case) (entered.map fun one => .free one.1) = case := by
  unfold WrittenBlock.given; rw [← long]; exact (Term.over_under entered whole).2.2
/-- What fits with values for its outermost loose variables fits with those variables loose. -/
theorem Fit.unplaced_all {values : List Term} {term : Term} : ∀ {depth}, Fit world types depth (term.placed values depth) → Fit world types (depth + values.length) term := by
  induction term with
  | bound index =>
    intro depth fits
    show index < depth + values.length
    simp only [Term.placed] at fits
    split at fits
    · omega
    · split at fits
      · omega
      · have : index - values.length < depth := fits
        omega
  | apply _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | lambda _ _ ih jh | pi _ _ ih jh => exact fun {depth} h => ⟨ih h.1, by rw [show depth + values.length + 1 = depth + 1 + values.length by omega]; exact jh h.2⟩
  | letIn _ _ _ ih jh kh => exact fun {depth} h => ⟨ih h.1, jh h.2.1, by rw [show depth + values.length + 1 = depth + 1 + values.length by omega]; exact kh h.2.2⟩
  | projection _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => exact fun h => h
rests_on Fit.unplaced_all
end Language.Kernel
