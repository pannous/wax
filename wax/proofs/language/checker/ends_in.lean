/- What a function type ends in once all its binders are gone into, and that nothing given for its first binders makes the count of the others another where it ends in none of them. -/
import leveled
import opened
import rules
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {term : Term} {values : List Term} {key : Int}

/-- The binders a type begins with. -/
def Term.spans : Term → Nat
  | .pi _ body => body.spans + 1
  | _ => 0
theorem spans_placed (flat : ∀ value ∈ values, value.spans = 0) : ∀ {term : Term} {depth : Nat}, (term.placed values depth).spans = term.spans := by
  intro term
  induction term with
  | bound index =>
    intro depth
    simp only [Term.placed]
    split
    · rfl
    · split
      · rw [List.getElem?_eq_getElem (by omega)]; exact flat _ (List.getElem_mem _)
      · rfl
  | pi _ _ _ jh => intro depth; simp only [Term.placed, Term.spans, jh]
  | _ => intro depth; rfl
theorem spans_read {key : Int} : (term.read key).spans = term.spans := spans_placed (by simp [Term.spans])
theorem spans_under {count : Nat} : (term.under count).spans = term.spans - count := by
  induction count generalizing term with
  | zero => cases term <;> rfl
  | succ count ih =>
    cases term with
    | pi _ body => rw [Term.under, ih, Term.spans]; omega
    | _ => simp [Term.under, Term.spans]
/-- The type ends in the variable bound this far outside it. -/
def Term.EndsIn (index : Nat) : Term → Prop
  | .pi _ body => body.EndsIn (index + 1)
  | .bound own => own = index
  | _ => False
/-- The type ends in this free variable. -/
def Term.EndsFree (key : Int) : Term → Prop
  | .pi _ body => body.EndsFree key
  | .free own => own = key
  | _ => False
/-- The type ends in the variable of none of its first binders. -/
def Term.Fixed : Nat → Term → Prop
  | count + 1, .pi _ body => ¬ body.EndsIn 0 ∧ body.Fixed count
  | _, _ => True
/-- No function type and no variable bound outside it. -/
def Term.Flat : Term → Prop
  | .pi _ _ | .bound _ => False
  | _ => True

theorem ends_free (h : term.EndsFree key) (none : term.spans = 0) : term = .free key := by
  cases term <;> simp_all [Term.EndsFree, Term.spans]
theorem Term.EndsFree.placed : ∀ {term : Term} {depth : Nat}, term.EndsFree key → (term.placed values depth).EndsFree key := by
  intro term
  induction term with
  | pi _ body _ ih => intro depth h; exact ih h
  | free own => intro depth h; exact h
  | _ => intro depth h; exact h.elim
/-- What is given for variables further out changes nothing in what ends in one further in. -/
theorem Term.EndsIn.placed : ∀ {term : Term} {index depth : Nat}, term.EndsIn index → index < depth → (term.placed values depth).EndsIn index := by
  intro term
  induction term with
  | pi _ body _ ih => intro index depth h low; exact ih (index := index + 1) (depth := depth + 1) h (by omega)
  | bound own => intro index depth h low; obtain rfl : own = index := h; simp only [Term.placed]; rw [ite_eq_left low]; rfl
  | _ => intro index depth h; exact h.elim
theorem Term.EndsIn.read : ∀ {term : Term} {depth : Nat}, term.EndsIn depth → (term.placed [.free key] depth).EndsFree key := by
  intro term
  induction term with
  | pi _ body _ ih => intro depth h; exact ih (depth := depth + 1) h
  | bound own => intro depth h; obtain rfl : own = depth := h; simp [Term.placed, Term.EndsFree]
  | _ => intro depth h; exact h.elim
theorem ends_in_placed (flat : ∀ value ∈ values, value.Flat) : ∀ {term : Term} {index depth : Nat}, index < depth → (term.placed values depth).EndsIn index → term.EndsIn index := by
  intro term
  induction term with
  | pi _ body _ ih => intro index depth low h; exact ih (index := index + 1) (depth := depth + 1) (by omega) h
  | bound own =>
    intro index depth low h
    simp only [Term.placed] at h
    split at h
    · exact h
    · split at h
      · next within =>
        rw [List.getElem?_eq_getElem (by omega)] at h
        have := flat _ (List.getElem_mem (l := values) (n := values.length - 1 - (own - depth)) (by omega))
        simp only [Option.getD_some] at h
        generalize values[values.length - 1 - (own - depth)] = value at h this
        cases value <;> simp_all [Term.Flat, Term.EndsIn]
      · have : own - values.length = index := h; omega
  | _ => intro index depth low h; exact h.elim
theorem Term.Fixed.of_placed : ∀ {term : Term} {count depth : Nat}, (term.placed values depth).Fixed count → term.Fixed count := by
  intro term
  induction term with
  | pi _ body _ ih =>
    intro count depth h
    cases count with
    | zero => trivial
    | succ count => exact ⟨fun ends => h.1 (ends.placed (by omega)), ih h.2⟩
  | _ => intro count depth h; cases count <;> trivial
theorem Term.Fixed.placed (flat : ∀ value ∈ values, value.Flat) : ∀ {term : Term} {count depth : Nat}, term.Fixed count → count ≤ term.spans → (term.placed values depth).Fixed count := by
  intro term
  induction term with
  | pi _ body _ ih =>
    intro count depth h enough
    cases count with
    | zero => cases body.placed values (depth + 1) <;> trivial
    | succ count => exact ⟨fun ends => h.1 (ends_in_placed flat (by omega) ends), ih h.2 (by simp only [Term.spans] at enough; omega)⟩
  | _ => intro count depth h enough; obtain rfl : count = 0 := by simpa [Term.spans] using enough
         first | trivial | (simp only [Term.Fixed])
/-! ### The count of the binders left -/

theorem ends_in_under : ∀ {count : Nat} {term : Term} {index : Nat}, count ≤ term.spans → (term.under count).EndsIn (index + count) → term.EndsIn index := by
  intro count
  induction count with
  | zero => intro term index _ h; cases term <;> exact h
  | succ count ih =>
    intro term index enough h
    cases term with
    | pi _ body => exact ih (index := index + 1) (by simp only [Term.spans] at enough; omega) (by rw [show index + 1 + count = index + (count + 1) by omega]; exact h)
    | _ => simp [Term.spans] at enough
theorem Term.Fixed.under : ∀ {count : Nat} {term : Term}, term.Fixed count → count ≤ term.spans → ∀ index < count, ¬ (term.under count).EndsIn index := by
  intro count
  induction count with
  | zero => intro _ _ _ _ low; omega
  | succ count ih =>
    intro term h enough index low ends
    cases term with
    | pi _ body =>
      have enough : count ≤ body.spans := by simp only [Term.spans] at enough; omega
      rcases Nat.lt_or_ge index count with low | high
      · exact ih h.2 enough index low ends
      · obtain rfl : index = count := by omega
        exact h.1 (ends_in_under enough (by rw [Nat.zero_add]; exact ends))
    | _ => simp [Term.spans] at enough
theorem spans_given_all : ∀ {term : Term} {depth : Nat}, (∀ index < values.length, ¬ term.EndsIn (depth + index)) → (term.placed values depth).spans = term.spans := by
  intro term
  induction term with
  | bound own =>
    intro depth none
    simp only [Term.placed]
    split
    · rfl
    · split
      · exact absurd (show own = depth + (own - depth) by omega) (none (own - depth) (by omega))
      · rfl
  | pi _ body _ ih => intro depth none; simp only [Term.placed, Term.spans]; rw [ih fun index low ends => none index low (by show body.EndsIn _; rw [show depth + index + 1 = depth + 1 + index by omega]; exact ends)]
  | _ => intro depth _; rfl
/-- Whatever is given for the first binders, as many are left. -/
theorem Term.Fixed.left (h : term.Fixed values.length) (enough : values.length ≤ term.spans) : ((term.under values.length).placed values 0).spans = term.spans - values.length := by
  rw [spans_given_all fun index low => by rw [Nat.zero_add]; exact h.under enough index low, spans_under]
theorem spans_levels {names : List String} {levels : List Level} : ∀ {term : Term}, (term.given names levels).spans = term.spans := by
  intro term; induction term <;> simp_all [Term.given, Term.spans]
theorem ends_in_levels {names : List String} {levels : List Level} : ∀ {term : Term} {index : Nat}, (term.given names levels).EndsIn index ↔ term.EndsIn index := by
  intro term; induction term <;> simp_all [Term.given, Term.EndsIn]
theorem fixed_levels {names : List String} {levels : List Level} : ∀ {term : Term} {count : Nat}, (term.given names levels).Fixed count ↔ term.Fixed count := by
  intro term
  induction term with
  | pi _ _ _ ih => intro count; cases count <;> simp [Term.given, Term.Fixed, ih, ends_in_levels]
  | _ => intro count; cases count <;> simp [Term.given, Term.Fixed]
rests_on Term.Fixed.left
rests_on Term.Fixed.placed
end Language.Kernel
