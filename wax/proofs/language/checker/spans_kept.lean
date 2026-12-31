/- A case made plain has as many binders as before, and ends in none of the parameters just where it did before. -/
import unnesting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World} {nesting : Nesting} {hypotheses : Hypotheses} {term made : Term} {values : List Term} {key id : Int}

/-! ### A variable closed over -/

theorem spans_enclosed : ∀ {term : Term} {depth : Nat}, (term.enclosed id false depth).spans = term.spans := by
  intro term
  induction term with
  | pi _ _ _ ih => intro depth; simp only [Term.enclosed, Term.spans, ih]
  | free held => intro depth; simp only [Term.enclosed]; split <;> rfl
  | constant held => intro depth; simp only [Term.enclosed]; split <;> rfl
  | _ => intro depth; rfl
theorem Term.EndsFree.enclosed (other : key ≠ id) : ∀ {term : Term} {depth : Nat}, term.EndsFree key → (term.enclosed id false depth).EndsFree key := by
  intro term
  induction term with
  | pi _ _ _ ih => intro depth h; exact ih h
  | free held => intro depth h; obtain rfl : held = key := h; simp [Term.enclosed, other, Term.EndsFree]
  | _ => intro depth h; exact h.elim
theorem Term.EndsFree.closed : ∀ {term : Term} {depth : Nat}, term.EndsFree id → (term.enclosed id false depth).EndsIn depth := by
  intro term
  induction term with
  | pi _ _ _ ih => intro depth h; exact ih (depth := depth + 1) h
  | free held => intro depth h; obtain rfl : held = id := h; simp [Term.enclosed, Term.EndsIn]
  | _ => intro depth h; exact h.elim
theorem Term.EndsIn.enclosed : ∀ {term : Term} {index depth : Nat}, term.EndsIn index → (term.enclosed id false depth).EndsIn index := by
  intro term
  induction term with
  | pi _ _ _ ih => intro index depth h; exact ih (index := index + 1) (depth := depth + 1) h
  | bound own => intro index depth h; exact h
  | _ => intro index depth h; exact h.elim
theorem Term.Fixed.of_enclosed : ∀ {term : Term} {count depth : Nat}, (term.enclosed id false depth).Fixed count → term.Fixed count := by
  intro term
  induction term with
  | pi _ _ _ ih =>
    intro count depth h
    cases count with
    | zero => trivial
    | succ count => exact ⟨fun ends => h.1 ends.enclosed, ih h.2⟩
  | _ => intro count depth h; cases count <;> trivial
theorem spans_over : ∀ {entered : List (Int × Term)} {term : Term}, (Term.over false entered term).spans = entered.length + term.spans
  | [], _ => by simp [Term.over]
  | (_, _) :: rest, term => by simp only [Term.over, Bool.false_eq_true, ↓reduceIte, Term.spans, spans_enclosed, spans_over (entered := rest), List.length_cons]; omega
theorem Term.EndsFree.over : ∀ {entered : List (Int × Term)}, key ∉ entered.map (·.1) → term.EndsFree key → (Term.over false entered term).EndsFree key
  | [], _, h => h
  | (id, _) :: rest, apart, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at apart
    exact (Term.EndsFree.over (entered := rest) apart.2 h).enclosed apart.1
/-- Closed over variables, a type ends in the variable of none of those binders only where it ended in none of the variables. -/
theorem fixed_over : ∀ {entered : List (Int × Term)}, (entered.map (·.1)).Nodup → (Term.over false entered term).Fixed entered.length → ∀ one ∈ entered, ¬ term.EndsFree one.1
  | [], _, _, _, among, _ => by cases among
  | (id, domain) :: rest, apart, h, one, among, ends => by
    obtain ⟨new, apart⟩ := List.nodup_cons.mp (List.map_cons .. ▸ apart)
    have h : ¬ Term.EndsIn 0 ((Term.over false rest term).enclosed id false 0) ∧ Term.Fixed rest.length ((Term.over false rest term).enclosed id false 0) := h
    rcases List.mem_cons.mp among with rfl | among
    · exact h.1 (ends.over new).closed
    · exact fixed_over apart h.2.of_enclosed one among ends

/-! ### Variables given for the first binders -/

theorem under_ends_in : ∀ {count : Nat} {term : Term} {index : Nat}, count ≤ term.spans → term.EndsIn index → (term.under count).EndsIn (index + count) := by
  intro count
  induction count with
  | zero => intro term index _ h; cases term <;> exact h
  | succ count ih =>
    intro term index enough h
    cases term with
    | pi _ body => rw [show index + (count + 1) = index + 1 + count by omega]; exact ih (by simp only [Term.spans] at enough; omega) h
    | _ => simp [Term.spans] at enough
theorem fixed_of_under : ∀ {count : Nat} {term : Term}, count ≤ term.spans → (∀ index < count, ¬ (term.under count).EndsIn index) → term.Fixed count := by
  intro count
  induction count with
  | zero => intro term _ _; cases term <;> trivial
  | succ count ih =>
    intro term enough none
    cases term with
    | pi _ body =>
      have enough : count ≤ body.spans := by simp only [Term.spans] at enough; omega
      exact ⟨fun ends => none count (by omega) (by have := under_ends_in enough ends; rwa [Nat.zero_add] at this), ih enough fun index low => none index (by omega)⟩
    | _ => simp [Term.spans] at enough
theorem Term.EndsIn.given {keys : List Int} : ∀ {term : Term} {index depth : Nat}, index < keys.length → term.EndsIn (depth + index) → ∃ key ∈ keys, (term.placed (keys.map .free) depth).EndsFree key := by
  intro term
  induction term with
  | pi _ _ _ ih => intro index depth low h; exact ih (depth := depth + 1) low (by rw [show depth + 1 + index = depth + index + 1 by omega]; exact h)
  | bound own =>
    intro index depth low h
    obtain rfl : own = depth + index := h
    refine ⟨keys[keys.length - 1 - index], List.getElem_mem (by omega), ?_⟩
    have : depth + index - depth = index := by omega
    simp [Term.placed, this, low, show ¬ depth + index < depth by omega, List.getElem?_eq_getElem (show keys.length - 1 - index < keys.length by omega), Term.EndsFree]
  | _ => intro index depth low h; exact h.elim

/-! ### A term made plain -/

/-- What stands for each container is a declared type at some arguments. -/
def Nesting.Leads (nesting : Nesting) : Prop := ∀ one ∈ nesting.added, ∃ id levels args, one.2 = (Term.constant id levels).applied args
theorem applied_bare {function : Term} (bare : function.spans = 0) : ∀ {given : List Term}, (function.applied given).spans = 0
  | [] => bare
  | one :: rest => applied_bare (function := .apply function one) rfl
theorem applied_ends {function : Term} (none : ¬ function.EndsFree key) : ∀ {given : List Term}, ¬ (function.applied given).EndsFree key
  | [] => none
  | one :: rest => applied_ends (function := .apply function one) id
theorem Unnests.spans (leads : nesting.Leads) (h : Unnests nesting hypotheses term made) : made.spans = term.spans := by
  induction h with
  | container _ added =>
    obtain ⟨_, _, _, is⟩ := leads _ added
    simp only at is
    rw [is, applied_bare rfl, applied_bare (applied_bare rfl)]
  | pi _ _ _ _ _ _ _ jh => rw [Term.spans, spans_enclosed, jh, spans_read]; rfl
  | same | apply | projection | lambda | letIn => rfl
theorem Unnests.ends (leads : nesting.Leads) (within : key ∈ nesting.scope) (h : Unnests nesting hypotheses term made) : term.EndsFree key → made.EndsFree key := by
  induction h with
  | same => exact id
  | container _ added =>
    obtain ⟨_, _, _, is⟩ := leads _ added
    simp only at is
    subst is
    exact fun ends => absurd ends (applied_ends (applied_ends id))
  | pi own _ _ _ _ no _ jh => exact fun ends => Term.EndsFree.enclosed (fun same => no (by rw [← same]; exact within)) (jh (by refine Term.EndsFree.placed ?_; exact ends))
  | apply | projection | lambda | letIn => exact fun ends => ends.elim
/-- A case has as many binders as what it is restated as, and ends in a parameter only where that does. -/
theorem Restated.counts {type type' : Term} {fields : Nat} (h : Restated nesting hypotheses type type') (leads : nesting.Leads) (apart : (nesting.parameters.map (·.1)).Nodup)
    (counts : type'.spans = nesting.parameters.length + fields ∧ type'.Fixed nesting.parameters.length) : type.spans = nesting.parameters.length + fields ∧ type.Fixed nesting.parameters.length := by
  rcases h with rfl | ⟨made, unnests, rfl, enough⟩
  · exact counts
  obtain ⟨long, fixed⟩ := counts
  have flat : ∀ value ∈ nesting.parameters.map fun one => Term.free one.1, value.spans = 0 := fun value among => let ⟨_, _, is⟩ := List.mem_map.mp among; is ▸ rfl
  have none := fixed_over apart fixed
  rw [spans_over, unnests.spans leads, spans_placed flat, spans_under] at long
  refine ⟨by omega, fixed_of_under enough fun index low ends => ?_⟩
  obtain ⟨key, among, ends⟩ := Term.EndsIn.given (keys := nesting.parameters.map (·.1)) (index := index) (depth := 0) (by simpa using low) (by rwa [Nat.zero_add])
  obtain ⟨one, one_in, rfl⟩ := List.mem_map.mp among
  exact none one one_in (unnests.ends leads (List.mem_append_left _ among) (by simpa [List.map_map, Function.comp_def] using ends))
/-- What is given for a case's first loose variables, each no function type, makes no difference. -/
theorem counts_given {one other : List Term} {parameters fields : Nat} (flat : ∀ value ∈ one, value.spans = 0) (flat' : ∀ value ∈ other, value.Flat) (counts : (term.placed one 0).spans = parameters + fields ∧ (term.placed one 0).Fixed parameters) :
    (term.placed other 0).spans = parameters + fields ∧ (term.placed other 0).Fixed parameters := by
  rw [spans_placed flat] at counts
  have bare : ∀ value ∈ other, value.spans = 0 := fun value among => by have := flat' value among; cases value <;> simp_all [Term.Flat, Term.spans]
  exact ⟨by rw [spans_placed bare]; exact counts.1, counts.2.of_placed.placed flat' (by omega)⟩
/-- A type that is no universe. -/
def Term.Low (type : Term) : Prop := ∀ level, type ≠ .sort level
theorem Unnests.of_sort {level : Level} (leads : nesting.Leads) (h : Unnests nesting hypotheses term made) (is : term = .sort level) : made = .sort level := by
  cases h with
  | same => exact is
  | container _ added =>
    obtain ⟨_, _, _, same⟩ := leads _ added
    simp only at same
    have := congrArg Term.head is
    rw [same, Term.head_applied, Term.head_applied] at this; cases this
  | _ => cases is
/-- A case that is restated as no universe is none itself. -/
theorem Restated.low {type type' : Term} (h : Restated nesting hypotheses type type') (leads : nesting.Leads) (low : type'.Low) : type.Low := by
  rintro level rfl
  rcases h with rfl | ⟨made, unnests, rfl, enough⟩
  · exact low level rfl
  have none : nesting.parameters = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp enough)
  rw [none] at unnests low
  exact low level (unnests.of_sort leads rfl)
/-- What is given for its first loose variables, no universe, makes no universe of a type. -/
theorem low_given {one other : List Term} (bare : ∀ value ∈ other, value.Low) (low : (term.placed one 0).Low) : (term.placed other 0).Low := by
  intro level is
  cases term with
  | sort own => exact low own rfl
  | bound own =>
    simp only [Term.placed, Nat.not_lt_zero, ↓reduceIte] at is
    split at is
    · cases there : other[other.length - 1 - own]? with
      | none => simp [there] at is
      | some value => exact bare value (List.mem_of_getElem? there) level (by simpa [there] using is)
    · cases is
  | _ => cases is
rests_on Restated.low
rests_on low_given
rests_on Restated.counts
rests_on counts_given
end Language.Kernel
