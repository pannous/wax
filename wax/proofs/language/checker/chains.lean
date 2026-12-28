/- Lists made one after another while the checker's variables grow: what each was made from, and that what is new in one is in no other. -/
import given_types
namespace Language.Kernel
open Language.Forms
variable {before types types' : List Term} {β : Type} {steps : Nat → List Term → List Term → β → Prop} {holds : List Object → β → Value → Prop}

/-- These were made in this order, each from the variables there were then. -/
inductive Chained (before : List Term) (steps : Nat → List Term → List Term → β → Prop) : List β → List Term → Prop
  | none {now : List Term} : Later (typedBy before) (typedBy now) → Chained before steps [] now
  | next {made : List β} {now now' last : List Term} : Chained before steps made now → steps made.length now now' one → Later (typedBy now') (typedBy last) → Chained before steps (made ++ [one]) last
theorem Chained.later {made : List β} (h : Chained before steps made types) (more : Later (typedBy types) (typedBy types')) : Chained before steps made types' := by
  cases h with
  | none grown => exact .none fun is => more (grown is)
  | next made step grown => exact .next made step fun is => more (grown is)
/-- Each was made from no fewer than there were first, and no more than there are. -/
theorem Chained.each {made : List β} (h : Chained before steps made types) (grows : ∀ {place t t' one}, steps place t t' one → Later (typedBy t) (typedBy t')) :
    Later (typedBy before) (typedBy types) ∧ ∀ (place : Nat) one, made[place]? = some one → ∃ t t', Later (typedBy before) (typedBy t) ∧ steps place t t' one ∧ Later (typedBy t') (typedBy types) := by
  induction h with
  | none grown => exact ⟨grown, by simp⟩
  | @next one made types1 types2 types _ step grown ih =>
    have onto : Later (typedBy types1) (typedBy types) := fun is => grown (grows step is)
    refine ⟨fun is => onto (ih.1 is), fun place other at_ => ?_⟩
    rcases Nat.lt_or_ge place made.length with low | high
    · rw [List.getElem?_append_left low] at at_
      obtain ⟨t, t', first, step', last⟩ := ih.2 place other at_
      exact ⟨t, t', first, step', fun is => onto (last is)⟩
    · rw [List.getElem?_append_right high] at at_
      obtain rfl : place = made.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at at_; subst at_
      exact ⟨_, _, ih.1, step, grown⟩
/-- A variable each made for itself is in no other. -/
theorem Chained.apart {made : List β} {key : β → Int} (h : Chained before steps made types) (grows : ∀ {place t t' one}, steps place t t' one → Later (typedBy t) (typedBy t'))
    (new : ∀ {place t t' one}, steps place t t' one → typedBy t (key one) = Option.none ∧ ∃ type, typedBy t' (key one) = some type) : (made.map key).Nodup := by
  induction h with
  | none => simp
  | @next one made types1 types2 types chain step _ ih =>
    rw [List.map_append, List.nodup_append]
    refine ⟨ih, by simp, fun a among b is same => ?_⟩
    obtain rfl := List.mem_singleton.mp is
    obtain ⟨other, inside, rfl⟩ := List.mem_map.mp among
    obtain ⟨place, at_⟩ := List.getElem?_of_mem inside
    obtain ⟨_, _, _, step', last⟩ := (chain.each grows).2 place other at_
    obtain ⟨type, known⟩ := (new step').2
    have := last known
    rw [same, (new step).1] at this; cases this

/-- The values made so far are of such a list. -/
def Chains (before : List Term) (steps : Nat → List Term → List Term → β → Prop) (holds : List Object → β → Value → Prop) (results : List Value) (types : List Term) (objects : List Object) : Prop :=
  ∃ made, Chained before steps made types ∧ results.length = made.length ∧ ∀ (place : Nat) one, made[place]? = some one → ∃ item, results[place]? = some item ∧ holds objects one item
theorem Chains.lasts (seen : ∀ {objects others one value}, Sees objects others → holds objects one value → holds others one value) : Lasting (Chains before steps holds) :=
  fun more sees ⟨made, chain, long, each⟩ => ⟨made, chain.later more, long, fun place one at_ => let ⟨item, is, held⟩ := each place one at_; ⟨item, is, seen sees held⟩⟩
theorem Chains.begins {objects : List Object} : Chains before steps holds [] before objects := ⟨[], Chained.none fun is => is, rfl, by simp⟩
theorem Chains.next (seen : ∀ {objects others one value}, Sees objects others → holds objects one value → holds others one value) {results : List Value} {objects others : List Object} {one : β} {value : Value}
    (h : Chains before steps holds results types objects) (sees : Sees objects others) (step : steps results.length types types' one) (is : holds others one value) : Chains before steps holds (results ++ [value]) types' others := by
  obtain ⟨made, chain, long, each⟩ := h
  refine ⟨made ++ [one], .next chain (long ▸ step) fun is => is, by simp [long], fun place other at_ => ?_⟩
  rcases Nat.lt_or_ge place made.length with low | high
  · rw [List.getElem?_append_left low] at at_
    obtain ⟨item, there, held⟩ := each place other at_
    exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact there, seen sees held⟩
  · rw [List.getElem?_append_right high] at at_
    obtain rfl : place = made.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at at_; subst at_
    exact ⟨value, by rw [← long]; exact List.getElem?_concat_length, is⟩
/-- The list made. -/
theorem Chains.made {results : List Value} {objects : List Object} {out : Nat} (h : Chains before steps holds results types objects) (there : objects[out]? = some (.list results)) :
    ∃ made, Chained before steps made types ∧ made.length = results.length ∧ Each objects (holds objects) made (.object out) :=
  let ⟨made, chain, long, each⟩ := h; ⟨made, chain, long.symm, out, results, rfl, there, long, each⟩
rests_on Chains.made
end Language.Kernel
