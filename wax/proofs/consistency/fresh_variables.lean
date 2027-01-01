/- What a derivation written out by hand needs at each binder: a variable that is new there, and the type of the function or of its type. -/
import rules_taken
namespace Language.Kernel
variable {world : World}

/-- A variable none of these reaches, where they reach only the listed ones, each with a type that names listed ones alone. -/
theorem Fresh.listed {h : Hypotheses} {key : Int} {domain : Term} {terms : List Term} (listed : List Int) (new : key ∉ listed) (within : ∀ term ∈ domain :: terms, ∀ id ∈ term.frees, id ∈ listed) (known : ∀ id ∈ listed, ∃ type, h id = some type ∧ ∀ other ∈ type.frees, other ∈ listed) : Fresh h key domain terms where
  apart := fun term among id reached => by
    have inside : id ∈ listed := by
      induction reached with
      | named is => exact within _ among _ is
      | typed _ is names ih => obtain ⟨_, is', closed⟩ := known _ ih; cases is.symm.trans is'; exact closed _ names
    obtain ⟨type, is, _⟩ := known _ inside
    exact ⟨fun same => new (same ▸ inside), type, is⟩
/-- A function whose binder is this variable has the type of one. -/
theorem Typed.function {h : Hypotheses} {key : Int} {domain body type result : Term} {level : Level} (domain_ : Typed world h domain (.sort level)) (fresh : Fresh h key domain [body]) (inner : Typed world (h.with key domain) (body.read key) type) (is : type.enclosed key false 0 = result) : Typed world h (.lambda domain body) (.pi domain result) :=
  is ▸ .lambda domain_ (.here _) fresh inner
/-- The type of a function has the level of the two. -/
theorem Typed.function_type {h : Hypotheses} {key : Int} {domain body : Term} {level level' : Level} (domain_ : Typed world h domain (.sort level)) (fresh : Fresh h key domain [body]) (inner : Typed world (h.with key domain) (body.read key) (.sort level')) : Typed world h (.pi domain body) (.sort (.imax level level')) :=
  .pi domain_ (.here _) fresh inner (.here _) fun _ => rfl
/-- What a term whose binders are gone into is checked with: that these variables have types, which name them alone. -/
macro "fresh" listed:term : tactic => `(tactic| exact .listed $listed (by decide) (by decide) (by simp [Hypotheses.with, Hypotheses.none, Term.frees]))
end Language.Kernel
