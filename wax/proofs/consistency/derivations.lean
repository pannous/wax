/- Derivations by the rules written out: functions and their types, with the variables their binders are read as; and a value of the type the quotients' former has. -/
import grounded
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

namespace Quotients
/-- The type itself, for a quotient of it: a value of the type the quotients have. -/
def carrier : Term := .lambda (.sort u) (.lambda (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.bound 1))
/-- So whatever is supposed to be of that type supposes nothing. -/
theorem carrier_vouches {names : List String} (own : former.Owns names) : Licensed world .none ⟨names, former, .postulate⟩ false (some carrier) := by
  have relation : Typed world (Hypotheses.none.with 1 (.sort u)) (.pi (.free 1) (.pi (.free 1) (.sort .zero))) (.sort (.imax u (.imax u (.successor .zero)))) :=
    .function_type (key := 2) (.free rfl) (by fresh [1]) (.function_type (key := 3) (.free rfl) (by fresh [1, 2]) .sort)
  exact {
    owns := by
      have own : "u" ∈ names := own "u" (by simp [former, u, Term.parameters, Level.parameters])
      simp [former, carrier, u, Term.Owns, Term.parameters, Level.parameters, own]
    typed := ⟨_, _, .function_type (key := 1) .sort (by fresh []) (.function_type (key := 2) relation (by fresh [1]) .sort), .here _, nofun⟩
    valued := fun _ is => by
      cases is
      exact ⟨_, .function .sort (key := 1) (by fresh []) (.function relation (key := 2) (by fresh [1]) (.free (key := 1) rfl) rfl) rfl, .here _⟩
    row := nofun }
theorem carrier_bare (id : Int) : ¬ carrier.uses id := by simp [carrier, Term.uses]
end Quotients
end Language.Kernel
