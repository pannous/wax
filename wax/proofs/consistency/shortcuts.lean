/- A function computed at once: where its own value computes to the same by the other rules, computing it at once adds nothing. -/
import sound
namespace Language.Kernel
open Metalean

/-- The world where nothing computes at once. -/
def World.unbound (world : World) : World := world.computing fun _ _ => False
/-- Each function that is computed at once is a definition without level parameters, and what it gives on two counts the other rules reach from its value. -/
def World.Computed (world : World) : Prop := ∀ id kind counting, world.shortcut id kind → world.counting = some counting → ∃ type value, world.declared id = some ⟨[], type, .value value⟩ ∧
  ∀ (a b : Nat) result, kind.Gives counting world.signs a b result → Becomes world.unbound .none (.apply (.apply (.constant id []) (.numeral a)) (.numeral b)) result
variable {world : World} {ζ : Sigs} {E : Env ζ} {M : Meanings ζ}
theorem World.Shut.bound (shut : world.unbound.Shut) : world.Shut := ⟨shut.types, shut.values, shut.rules, shut.counting, shut.signs, shut.truths, shut.text, shut.singles⟩
theorem World.unbound_within : world.unbound.Within world := ⟨fun is => ⟨_, is, .inr rfl⟩, id, False.elim, id, id, id, id, id⟩
theorem World.unbound_same (none_ : ∀ id kind, ¬ world.shortcut id kind) : world.unbound = world := by
  have : (fun _ _ => False) = world.shortcut := funext fun id => funext fun kind => propext ⟨False.elim, none_ id kind⟩
  unfold World.unbound World.computing; rw [this]
/-- Where every constant stands without what computes at once, every one stands with it. -/
theorem Stands.bound (computed : world.Computed) (shut : world.unbound.Shut) (sane : E ⊢ ok) (all : ∀ id, Stands ℓ E M world.unbound id) (id : Int) : Stands ℓ E M world id where
  long := (all id).long
  type := (all id).type
  value := (all id).value
  iota := (all id).iota
  proofs := (all id).proofs
  quotient := (all id).quotient
  joined := (all id).joined
  compared := (all id).compared
  counts := (all id).counts
  texts := (all id).texts
  part := (all id).part
  single := fun single known => let ⟨level, stands⟩ := (all id).single single known; ⟨level, stands.ranks, stands.proof, stands.long, stands.case_, stands.field, stands.unfolds, stands.eta⟩
  shortcut := fun kind counting known counts {_ Γ} good levels a b result A gives typed given_ free => by
    obtain ⟨type, value, declared, reaches⟩ := computed id kind counting known counts
    obtain ⟨_, head⟩ := appList_head typed
    obtain rfl := List.length_eq_zero_iff.mp ((all id).long _ declared good levels _ head)
    have number : ∀ count : Nat, (Term.numeral count).means M given_ free = (M.number count).wkClosed := fun count => by simp [Term.means, Term.meant, Meanings.literal, Term.count]
    have call : (Term.apply (.apply (.constant id []) (.numeral a)) (.numeral b)).means M given_ free = M.call id [] [(M.number a).wkClosed, (M.number b).wkClosed] := congrArg₂ Expr.app (congrArg₂ Expr.app rfl (number a)) (number b)
    have holds {t : Term} : Holds E M world.unbound given_ Γ free .none t := ⟨fun _ _ => all _, fun _ _ _ known => by simp [Hypotheses.none] at known⟩
    rw [← call] at typed ⊢
    exact ((reaches a b result gives).sound shut (fun _ _ _ _ _ _ => all) sane good rfl holds holds.held).2.2 typed
#print axioms Stands.bound
end Language.Kernel
