/- A premise that takes what a case holds in an order of its own, and what is shown of some of it after all of that: where it finds these among what MetaLean gives it, and that whatever takes values apart with such a premise computes at the case to that premise given them. -/
import nested_recursors
import functions
namespace Language.Kernel
open Metalean

/-- Where a premise finds what a case holds, in an order of its own, among what MetaLean gives it: each value is a field or a positive one, and then come what is shown of some of the positive ones. -/
structure Laid (χ : CtorSig) (size hopes : Nat) where
  place : Fin size → Fin χ.nfields ⊕ Fin χ.nposFields
  hope : Fin hopes → Fin χ.nposFields
namespace Laid
variable {ζ : Sigs} {ℓ n : Nat} {χ : CtorSig} {size hopes : Nat} (laid : Laid χ size hopes)
/-- What the case holds, in the premise's order. -/
def of {X : Type} (fs : Fin χ.nfields → X) (xs : Fin χ.nposFields → X) : Fin size → X := fun place => Sum.elim fs xs (laid.place place)
/-- What is shown of a positive field, there. -/
def told (n : Nat) (χ : CtorSig) (j : Fin χ.nposFields) : Expr ζ ℓ (n + χ.nfields + 2 * χ.nposFields) := .var (Fin.natAdd (n + χ.nfields) (⟨2 * j.val + 1, by omega⟩ : Fin (2 * χ.nposFields)))
/-- The premise given all this. -/
def body (shown : Expr ζ ℓ n) : Expr ζ ℓ (n + χ.nfields + 2 * χ.nposFields) := (((shown.wkN _).wkN _).apps (laid.of χ.caseOrdinary χ.casePositive)).apps fun own => told n χ (laid.hope own)
theorem body_given {shown : Expr ζ ℓ n} {fs : Subst ζ ℓ χ.nfields n} {xs ihs : Subst ζ ℓ χ.nposFields n} : (laid.body shown).subst (χ.caseSubst fs xs ihs) = (shown.apps (laid.of fs xs)).apps fun own => ihs (laid.hope own) := by
  have late : ∀ {n k m : Nat} {e : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {xs : Subst ζ ℓ k m}, (e.wkN k).subst (Fin.append σ xs) = e.subst σ := fun {_ _ _ _ σ xs} => by rw [Expr.wkN_eq_subst, Expr.subst_subst]; congr 1; funext v; exact Fin.append_left σ xs v
  rw [body, Expr.subst_apps, Expr.subst_apps, CtorSig.caseSubst, late, late, Expr.subst_id]
  refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext fun place => ?_) (funext fun own => ?_)
  · change Expr.subst _ (Sum.elim _ _ _) = Sum.elim _ _ _
    cases laid.place place with
    | inl f => exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ f)
    | inr j => exact (Fin.append_right _ _ _).trans (Fin.interleave_left _ _ j)
  · exact (Fin.append_right _ _ _).trans (Fin.interleave_right _ _ _)
end Laid
variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
/-- With such a premise it computes at a case to that, given what the case holds in the premise's order and then what is shown of those. -/
theorem Eliminates.computes_laid (right : Eliminates E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {size hopes : Nat} {laid : Laid (ι.ctors s c) size hopes} {shown : Expr ζ ℓ n} (premise : F.minor s c = (F.caseTele E s c).lam (laid.body shown))
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nposFields n}
    (fields : ∀ f, E[Γ] ⊢ fs f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) (held : ∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j) :
    E[Γ] ⊢ F.iotaLhs E s c fs xs ≡ (shown.apps (laid.of fs xs)).apps (fun own => F.iotaIH E s c fs xs (laid.hope own)) : F.iotaType E s c fs xs := by
  have premise_ := right.minor s c
  rw [premise] at premise_
  have opened := Eliminator.iotaRhs_lam_of_fields sane (.id good) (lam_inverted sane good premise_).2 premise right.params (fun j => (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good s c j rfl rfl right.params (fun i => right.inputs i) rfl right.motive (right.choices s c j)).2 (fun i => right.values i) right.allowed right.minor right.choices) fields held
  rw [laid.body_given] at opened
  exact (right.computes sane good fields held).trans opened
#print axioms Eliminates.computes_laid
end Language.Kernel
