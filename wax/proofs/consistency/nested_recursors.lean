/- What takes a value apart that holds values of its own type within another, such as a tree with a list of trees: MetaLean shows of each such list what the choice for that field says, by a recursor of the list whose elements are taken apart by the tree's. That recursor of the list is wax's recursor of the type added for it: it is well said where the tree's is, takes every value of the list, a variable too, and computes at each case of the list, where what is shown of an element is the tree's recursor at it. -/
import Metalean.SubjectReduction
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
/-- What values are taken apart with is well said: the type's parameters, what is shown of each opened one, how far it goes, what is to be shown, what shows it at each case, and what is chosen for each field that holds values of the type. -/
structure Eliminates (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  params : ∀ p, E[Γ] ⊢ F.args.params p : (E.get F.args.head).block.paramType F.args.levels F.args.params p
  inputs : ∀ i, LiftingEq E (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i) ((E.get F.args.head).block.inputLevels i){F.args.levels} (inputLifting F i) (inputLifting F i)
  allowed : (E.get F.args.head).block.RecAllowed E F.level
  motive : ∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E
  minor : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c
  choices : ∀ s c j, E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊢ [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j ≡ [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j
namespace Eliminates
/-- It takes every value of the type, whatever that is. -/
theorem taken (right : Eliminates E Γ F) {s : Fin ι.nsorts} {is is' : Subst ζ ℓ (ι.nindices s) n} {of of' : Expr ζ ℓ n} (spots : ∀ i, E[Γ] ⊢ is i ≡ is' i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) (same : E[Γ] ⊢ of ≡ of' : F.args.ind s is) :
    E[Γ] ⊢ F.apply s is of ≡ F.apply s is' of' : Inductive.motiveResult (F.motive s) is of :=
  .recr ⟨rfl, rfl, right.params, fun i => (right.inputs i).type⟩ rfl (fun i => (right.inputs i).predicate) (fun i => (right.inputs i).value) rfl right.allowed right.motive right.minor right.choices spots same
/-- At a case it computes to what shows it there, given all the case holds and what is shown of each field that holds values of the type. -/
theorem computes (right : Eliminates E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nposFields n}
    (fields : ∀ f, E[Γ] ⊢ fs f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) (held : ∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j) :
    E[Γ] ⊢ F.iotaLhs E s c fs xs ≡ F.iotaRhs E s c fs xs : F.iotaType E s c fs xs :=
  WHRed.iota_defeq sane good (Eliminator.iotaLhs_hasType sane (.id good) right.params (fun i => (right.inputs i).type) (fun i => (right.inputs i).predicate) (fun i => (right.inputs i).value) right.allowed right.motive right.minor right.choices fields held)
end Eliminates

/-! ### What is shown of a field -/

/-- Of what is of a type taken apart so, what that shows. -/
theorem shown_taken {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n} : (Lifting.ofEliminator F s is).value.inst x = F.apply s is x := by
  simp only [Lifting.ofEliminator, Expr.inst, Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_extend, Eliminator.subst_id]
  exact congrArg₂ (F.apply s) (funext fun i => Expr.inst_wk (is i) x) (Subst.extend_last _ _)
variable {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {t : Fin κ.nsorts} {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
/-- What takes the values of an added type apart: the container's recursor, with what is shown of a value of each opened parameter's argument. -/
def added (E : Env ζ) (F : Eliminator ζ ℓ n ι) (η : Head ζ (.inductive ⟨κ, fields⟩)) (ls : Fin κ.nlevels → Metalean.Level ℓ) (ps : Subst ζ ℓ κ.nparams n) (args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)) (b : BlockElim ζ ℓ n ⟨κ, fields⟩) (es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)) : Eliminator ζ ℓ n ⟨κ, fields⟩ :=
  .ofLiftings η ls ps (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) b
variable {η : Head ζ (.inductive ⟨κ, fields⟩)} {ls : Fin κ.nlevels → Metalean.Level ℓ} {ps : Subst ζ ℓ κ.nparams n} {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)} {b : BlockElim ζ ℓ n ⟨κ, fields⟩} {es : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)} {is : Subst ζ ℓ (κ.nindices t) n} {x : Expr ζ ℓ n}
/-- What is shown of a field within a container is the recursor of the added type at it. -/
theorem shown_within : ((PosField.nested η ls ps args is).interpret E F (.nested b es)).value.inst x = (added E F η ls ps args b es).apply t is x := by
  rw [PosField.interpret]; exact shown_taken
/-- Of a value of one of the types themselves, their own recursor at it. -/
theorem shown_own {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} : ((PosField.leaf is : PosField ζ ℓ n (.leaf s : FieldSig ι.toIndArity)).interpret E F .leaf).value.inst x = F.apply s is x := by
  rw [PosField.interpret]; exact shown_taken
/-- And where nothing is chosen, the value itself. -/
theorem shown_itself {d : FieldSig ι.toIndArity} {field : PosField ζ ℓ n d} : (field.interpret E F .skip).value.inst x = x := by
  rw [PosField.interpret_skip]; exact Subst.extend_last _ _
/-- In an added type's recursor, of a value of an opened parameter's argument what is shown of that. -/
theorem shown_argument {i : Fin κ.nnestables} {ys : Subst ζ ℓ (κ.arity i) n} : ((PosField.input ys : PosField ζ ℓ n (.input i : FieldSig κ)).interpret (ι := ⟨κ, fields⟩) E (added E F η ls ps args b es) .input).value.inst x = (((args i).interpret E (F.subst (Subst.wkN _)) (es i)).subst (Fin.append Subst.id ys)).value.inst x := by
  obtain ⟨_, _, _, _⟩ := b; rw [PosField.interpret]; rfl

/-! ### The recursor of an added type -/

variable {Δ : Ctx ζ ι.nlevels 0 m} {ps' : Subst ζ ι.nlevels ι.nparams m} {σ : Subst ζ ℓ m n} {us : Fin κ.nlevels → Metalean.Level ι.nlevels} {qs : Subst ζ ι.nlevels κ.nparams m} {args' : (i : Fin κ.nnestables) → PosField ζ ι.nlevels (m + κ.arity i) (ds i)} {is' : Subst ζ ι.nlevels (κ.nindices t) m}
/-- Where the types' own recursor is well said, so is the one of each type added for a container that a case of theirs asks for, with the choice made there. -/
theorem Eliminates.added (right : Eliminates E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (early : E[Δ] ⊢ ok) (given_ : Subst.comp ps'{F.args.levels} σ = F.args.params) (fits : E[Γ] ⊢ σ ⊣ Δ{F.args.levels})
    (asked : PosFieldWF E (E.get F.args.head).block Δ ps' (.nested η us qs args' is'))
    (chosen : E[Γ] ⊢ [F; (PosField.nested η us qs args' is'){F.args.levels}.subst σ] .nested b es ≡ [F; (PosField.nested η us qs args' is'){F.args.levels}.subst σ] .nested b es) :
    Eliminates E Γ (Kernel.added E F η us{F.args.levels} (Subst.comp qs{F.args.levels} σ) (fun i => (args' i){F.args.levels}.subst (σ.liftN _)) b es) := by
  have same : E[Γ] ⊢ σ ≡ σ ⊣ Δ{F.args.levels} := fits
  cases asked with
  | nested params_ args_ levels_ _ =>
  cases chosen with
  | nested chosen_ allowed_ motive_ minor_ choices_ =>
  have params (p) : E[Γ] ⊢ Subst.comp qs{F.args.levels} σ p : (E.get η).block.paramType us{F.args.levels} (Subst.comp qs{F.args.levels} σ) p := by
    simpa using! ((params_ p).instLevel F.args.levels).substitution_congr (.ofEq (early.instLevel _) same)
  have block := (sane.entryWF η).block
  have inputs (i : Fin κ.nnestables) := by
    have := ((args_ i).interpret (chosen_ i) sane rfl ((block.inputTele i params_).appendCtxWF early) ((block.inputTele i params).appendCtxWF good)
      (Inductive.params_lift given_) (Inductive.params_lift given_) rfl rfl (Defeq.params_wkN right.params) (PredicateEq.inputs_wkN fun i => (right.inputs i).toPredicateEq) rfl
      (Defeq.motives_wkN right.motive) (block.liftInput i params_ same)).2 (Defeq.sections_wkN fun i => (right.inputs i).value) right.allowed (Defeq.minors_wkN right.minor) (ChoiceEq.choices_wkN right.choices)
    rw [levels_ i, Metalean.Level.inst_inst] at this
    exact this
  exact ⟨params, inputs, allowed_, motive_, minor_, choices_⟩
#print axioms Eliminates.added
#print axioms Eliminates.computes
end Language.Kernel
