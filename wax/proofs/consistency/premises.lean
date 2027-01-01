/- What MetaLean gives a premise at a case, said without asking the environment and without the premises themselves: it rests on the types of what the case holds and on what is to be shown of these alone. So premises that ask each other, as those of a tree and of a list of trees do, can be written down one by one. -/
import arranged
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {E : Env ζ} {ℓ ℓ' n m : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {F F' : Eliminator ζ ℓ n ι}
/-! ### What rests on no premise -/

/-- Choices that are to show the same, by whatever premises. -/
inductive Alike : {n : Nat} → {d : FieldSig ι.toIndArity} → FieldElim ζ ℓ n d → FieldElim ζ ℓ n d → Prop
  | skip {n : Nat} {d : FieldSig ι.toIndArity} : Alike (.skip : FieldElim ζ ℓ n d) .skip
  | pi {n : Nat} {d : FieldSig ι.toIndArity} {one other : FieldElim ζ ℓ (n + 1) d} (body : Alike one other) : Alike (.pi one) (.pi other)
  | leaf {n : Nat} {s : Fin ι.nsorts} : Alike (.leaf : FieldElim ζ ℓ n (.leaf s : FieldSig ι.toIndArity)) .leaf
  | input {n : Nat} {i : Fin ι.nnestables} : Alike (.input : FieldElim ζ ℓ n (.input i : FieldSig ι.toIndArity)) .input
  | nested {n : Nat} {κ : IndArity} {fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → Fin (κ.ctors s c).nposFields → FieldSig κ} {t : Fin κ.nsorts} {ds : Fin κ.nnestables → FieldSig ι.toIndArity} {into into' : Metalean.Level ℓ} {what : Fin κ.nsorts → Expr ζ ℓ n} {premises premises' choices choices'} {es es' : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)} (each : ∀ i, Alike (es i) (es' i)) :
      Alike (.nested (t := t) (fields := fields) ⟨into, what, premises, choices⟩ es) (.nested ⟨into', what, premises', choices'⟩ es')
theorem Alike.itself {n : Nat} {d : FieldSig ι.toIndArity} (choice : FieldElim ζ ℓ n d) : Alike choice choice := by
  obtain ⟨α, fields⟩ := ι
  exact FieldElim.induction (motive := fun {_ α _} choice => ∀ fields, Alike (ι := ⟨α, fields⟩) choice choice) choice (fun _ => .skip) (fun _ ih fields => .pi (ih fields)) (fun _ => .leaf) (fun _ => .input) (fun _ ih fields => .nested fun i => ih i fields) fields
/-- Two that take values of the same types apart to show the same. -/
structure SameAim (F F' : Eliminator ζ ℓ n ι) : Prop where
  args : F.args = F'.args
  predicates : F.predicates = F'.predicates
  what : F.motive = F'.motive
theorem SameAim.subst (same : SameAim F F') (σ : Subst ζ ℓ n m) : SameAim (F.subst σ) (F'.subst σ) := by
  obtain ⟨args, predicates, what⟩ := same
  exact ⟨by simp [args], by simp [predicates], by simp [what]⟩
/-- So of a field the type is the same, and what is to be shown of it. -/
theorem shown_alike {d : FieldSig ι.toIndArity} {one other : FieldElim ζ ℓ n d} (alike : Alike one other) {F F' : Eliminator ζ ℓ n ι} (same : SameAim F F') (field : PosField ζ ℓ n d) : (shown F field one).type = (shown F' field other).type ∧ (shown F field one).predicate = (shown F' field other).predicate := by
  induction alike with
  | skip => cases field <;> simp [shown, Lifting.const, same.args]
  | pi _ ih => cases field with | pi _ _ body => obtain ⟨types, shows_⟩ := ih (same.subst _) body; exact ⟨congrArg (Expr.forallE _) types, by simp only [shown, Lifting.pi, shows_]⟩
  | leaf => cases field; exact ⟨congrArg (IndArgs.ind · _ _) same.args, congrArg (fun what : _ → Expr ζ ℓ _ => Inductive.motiveResult (what _).wk _ _) same.what⟩
  | input => cases field; exact ⟨congrArg (fun a : IndArgs ζ ℓ _ ι => (a.inputs _).subst _) same.args, congrArg (fun a : (i : Fin ι.nnestables) → Expr ζ ℓ _ => (a _).subst _) same.predicates⟩
  | nested _ ih =>
    cases field with
    | nested η levels ps args is =>
      refine ⟨?_, rfl⟩
      exact congrArg (fun inputs => (⟨η, levels, ps, inputs⟩ : IndArgs ζ ℓ _ _).ind _ is) (funext fun i => (ih i (same.subst _) (args i)).1)

/-! ### What a premise is given -/

/-- All that MetaLean gives a premise, where the types are declared so. -/
def premise_binders (I : Inductive ζ ι) (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Ctx ζ ℓ n (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nposFields) :=
  (I.ctors s c).ordinaryFieldTele F.args.levels F.args.params ++ Lifting.tele fun j => shown (F.subst (Subst.wkN _)) ((((I.ctors s c).positive j){F.args.levels}).subst (F.args.params.liftN _)) (F.choices s c j)
variable {I : Inductive ζ ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
theorem premise_binders_are (declared : (E.get F.args.head).block = I) (shows_ : ∀ j, Shows (F.choices s c j)) : F.caseTele E s c = premise_binders I F s c := by
  subst declared
  exact congrArg (_ ++ Lifting.tele ·) (funext fun j => (shows_ j).read)
theorem lifting_tele_alike {k : Nat} {one other : Fin k → Lifting ζ ℓ n} (same : ∀ j, (one j).type = (other j).type ∧ (one j).predicate = (other j).predicate) : Lifting.tele one = Lifting.tele other := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Lifting.tele]; rw [ih fun j => same j.castSucc]; simp only [Lifting.subst, same]
theorem premise_binders_alike (same : SameAim F F') (alike : ∀ j, Alike (F.choices s c j) (F'.choices s c j)) : premise_binders I F s c = premise_binders I F' s c := by
  unfold premise_binders
  rw [same.args]
  exact congrArg (_ ++ ·) (lifting_tele_alike fun j => shown_alike (alike j) (same.subst _) _)
/-- A premise in an order of its own, as MetaLean asks for it. -/
def premise (I : Inductive ζ ι) (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {size hopes : Nat} (laid : Laid (ι.ctors s c) size hopes) (shown : Expr ζ ℓ n) : Expr ζ ℓ n := (premise_binders I F s c).lam (laid.body shown)
section
variable {size hopes : Nat} {laid : Laid (ι.ctors s c) size hopes} {one : Expr ζ ℓ n}
theorem Laid.of_each {χ : CtorSig} {laid : Laid χ size hopes} {X Y : Type} (g : X → Y) {fs : Fin χ.nfields → X} {xs : Fin χ.nposFields → X} (place : Fin size) : g (laid.of fs xs place) = laid.of (fun f => g (fs f)) (fun j => g (xs j)) place := by
  unfold Laid.of; cases laid.place place <;> rfl
theorem premise_subst {σ : Subst ζ ℓ n m} : (premise I F s c laid one).subst σ = premise I (F.subst σ) s c laid (one.subst σ) := by
  have split : ∀ {k : Nat} {G : Eliminator ζ ℓ k ι} {body : Expr ζ ℓ _}, (premise_binders I G s c).lam body = ((I.ctors s c).ordinaryFieldTele G.args.levels G.args.params).lam (Ctx.lam body (Lifting.tele fun j => shown (G.subst (Subst.wkN _)) ((((I.ctors s c).positive j){G.args.levels}).subst (G.args.params.liftN _)) (G.choices s c j))) := fun {_ _ _} => by
    rw [premise_binders, Ctx.lam, Tele.foldr_append]
  rw [premise, premise, split, split, Ctx.lam_subst, Ctx.lam_subst, Lifting.tele_subst]
  refine congrArg₂ (fun body Δ => Ctx.lam body Δ) (congrArg₂ (fun body Δ => Ctx.lam body Δ) ?_ (congrArg Lifting.tele (funext fun j => ?_))) (Ctor.ordinaryFieldTeleAux_subst ..)
  · rw [Laid.body, Expr.subst_apps, Expr.subst_apps, Expr.wkN_subst, Expr.wkN_subst]
    refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext fun place => ?_) (funext fun own => Subst.liftN_var _ _)
    refine (Laid.of_each _ _).trans (congrFun (congrArg₂ laid.of (Expr.boundVars_subst σ _ _) (funext fun j => Subst.liftN_var _ _)) place)
  · rw [shown_subst, PosField.subst_subst, Eliminator.wkN_subst, Subst.liftN_comp]
theorem premise_instL (put_ : Param ℓ → Metalean.Level ℓ') : (premise I F s c laid one){put_} = premise I F{put_} s c laid (one{put_}) := by
  rw [premise, Ctx.lam_instL, premise_binders, Ctx.instL_append, Ctor.ordinaryFieldTeleAux_instL, Lifting.tele_instL]
  refine congrArg₂ (fun body Δ => Ctx.lam body Δ) ?_ (congrArg₂ (fun Δ (Ξ : Ctx ζ ℓ' _ _) => Tele.append Δ Ξ) rfl (congrArg Lifting.tele (funext fun j => ?_)))
  · rw [Laid.body, Expr.instL_apps, Expr.instL_apps, Expr.wkN_instL, Expr.wkN_instL]
    exact congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext fun place => Laid.of_each _ _) rfl
  · rw [shown_instL]; refine congrArg₂ (fun G field => shown G field _) ?_ ((PosField.instL_subst (ι := ι) ..).trans (congrArg₂ PosField.subst (Subst.instL_liftN ..) (PosField.instL_instL (ι := ι) ..)))
    simp
theorem premise_map (within : ζ ≤ ζ') : (premise I F s c laid one).map within = premise (I.map within) (F.map within) s c laid (one.map within) := by
  rw [premise, Ctx.map_lam, premise_binders, Ctx.map_append, Ctor.ordinaryFieldTeleAux_map, Lifting.tele_map]
  refine congrArg₂ (fun body Δ => Ctx.lam body Δ) ?_ (congrArg₂ (fun Δ (Ξ : Ctx ζ' ℓ _ _) => Tele.append Δ Ξ) rfl (congrArg Lifting.tele (funext fun j => ?_)))
  · rw [Laid.body, Expr.map_apps, Expr.map_apps, Expr.map_wkN, Expr.map_wkN]
    exact congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext fun place => Laid.of_each _ _) rfl
  · rw [shown_map]; simp; rfl
end

/-! ### That it fits -/

/-- What is to be shown of what stands at a positive field, given the others. -/
def owing (E : Env ζ) (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.ctors s c).nfields n) (j : Fin (ι.ctors s c).nposFields) (x : Expr ζ ℓ n) : Expr ζ ℓ n := ((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst x
/-- Seen from past all that a premise is given. -/
abbrev past (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Eliminator ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nposFields) ι := F.subst ((Subst.wkN (ι.ctors s c).nfields).comp (Subst.wkN (2 * (ι.ctors s c).nposFields)))
/-- A premise is given what the case holds, each of its type, and what is to be shown of each positive field. -/
theorem Framed.given (framed : Framed E Γ F) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let χ := ι.ctors s c
    let there := Γ ++ F.caseTele E s c
    E[Γ] ⊢ (F.caseTele E s c) ctx ∧ E[there] ⊢ ok ∧
      (∀ f, E[there] ⊢ χ.caseOrdinary f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr (past F s c).args.levels (past F s c).args.params χ.caseOrdinary f) ∧
      (∀ j, E[there] ⊢ χ.casePositive j : ((E.get F.args.head).block.ctors s c).positiveFieldExpr (past F s c).args χ.caseOrdinary j) ∧
      ∀ j, E[there] ⊢ Laid.told n χ j : owing E (past F s c) s c χ.caseOrdinary j (χ.casePositive j) := by
  intro χ there
  have tele := (InductiveWF.caseTele_congr (F₁ := F) (F₂ := F) (s := s) (c := c) (Γ := Γ) (sane.entryWF F.args.head).block rfl rfl framed.params fun j =>
    (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good s c j rfl rfl framed.params framed.inputs rfl framed.motive (framed.choices s c j)).1).left
  have good_ : E[there] ⊢ ok := tele.appendCtxWF good
  have each := Eliminator.caseFields (Γ := Γ) (F := F) (E := E) (s := s) (c := c) (motive := fun e T => E[there] ⊢ e : T) good_.var
  rw [IndArgs.subst_subst] at each
  refine ⟨tele, good_, each.1, each.2, fun j => ?_⟩
  have last := good_.var ((⟨2 * j.val + 1, by omega⟩ : Fin (2 * χ.nposFields)).natAdd (n + χ.nfields))
  change E[_] ⊢ _ : Ctx.get _ (Γ ++ (_ ++ Lifting.tele (F.field E s c))) at last
  rw [← Tele.append_assoc, Ctx.get_append_right, (Lifting.tele_proj _ j).2] at last
  refine (congrArg (Defeq E _ _ _) ?_).mp last
  have seen : (Subst.liftN ((Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nposFields))) χ.nfields).comp (Fin.append Subst.id χ.caseOrdinary) = (Subst.wkN (2 * χ.nposFields) : Subst ζ ℓ (n + χ.nfields) _) := by
    rw [Subst.liftN_comp_append, Subst.comp_id]
    funext v
    induction v using Fin.addCases with
    | left v => rw [Fin.append_left]; rfl
    | right f => rw [Fin.append_right]; rfl
  rw [owing, ← Eliminator.field_subst, Lifting.subst_subst, seen, Lifting.subst_predicate, Lifting.subst_predicate, Expr.subst_rename, Expr.inst, Expr.subst_subst]
  refine congrArg (Expr.subst · _) (funext fun v => ?_)
  have next : ∀ {k : Nat} {i : Fin k}, (Expr.var i : Expr ζ ℓ k).wk = .var i.castSucc := fun {_ _} => by simp [Expr.wk, Expr.wkFrom]
  induction v using Fin.lastCases with
  | last => change Expr.rename _ (Subst.lift _ _) = Expr.subst _ (Subst.lift _ _); rw [Subst.lift_last, Subst.lift_last]; exact (Subst.extend_last _ _).symm
  | cast v => change Expr.rename _ (Subst.lift _ _) = Expr.subst _ (Subst.lift _ _); rw [Subst.lift_castSucc, Subst.lift_castSucc, Expr.wk_subst_extend, Expr.subst_id]; exact (congrArg (Expr.rename _) next).trans rfl
#print axioms Framed.given
end Language.Kernel
