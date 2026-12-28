/- Types of MetaLean whose cases hold nothing, or one value of the type itself: the truths, the counts, texts. -/
import sound
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- A type that every environment of MetaLean may declare, as it names no other. -/
structure Declarable where
  sig : IndSig
  block (ζ : Sigs) : Inductive ζ sig
  right : ∀ {ζ : Sigs} (E : Env ζ), E ⊢ ok → InductiveWF E (block ζ)
  still : ∀ {ζ ζ' : Sigs} (within : ζ ≤ ζ'), (block ζ).map within = block ζ'
/-- Such a type: how many level parameters it has, its cases, which of them hold a value, and the level it lies in. -/
structure Chain where
  levels : Nat
  cases : Nat
  holds : Fin cases → Bool
  level : Metalean.Level levels
namespace Chain
variable (chain : Chain)
/-- A type of one case that holds nothing. -/
def lone : Bool := decide (chain.cases = 1 ∧ ∀ case, chain.holds case = false)
@[reducible] def sig : IndSig where
  nlevels := chain.levels
  nparams := 0
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := 0
  nctors _ := chain.cases
  ctors _ case := ⟨0, (chain.holds case).toNat⟩
  isImpredicative := false
  isK := false
  hasProjections := #v[chain.lone]
  hasEta := #v[chain.lone]
  hasLargeElim := decide (Metalean.Level.one ≤ chain.level) || decide (chain.cases = 0) || chain.lone
  fields _ _ _ := .leaf 0
def block (ζ : Sigs) : Inductive ζ chain.sig where
  params := .nil
  inputs := nofun
  inputLevels := nofun
  indices _ := .nil
  level := chain.level
  ctors _ _ := { ordinary := nofun, positive := fun _ => .leaf nofun, targetIndices := nofun }
theorem lone_empty {chain : Chain} (lone : chain.lone = true) (case : Fin chain.cases) : IsEmpty (Fin (chain.holds case).toNat) := by
  rw [(of_decide_eq_true lone).2 case]; exact Fin.isEmpty
theorem block_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (chain.block ζ) where
  flags := {
    impredicative := nofun
    k := nofun
    projections := fun s is => by
      obtain rfl := Fin.eq_zero s
      exact ⟨nofun, (of_decide_eq_true (show chain.lone = true from is)).1, rfl⟩
    eta := fun s is => by
      obtain rfl := Fin.eq_zero s
      exact ⟨is, fun _ c j => (lone_empty (show chain.lone = true from is) c).elim j⟩
    largeElim := fun is => by
      refine ⟨nofun, ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at is
      rcases is with (is | is) | is
      · exact .inl is
      · exact .inr ⟨rfl, fun _ => .inl is⟩
      · exact .inr ⟨rfl, fun s => .inr (.inl (by obtain rfl := Fin.eq_zero s; exact is))⟩ }
  params := .nil
  inputs := nofun
  indices _ := .nil
  ctors _ _ := {
    ordinary := nofun
    positive := fun _ => .leaf nofun
    levelOK := fun _ => .inr (by simp [block, PosField.level])
    targetIndices := nofun }
/-- It is taken apart into every level where it lies in no Prop, or has no case, or one that holds nothing. -/
theorem large {ζ : Sigs} (E : Env ζ) (is : Metalean.Level.one ≤ chain.level ∨ chain.cases = 0 ∨ chain.lone = true) : (chain.block ζ).LargeElim E := by
  refine ⟨by simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto, ?_⟩
  rcases is with is | is | is
  · exact .inr is
  · exact .inl ⟨rfl, fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ _ => nofun, fun _ c => absurd c.isLt (by simp [is])⟩
  · refine .inl ⟨rfl, fun _ a b => Fin.ext (by have := (of_decide_eq_true is).1; have := a.isLt; have := b.isLt; simp only at *; omega), fun _ c j => (lone_empty is c).elim j, fun s c => .inl ⟨by obtain rfl := Fin.eq_zero s; exact is, rfl⟩, fun _ _ => nofun, fun _ c j => (lone_empty is c).elim j⟩
theorem block_map {ζ ζ' : Sigs} (within : ζ ≤ ζ') : (chain.block ζ).map within = chain.block ζ' := by
  simp only [block, Inductive.map, Ctor.map]
  congr 1
  · funext i; exact i.elim0
  · funext _ _; congr 1
    · funext i; exact i.elim0
    · funext _; simp only [PosField.map]; congr 1; funext i; exact i.elim0
    · funext i; exact i.elim0

/-! ### Its words, wherever it is declared -/

variable {chain} {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
def args (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) : IndArgs ζ ℓ n chain.sig := ⟨η, levels, nofun, nofun⟩
/-- The type. -/
def kind (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) : Expr ζ ℓ n := (args η levels).ind 0 nofun
/-- A case, given what it holds. -/
def made (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (case : Fin chain.cases) (held : Fin (chain.holds case).toNat → Expr ζ ℓ n) : Expr ζ ℓ n := (args η levels).ctor 0 case nofun held
/-- A value taken apart: what is to be shown of each, and what shows it at each case. -/
def elimination (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin chain.cases → Expr ζ ℓ n) : Eliminator ζ ℓ n chain.sig :=
  ⟨args η levels, nofun, nofun, nofun, into, fun _ => motive, fun _ => minors, fun _ _ _ => .leaf⟩
def taken (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin chain.cases → Expr ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := (elimination η levels into motive minors).apply 0 nofun of
theorem none_is {α : Fin 0 → Sort _} {f g : (i : Fin 0) → α i} : f = g := funext fun i => i.elim0
theorem args_subst {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {σ : Subst ζ ℓ n m} : (args η levels).subst σ = args η levels := by
  simp only [args, IndArgs.subst]; congr 1 <;> exact none_is
@[simp] theorem kind_subst {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {σ : Subst ζ ℓ n m} : (kind η levels).subst σ = kind η levels := by
  rw [kind, IndArgs.ind_subst, args_subst]; exact congrArg _ none_is
@[simp] theorem kind_wk {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} : (kind η levels : Expr ζ ℓ n).wk = kind η levels := by rw [← Expr.subst_wk, kind_subst]
@[simp] theorem made_subst {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {case : Fin chain.cases} {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} :
    (made η levels case held).subst σ = made η levels case fun i => (held i).subst σ := by
  rw [made, IndArgs.ctor_subst, args_subst]; exact congrArg (fun f => IndArgs.ctor _ _ _ f _) none_is
theorem elimination_subst {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {into : Metalean.Level ℓ} {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} :
    (elimination η levels into motive minors).subst σ = elimination η levels into (motive.subst σ) fun case => (minors case).subst σ := by
  simp only [elimination, Eliminator.subst, args_subst]
  congr 1 <;> exact none_is
@[simp] theorem taken_subst {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} :
    (taken η levels into motive minors of).subst σ = taken η levels into (motive.subst σ) (fun case => (minors case).subst σ) (of.subst σ) := by
  rw [taken, Eliminator.apply_subst, elimination_subst]; exact congrArg (fun f => Eliminator.apply _ _ f _) none_is

variable {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n}
theorem kind_typed (at_ : (E.get η).block = chain.block ζ) : E[Γ] ⊢ kind η levels : .sort chain.level{levels} := by
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels) (a₂ := args η levels) (s := 0) (is₁ := nofun) (is₂ := nofun) rfl rfl (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  rwa [show (args η levels : IndArgs ζ ℓ n chain.sig).head = η from rfl, at_] at this
theorem holds_is (at_ : (E.get η).block = chain.block ζ) {case : Fin chain.cases} {i : Fin (chain.holds case).toNat} : ((E.get η).block.ctors 0 case).positiveFieldExpr (args η levels) (nofun : Fin 0 → Expr ζ ℓ n) i = kind η levels := by
  rw [at_]; exact congrArg _ none_is
theorem args_same : E[Γ] ⊢ (args η levels) ≡ (args η levels) args := ⟨rfl, rfl, fun i => i.elim0, fun i => i.elim0⟩
theorem made_congruent (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {case : Fin chain.cases} {held held' : Fin (chain.holds case).toNat → Expr ζ ℓ n} (each : ∀ i, E[Γ] ⊢ held i ≡ held' i : kind η levels) :
    E[Γ] ⊢ made η levels case held ≡ made η levels case held' : kind η levels := by
  have := Defeq.ctor_congr (s := 0) (c := case) (fds₁ := fun i : Fin 0 => i.elim0) (fds₂ := fun i : Fin 0 => i.elim0) sane (.id good) (args_same (η := η) (levels := levels)) (fun i => i.elim0) (fun i => by rw [show (args η levels : IndArgs ζ ℓ n chain.sig).head = η from rfl, show (fun i : Fin 0 => i.elim0 : Fin 0 → Expr ζ ℓ n) = nofun from none_is, holds_is at_]; exact each i)
  rw [show IndArgs.ind _ _ _ = (kind η levels : Expr ζ ℓ n) from congrArg _ none_is] at this
  convert this using 1 <;> exact congrArg (fun f => IndArgs.ctor _ _ _ f _) none_is
theorem made_inverted (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {case : Fin chain.cases} {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ made η levels case held : A) (i) : E[Γ] ⊢ held i : kind η levels := by
  have := (Defeq.ctor_typed sane good typed).2.2.2 i
  rwa [show (args η levels : IndArgs ζ ℓ n chain.sig).head = η from rfl, show (fun f => _ : Fin 0 → Expr ζ ℓ n) = nofun from none_is, holds_is at_] at this
/-- What shows it at a case: for what the case holds and what is shown of that, what is to be shown of the case. -/
def asks (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (motive : Expr ζ ℓ n) (case : Fin chain.cases) : Expr ζ ℓ n :=
  if chain.holds case then .forallE (kind η levels) (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (made η levels case fun _ => .var (Fin.last n).castSucc))) else .app motive (made η levels case fun _ => .prop)
theorem subst_still {e : Expr ζ ℓ n} : e.subst (Subst.wkN 0) = e := (Expr.wkN_eq_subst e 0).symm
theorem subst_twice {e : Expr ζ ℓ n} {count : Nat} : e.subst ((Subst.wkN 0).comp (Subst.wkN count)) = e.wkN count := by rw [← Expr.subst_subst, subst_still]; exact (Expr.wkN_eq_subst e count).symm
theorem asks_opened (count : Nat) (low : count ≤ 1) (kind motive : Expr ζ ℓ n) (lifting : Lifting ζ ℓ (n + 0)) (type : lifting.type = kind) (predicate : lifting.predicate = .app motive.wk (.var (Fin.last n)))
    (of : {m : Nat} → (Fin count → Expr ζ ℓ m) → Expr ζ ℓ m) :
    Ctx.pi (.app (motive.subst ((Subst.wkN 0).comp (Subst.wkN (2 * count)))) (of fun j => .var (Fin.natAdd (n + 0) (⟨2 * j.val, by omega⟩ : Fin (2 * count))))) ((.nil : Ctx ζ ℓ n (n + 0)) ++ Lifting.tele fun _ : Fin count => lifting) =
      if count = 1 then .forallE kind (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (of fun _ => .var (Fin.last n).castSucc))) else .app motive (of fun _ => .prop) := by
  subst type
  match count, low with
  | 0, _ =>
    simp only [Lifting.tele, Tele.append_nil, Nat.mul_zero, subst_twice]
    exact congrArg (Expr.app motive) (congrArg of none_is)
  | 1, _ =>
    simp only [Lifting.tele, Lifting.subst, predicate, subst_twice, ↓reduceIte]
    simp only [Tele.append_snoc, Tele.append_nil, Ctx.pi, Tele.foldr, Expr.subst, Nat.mul_zero]
    rw [Expr.wk_subst_lift, subst_still, subst_still, show (Subst.wkN 0 : Subst ζ ℓ n (n + 0)).lift (Fin.last n) = .var (Fin.last n) from Subst.lift_last _]
    have same : (fun j : Fin 1 => (.var (Fin.natAdd (n + 0) (⟨2 * j.val, by omega⟩ : Fin (2 * 1))) : Expr ζ ℓ (n + 2))) = fun _ => .var (Fin.last n).castSucc := funext fun i => by obtain rfl := Fin.eq_zero i; rfl
    exact congrArg (fun held : Fin 1 → Expr ζ ℓ (n + 2) => Expr.forallE lifting.type (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (of held)))) same
theorem field_is (at_ : (E.get η).block = chain.block ζ) {into : Metalean.Level ℓ} {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {case : Fin chain.cases} :
    Eliminator.field E (elimination η levels into motive minors) 0 case = fun _ => .ofEliminator ((elimination η levels into motive minors).subst (Subst.wkN 0)) 0 nofun := by
  funext i
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels into motive minors).args.head = η from rfl, at_]
  exact congrArg _ none_is
theorem asks_is (at_ : (E.get η).block = chain.block ζ) {into : Metalean.Level ℓ} {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {case : Fin chain.cases} : (elimination η levels into motive minors).caseFnType E 0 case = asks η levels motive case := by
  have := asks_opened (chain.holds case).toNat (by cases chain.holds case <;> simp) (kind η levels) motive (.ofEliminator ((elimination η levels into motive minors).subst (Subst.wkN 0)) 0 nofun) (by change ((args η levels).subst (Subst.wkN 0)).ind 0 _ = _; rw [args_subst]; exact congrArg _ none_is) (by simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult, subst_still]; rfl) (made η levels case)
  refine Eq.trans ?_ (this.trans ?_)
  · simp only [Eliminator.caseFnType, Eliminator.caseTele, Eliminator.caseType, Eliminator.iotaType]
    rw [field_is at_]
    refine congrArg₂ (fun body fields => Ctx.pi body (fields ++ _)) ?_ ?_
    · simp only [Inductive.motiveResult, elimination, Eliminator.subst, made]
      refine congrArg _ ?_
      rw [args_subst]; exact congrArg (fun f => IndArgs.ctor _ _ _ f _) none_is
    · rfl
  · simp [asks]

theorem choices_same {into : Metalean.Level ℓ} {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} (at_ : (E.get η).block = chain.block ζ) (s c j) :
    E[Γ ++ ((E.get (elimination η levels into motive minors).args.head).block.ctors s c).ordinaryFieldTele (elimination η levels into motive minors).args.levels (elimination η levels into motive minors).args.params] ⊢
      [(elimination η levels into motive minors).subst (Subst.wkN _); (elimination η levels into motive minors).args.posField E s c j] (elimination η levels into motive minors).choices s c j ≡
      [(elimination η levels into motive minors).subst (Subst.wkN _); (elimination η levels into motive minors).args.posField E s c j] (elimination η levels into motive minors).choices s c j := by
  rw [IndArgs.posField, show (elimination η levels into motive minors).args.head = η from rfl, at_]
  exact .leaf
theorem motive_is (at_ : (E.get η).block = chain.block ζ) {into : Metalean.Level ℓ} {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {s} : (elimination η levels into motive minors).motiveType s E = .forallE (kind η levels) (.sort into) := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, show (elimination η levels into motive minors).args.head = η from rfl, at_]
  change Expr.forallE (((args η levels).subst (Subst.wkN 0)).ind 0 _) _ = _
  rw [args_subst]; exact congrArg (fun is => Expr.forallE (IndArgs.ind _ _ is) _) none_is
/-- What a value is taken apart with. -/
structure Takes (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin chain.cases → Expr ζ ℓ n) : Prop where
  allowed : (chain.block ζ).RecAllowed E into
  what : E[Γ] ⊢ motive : .forallE (kind η levels) (.sort into)
  minors : ∀ case, E[Γ] ⊢ minors case : asks η levels motive case
variable {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n}
theorem taken_typed (at_ : (E.get η).block = chain.block ζ) (takes : Takes E Γ η levels into motive minors) (of_ : E[Γ] ⊢ of : kind η levels) : E[Γ] ⊢ taken η levels into motive minors of : .app motive of := by
  rw [show taken η levels into motive minors of = (elimination η levels into motive minors).apply 0 (fun i => i.elim0) of from congrArg (fun is => Eliminator.apply _ _ is _) none_is]
  exact Defeq.recr (F₁ := elimination η levels into motive minors) (F₂ := elimination η levels into motive minors) (s := 0) (is₁ := fun i => i.elim0) (is₂ := fun i => i.elim0) args_same rfl (fun i => i.elim0) (fun i => i.elim0) rfl (by rw [show (elimination η levels into motive minors).args.head = η from rfl, at_]; exact takes.allowed)
    (fun _ => by rw [motive_is at_]; exact takes.what) (fun s c => by obtain rfl := Fin.eq_zero s; rw [asks_is at_]; exact takes.minors c) (choices_same at_) (fun i => i.elim0) (by convert of_ using 1; exact congrArg _ none_is)
/-- It computes at each case to what shows it there, given what the case holds and that taken apart. -/
theorem taken_computes (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (takes : Takes E Γ η levels into motive minors) (large : (chain.block ζ).LargeElim E ∨ into = .zero) {case : Fin chain.cases} {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} (each : ∀ i, E[Γ] ⊢ held i : kind η levels) :
    E[Γ] ⊢ taken η levels into motive minors (made η levels case held) ≡ (minors case).apps (Fin.interleave held fun i => taken η levels into motive minors (held i)) : .app motive (made η levels case held) := by
  have head : (elimination η levels into motive minors).args.head = η := rfl
  have a := fun s => (motive_is at_ (s := s) (into := into) (motive := motive) (minors := minors)) ▸ takes.what
  have b : ∀ s c, E[Γ] ⊢ (elimination η levels into motive minors).minor s c : (elimination η levels into motive minors).caseFnType E s c := fun s c => by obtain rfl := Fin.eq_zero s; rw [asks_is at_]; exact takes.minors c
  have c : ∀ i, E[Γ] ⊢ held i : ((E.get (elimination η levels into motive minors).args.head).block.ctors 0 case).positiveFieldExpr (elimination η levels into motive minors).args (fun i => i.elim0) i := fun i => by
    convert each i using 1; exact (congrArg (fun f => Ctor.positiveFieldExpr _ (args η levels) f i) none_is).trans (holds_is at_)
  have allowed : (E.get (elimination η levels into motive minors).args.head).block.RecAllowed E into := by rw [head, at_]; exact takes.allowed
  have left := Eliminator.iotaLhs_hasType (F := elimination η levels into motive minors) (s := 0) (c := case) (fs := fun i => i.elim0) (xs := held) sane (.id good) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) (fun i => i.elim0) c
  have right := Eliminator.iotaRhs_hasType (F := elimination η levels into motive minors) (s := 0) (c := case) (fs := fun i => i.elim0) (xs := held) sane good (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) (fun i => i.elim0) c
  have type_is : (elimination η levels into motive minors).iotaType E 0 case (fun i => i.elim0) held = .app motive (made η levels case held) := congrArg (fun f => Expr.app motive (IndArgs.ctor _ _ _ f _)) none_is
  have left_is : (elimination η levels into motive minors).iotaLhs E 0 case (fun i => i.elim0) held = taken η levels into motive minors (made η levels case held) := congrArg₂ (fun is f => Eliminator.apply _ _ is (IndArgs.ctor _ _ _ f _)) none_is none_is
  have right_is : (elimination η levels into motive minors).iotaRhs E 0 case (fun i => i.elim0) held = (minors case).apps (Fin.interleave held fun i => taken η levels into motive minors (held i)) := by
    rw [Eliminator.iotaRhs]
    refine congrArg (fun hypotheses => Expr.apps _ (Fin.interleave held hypotheses)) (funext fun i => ?_)
    rw [Eliminator.iotaIH, field_is at_]
    have value : (Lifting.ofEliminator ((elimination η levels into motive minors).subst (Subst.wkN 0)) 0 nofun).value = taken η levels into (motive.wkN 0).wk (fun case => ((minors case).wkN 0).wk) (.var (Fin.last (n + 0))) := by
      simp only [Lifting.ofEliminator, elimination_subst, subst_still, Expr.subst_wk]
      exact congrArg (fun is => Eliminator.apply (elimination η levels into motive.wk fun case => (minors case).wk) 0 is (.var (Fin.last n))) none_is
    change ((Lifting.value _).subst _).inst _ = _
    rw [value, taken_subst, Expr.inst, taken_subst]
    simp only [Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.wkN_subst_append, Expr.subst_id, Expr.subst, Subst.lift_last, Subst.extend_last]
  have shown := takes.what.app (made_congruent at_ sane good each)
  rw [type_is, left_is] at left
  rw [type_is, right_is] at right
  rcases large with large | rfl
  · have := Defeq.iota (F := elimination η levels into motive minors) (s := 0) (c := case) (fds := fun i => i.elim0) (posFds := held) (by rw [head, at_]; exact large) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) a b (choices_same at_) (fun i => i.elim0) c (by rw [type_is]; exact shown) (by rw [type_is, left_is]; exact left) (by rw [type_is, right_is]; exact right)
    rwa [type_is, left_is, right_is] at this
  · exact .proofIrrel shown left right

/-! ### Its recursor, a function of what is to be shown, of what shows it at each case, and of a value -/

/-- A case as a function of what it holds. -/
def word (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (case : Fin chain.cases) : Expr ζ ℓ n := if chain.holds case then .lam (kind η levels) (made η levels case fun _ => .var (Fin.last n)) else made η levels case fun _ => .prop
/-- What shows it at a case, where the case is a function of what it holds. -/
def asked (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (motive : Expr ζ ℓ n) (case : Fin chain.cases) : Expr ζ ℓ n :=
  if chain.holds case then .forallE (kind η levels) (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (.app (word η levels case) (.var (Fin.last n).castSucc)))) else .app motive (word η levels case)
/-- These for the cases, each a type over what is to be shown. -/
def telescope (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) : Ctx ζ ℓ (n + 1) (n + 1 + chain.cases) := .ofTypes (asked η levels (.var (Fin.last n)))
/-- A function of what is to be shown and of what shows it at each case. -/
def over (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (body : Expr ζ ℓ (n + 1 + chain.cases)) : Expr ζ ℓ n := .lam (.forallE (kind η levels) (.sort into)) ((telescope η levels).lam body)
def over_type (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (type : Expr ζ ℓ (n + 1 + chain.cases)) : Expr ζ ℓ n := .forallE (.forallE (kind η levels) (.sort into)) ((telescope η levels).pi type)
/-- These two given. -/
def both (motive : Expr ζ ℓ n) (minors : Fin chain.cases → Expr ζ ℓ n) : Subst ζ ℓ (n + 1 + chain.cases) n := Fin.append (Subst.id.extend motive) minors
/-- A function as it is written, given this, is its body at it. -/
theorem lambda_applied (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain argument A : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} (typed : E[Γ] ⊢ .app (.lam domain body) argument : A) : E[Γ] ⊢ .app (.lam domain body) argument ≡ body.inst argument : A := by
  obtain ⟨_, _, f_, a_, _⟩ := Defeq.app_inv typed
  obtain ⟨_, _, body_, same⟩ := Defeq.lam_inv f_
  have is := body_.beta_inst ((same.forallE_inj sane good).1.conv a_)
  exact (is.left.uniqTy sane good typed).conv is
theorem var_wk {i : Fin n} : (Expr.var i : Expr ζ ℓ n).wk = .var i.castSucc := by simp [Expr.wk, Expr.wkFrom]
theorem function_wk {kind : Expr ζ ℓ n} : (Expr.forallE kind (.sort into)).wk = .forallE kind.wk (.sort into) := by rw [← Expr.subst_wk, Expr.subst, Expr.subst_wk]; rfl
theorem holds_none {case : Fin chain.cases} (holds : ¬ chain.holds case = true) : IsEmpty (Fin (chain.holds case).toNat) := by rw [Bool.eq_false_iff.mpr holds]; exact Fin.isEmpty
theorem asks_subst {motive : Expr ζ ℓ n} {case : Fin chain.cases} {σ : Subst ζ ℓ n m} : (asks η levels motive case).subst σ = asks η levels (motive.subst σ) case := by
  unfold asks
  split
  · simp only [Expr.subst, kind_subst, made_subst, Expr.wk_subst_lift, Subst.lift_last, Subst.lift_castSucc, var_wk]
  · simp only [Expr.subst, made_subst]
theorem asks_typed (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (what : E[Γ] ⊢ motive : .forallE (kind η levels) (.sort into)) (case : Fin chain.cases) : E[Γ] ⊢ asks η levels motive case typ := by
  unfold asks
  split
  · have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
    have good_ := good.snoc ⟨_, k_⟩
    have what_ : E[Γ.snoc (kind η levels)] ⊢ motive.wk : .forallE (kind η levels) (.sort into) := by simpa only [function_wk, kind_wk] using what.wk (kind η levels)
    have one := what_.app (a := .var (Fin.last n)) (a₂ := .var (Fin.last n)) (by simpa only [kind_wk] using k_.varLast)
    have what__ : E[(Γ.snoc (kind η levels)).snoc (.app motive.wk (.var (Fin.last n)))] ⊢ motive.wk.wk : .forallE (kind η levels) (.sort into) := by simpa only [function_wk, kind_wk] using what_.wk (.app motive.wk (.var (Fin.last n)))
    have two := what__.app (made_congruent at_ sane (good_.snoc ⟨_, one⟩) (case := case) (held := fun _ => .var (Fin.last n).castSucc) (held' := fun _ => .var (Fin.last n).castSucc) (levels := levels) fun _ => by
      have := (k_.varLast).wk (.app motive.wk (.var (Fin.last n))); simpa only [var_wk, kind_wk] using this)
    exact ⟨_, .forallEDF k_ (.forallEDF one two two) (.forallEDF one two two)⟩
  · next holds =>
    exact ⟨_, what.app (made_congruent at_ sane good (case := case) (held := fun _ => .prop) (held' := fun _ => .prop) (levels := levels) fun i => (holds_none holds).elim i)⟩
theorem word_none {case : Fin chain.cases} (holds : chain.holds case = false) : (word η levels case : Expr ζ ℓ n) = made η levels case fun _ => .prop := ite_eq_right (by rw [holds]; decide)
@[simp] theorem word_subst {case : Fin chain.cases} {σ : Subst ζ ℓ n m} : (word η levels case).subst σ = word η levels case := by
  unfold word
  split
  · simp only [Expr.subst, kind_subst, made_subst, Subst.lift_last]
  · simp only [Expr.subst, made_subst]
theorem asked_subst {motive : Expr ζ ℓ n} {case : Fin chain.cases} {σ : Subst ζ ℓ n m} : (asked η levels motive case).subst σ = asked η levels (motive.subst σ) case := by
  unfold asked
  split <;> simp only [Expr.subst, kind_subst, word_subst, Expr.wk_subst_lift, Subst.lift_last, Subst.lift_castSucc, var_wk]
theorem asked_wkN {motive : Expr ζ ℓ n} {case : Fin chain.cases} {count : Nat} : (asked η levels motive case).wkN count = asked η levels (motive.wkN count) case := by
  rw [Expr.wkN_eq_subst, asked_subst, Expr.wkN_eq_subst]
theorem word_typed (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (case : Fin chain.cases) : E[Γ] ⊢ word η levels case : if chain.holds case then .forallE (kind η levels) (kind η levels) else kind η levels := by
  have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
  unfold word
  split
  · have good_ := good.snoc ⟨_, k_⟩
    have inner := made_congruent at_ sane good_ (case := case) (levels := levels) (held := fun _ => .var (Fin.last n)) (held' := fun _ => .var (Fin.last n)) fun _ => by simpa only [kind_wk] using k_.varLast
    have k_' := kind_typed (E := E) (Γ := Γ.snoc (kind η levels)) (η := η) (levels := levels) at_
    exact .lamDF k_ k_' k_' inner inner
  · next holds => exact made_congruent at_ sane good fun i => (holds_none holds).elim i
/-- Given what it holds, it is the case. -/
theorem word_applied (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {case : Fin chain.cases} (holds : chain.holds case = true) (of_ : E[Γ] ⊢ of : kind η levels) : E[Γ] ⊢ .app (word η levels case) of ≡ made η levels case fun _ => of : kind η levels := by
  have typed := word_typed (levels := levels) at_ sane good case
  rw [ite_eq_left holds] at typed
  have whole := typed.app of_
  rw [Expr.inst, kind_subst] at whole
  rw [word, ite_eq_left holds] at whole ⊢
  simpa only [Expr.inst, made_subst, Expr.subst, Subst.extend_last] using lambda_applied sane good whole
theorem asked_is (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (what : E[Γ] ⊢ motive : .forallE (kind η levels) (.sort into)) (case : Fin chain.cases) : ∃ u, E[Γ] ⊢ asked η levels motive case ≡ asks η levels motive case : .sort u := by
  unfold asked asks
  split
  · next holds =>
    have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
    have good_ := good.snoc ⟨_, k_⟩
    have what_ : E[Γ.snoc (kind η levels)] ⊢ motive.wk : .forallE (kind η levels) (.sort into) := by simpa only [function_wk, kind_wk] using what.wk (kind η levels)
    have one := what_.app (a := .var (Fin.last n)) (a₂ := .var (Fin.last n)) (by simpa only [kind_wk] using k_.varLast)
    have what__ : E[(Γ.snoc (kind η levels)).snoc (.app motive.wk (.var (Fin.last n)))] ⊢ motive.wk.wk : .forallE (kind η levels) (.sort into) := by simpa only [function_wk, kind_wk] using what_.wk (.app motive.wk (.var (Fin.last n)))
    have two := what__.app (word_applied at_ sane (good_.snoc ⟨_, one⟩) holds (of := .var (Fin.last n).castSucc) (by have := (k_.varLast).wk (.app motive.wk (.var (Fin.last n))); simpa only [var_wk, kind_wk] using this))
    exact ⟨_, .forallEDF k_ (.forallEDF one two two) (.forallEDF one two two)⟩
  · next holds =>
    rw [word, ite_eq_right holds]
    exact ⟨_, what.app (made_congruent at_ sane good fun i => (holds_none holds).elim i)⟩
/-- What is given for each fits. -/
theorem telescope_typed (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) : E[Γ.snoc (.forallE (kind η levels) (.sort into))] ⊢ (telescope η levels) ctx := by
  have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
  have f_ : E[Γ] ⊢ .forallE (kind η levels) (.sort into) : .sort _ := .forallEDF k_ .sortDF .sortDF
  exact .ofTypes fun case => let ⟨u, typed⟩ := asked_is at_ sane (good.snoc ⟨_, f_⟩) (motive := .var (Fin.last n)) (into := into) (by simpa only [function_wk, kind_wk] using f_.varLast) case; ⟨u, trivial, typed.left⟩
theorem minors_fit {minors : Fin chain.cases → Expr ζ ℓ n} (each : ∀ case, E[Γ] ⊢ minors case : asked η levels motive case) (p : Fin chain.cases) :
    E[Γ] ⊢ minors p : ((telescope η levels).proj p).subst (Fin.append (Subst.id.extend motive) fun previous => minors (previous.castLE p.isLt.le)) := by
  rw [telescope, Ctx.proj_ofEntries, Expr.wkN_subst_append, asked_subst]
  simpa using each p
/-- Such a function has its type. -/
theorem over_typed (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {body type : Expr ζ ℓ (n + 1 + chain.cases)} (typed : E[Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels] ⊢ body : type) :
    E[Γ] ⊢ over η levels into body : over_type η levels into type := by
  have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
  have inner := Ctx.lam_congr (telescope_typed at_ sane good) typed
  obtain ⟨_, t_⟩ := inner.regular
  exact .lamDF (.forallEDF k_ .sortDF .sortDF) t_ t_ inner inner
/-- Given these, it is its body at them. -/
theorem over_applied (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {body type : Expr ζ ℓ (n + 1 + chain.cases)} (typed : E[Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels] ⊢ body : type)
    (what : E[Γ] ⊢ motive : .forallE (kind η levels) (.sort into)) (each : ∀ case, E[Γ] ⊢ minors case : asked η levels motive case) :
    E[Γ] ⊢ ((over η levels into body).app motive).apps minors ≡ body.subst (both motive minors) : type.subst (both motive minors) := by
  have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
  have inner := Ctx.lam_congr (telescope_typed at_ sane good) typed
  have first := inner.beta_inst what
  have given_ : E[Γ] ⊢ Subst.id.extend motive ⊣ Γ.snoc (.forallE (kind η levels) (.sort into)) := SubstEq.extend (by simpa using what) (SubstWF.id good)
  have second := Ctx.lam_applyFamily given_ (telescope_typed at_ sane good) (minors_fit each) typed
  exact (Ctx.pi_applyFamily (Δ := telescope η levels) first (minors_fit each)).trans second
theorem apps_head : ∀ {count : Nat} {f : Expr ζ ℓ n} {xs : Fin count → Expr ζ ℓ n} {A}, E[Γ] ⊢ f.apps xs : A → ∃ F, E[Γ] ⊢ f : F := fun {count} => by
  induction count with
  | zero => exact fun typed => ⟨_, by simpa using typed⟩
  | succ count ih => intro f xs A typed; rw [Expr.apps_last] at typed; obtain ⟨_, _, typed, _⟩ := Defeq.app_inv typed; exact ih typed
/-- What a function of a telescope is given, where the whole has a type, fits the telescope. -/
theorem apps_inverted (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {k : Nat} {Δ : Ctx ζ ℓ m (m + k)} {σ : Subst ζ ℓ m n} {f : Expr ζ ℓ n} : ∀ {T : Expr ζ ℓ (m + k)} {xs : Fin k → Expr ζ ℓ n} {A : Expr ζ ℓ n}, E[Γ] ⊢ f : (Δ.pi T).subst σ → E[Γ] ⊢ f.apps xs : A →
    ∀ p, E[Γ] ⊢ xs p : (Δ.proj p).subst (Fin.append σ fun previous => xs (previous.castLE p.isLt.le)) := by
  induction Δ using Tele.addInduction with
  | nil => exact fun _ _ p => p.elim0
  | snoc k Δ t ih =>
    intro T xs A function_ typed
    rw [Expr.apps_last] at typed
    obtain ⟨_, _, inner, last_, _⟩ := Defeq.app_inv typed
    have early := ih (T := .forallE t T) function_ inner
    have there := Ctx.pi_applyFamily (Δ := Δ) (t := .forallE t T) function_ early
    intro p
    induction p using Fin.lastCases with
    | cast p => simpa using early p
    | last =>
      rw [Ctx.proj_last]
      exact (((inner.uniqTy sane good there).forallE_inj sane good).1).conv last_
/-- What such a function is given, where the whole has a type, is what it takes. -/
theorem over_inverted (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {f : Expr ζ ℓ n} {type : Expr ζ ℓ (n + 1 + chain.cases)} (function_ : E[Γ] ⊢ f : over_type η levels into type) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (f.app motive).apps minors : A) :
    E[Γ] ⊢ motive : .forallE (kind η levels) (.sort into) ∧ (∀ case, E[Γ] ⊢ minors case : asked η levels motive case) ∧ E[Γ] ⊢ (f.app motive).apps minors : type.subst (both motive minors) := by
  obtain ⟨_, first⟩ := apps_head typed
  obtain ⟨_, _, f_, m_, _⟩ := Defeq.app_inv first
  have what := (((f_.uniqTy sane good function_).forallE_inj sane good).1).conv m_
  have start := function_.app what
  have fit := apps_inverted (Δ := telescope η levels) (σ := Subst.id.extend motive) sane good start typed
  have all : ∀ case, E[Γ] ⊢ minors case : asked η levels motive case := fun case => by
    have := fit case
    rw [telescope, Ctx.proj_ofEntries, Expr.wkN_subst_append, asked_subst] at this
    simpa using this
  exact ⟨what, all, Ctx.pi_applyFamily (Δ := telescope η levels) start (minors_fit all)⟩

/-- What is to be shown, seen past what shows it at each case, and the last. -/
def motive_in (n cases : Nat) : Fin (n + 1 + cases) := (Fin.last n).castAdd cases
/-- The recursor: a value taken apart. -/
def recursor (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ n :=
  over η levels into (.lam (kind η levels) (taken η levels into (.var (motive_in n chain.cases).castSucc) (fun case => .var (Fin.natAdd (n + 1) case).castSucc) (.var (Fin.last _))))
def recursor_type (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ n :=
  over_type η levels into (.forallE (kind η levels) (.app (.var (motive_in n chain.cases).castSucc) (.var (Fin.last _))))
theorem over_context (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) : E[Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels] ⊢ ok :=
  (telescope_typed at_ sane good).appendCtxWF (good.snoc ⟨_, .forallEDF (kind_typed at_) .sortDF .sortDF⟩)
/-- The binders of such a function are what it takes. -/
theorem over_binders (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) :
    E[Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels] ⊢ .var (motive_in n chain.cases) : .forallE (kind η levels) (.sort into) ∧
    ∀ case, E[Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels] ⊢ .var (Fin.natAdd (n + 1) case) : asked η levels (.var (motive_in n chain.cases)) case := by
  have good_ := over_context (levels := levels) (into := into) at_ sane good
  constructor
  · have := good_.var (motive_in n chain.cases)
    rw [motive_in, Ctx.get_append, Ctx.get_last, function_wk, kind_wk, Expr.wkN_eq_subst, Expr.subst, kind_subst] at this
    exact this
  · intro case
    have := good_.var (Fin.natAdd (n + 1) case)
    rw [telescope, Ctx.get_append_ofTypes, Expr.wkN_eq_subst, asked_subst] at this
    exact this
theorem recursor_typed (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (allowed : (chain.block ζ).RecAllowed E into) : E[Γ] ⊢ recursor η levels into : recursor_type η levels into := by
  obtain ⟨what, each⟩ := over_binders (into := into) (levels := levels) at_ sane good
  have good_ := over_context (levels := levels) (into := into) at_ sane good
  have k_ := kind_typed (Γ := Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels) (levels := levels) at_
  have what_ := what.wk (kind η levels)
  simp only [function_wk, kind_wk, var_wk] at what_
  have inner := taken_typed at_ ⟨allowed, what_, fun case => by
    have := (each case).wk (kind η levels)
    rw [var_wk, ← Expr.subst_wk, asked_subst, Expr.subst_wk, var_wk] at this
    exact .defeqDF (asked_is at_ sane (good_.snoc ⟨_, k_⟩) what_ case).choose_spec this⟩ (by simpa only [kind_wk] using k_.varLast)
  obtain ⟨_, t_⟩ := inner.regular
  exact over_typed at_ sane good (.lamDF k_ t_ t_ inner inner)
theorem both_motive {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} : both motive minors (motive_in n chain.cases) = motive := by simp [both, motive_in]
theorem both_minor {motive : Expr ζ ℓ n} {minors : Fin chain.cases → Expr ζ ℓ n} {case : Fin chain.cases} : both motive minors (Fin.natAdd (n + 1) case) = minors case := by simp [both]
/-- Whatever of such a type is given to the recursor is taken apart. -/
theorem recursor_applied (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (takes : Takes E Γ η levels into motive minors) (of_ : E[Γ] ⊢ of : kind η levels) :
    E[Γ] ⊢ (((recursor η levels into).app motive).apps minors).app of ≡ taken η levels into motive minors of : .app motive of := by
  obtain ⟨what, each⟩ := over_binders (into := into) (levels := levels) at_ sane good
  have good_ := over_context (levels := levels) (into := into) at_ sane good
  have k_ := kind_typed (Γ := Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels) (levels := levels) at_
  have what_ := what.wk (kind η levels)
  simp only [function_wk, kind_wk, var_wk] at what_
  have inner := taken_typed at_ ⟨takes.allowed, what_, fun case => by
    have := (each case).wk (kind η levels)
    rw [var_wk, ← Expr.subst_wk, asked_subst, Expr.subst_wk, var_wk] at this
    exact .defeqDF (asked_is at_ sane (good_.snoc ⟨_, k_⟩) what_ case).choose_spec this⟩ (by simpa only [kind_wk] using k_.varLast)
  obtain ⟨_, t_⟩ := inner.regular
  have applied := over_applied at_ sane good (.lamDF k_ t_ t_ inner inner) takes.what fun case => .defeqDF (asked_is at_ sane good takes.what case).choose_spec.symm (takes.minors case)
  simp only [Expr.subst, kind_subst, taken_subst, Subst.lift_castSucc, Subst.lift_last, both_motive, both_minor] at applied
  have whole := applied.app of_
  have last := lambda_applied sane good whole.right
  rw [Expr.inst, taken_subst] at last
  simp only [Expr.wk_subst_extend, Expr.subst_id, Expr.subst, Subst.extend_last] at last
  have is := whole.trans last
  exact (is.right.uniqTy sane good (taken_typed at_ takes of_)).conv is

/-! ### What the recursor computes to, as a function of the same -/

/-- The recursor given what is to be shown and what shows it, both taken by the function it stands in, and this. -/
def again (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ (n + 1 + chain.cases + 1) :=
  (((recursor η levels into).app (.var (motive_in n chain.cases).castSucc)).apps fun case => .var (Fin.natAdd (n + 1) case).castSucc).app (.var (Fin.last _))
/-- What it computes to at a case. -/
def rule (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : Fin chain.cases) : Expr ζ ℓ n :=
  over η levels into (if chain.holds case then .lam (kind η levels) (.app (.app (.var (Fin.natAdd (n + 1) case).castSucc) (.var (Fin.last _))) (again η levels into)) else .var (Fin.natAdd (n + 1) case))
theorem over_subst {body : Expr ζ ℓ (n + 1 + chain.cases)} {σ : Subst ζ ℓ n m} : (over η levels into body).subst σ = over η levels into (body.subst (σ.lift.liftN chain.cases)) := by
  have lifts : Ctx.Lifts σ.lift (telescope (n := n) η levels) (telescope (n := m) η levels) (σ.lift.liftN chain.cases) := .substN (by
    rw [telescope, Ctx.ofTypes, Ctx.ofEntries_substN]
    exact congrArg Ctx.ofEntries (funext fun case => by
      rw [Expr.wkN_subst, asked_subst, Expr.subst, Subst.lift_last]))
  rw [over, Expr.subst, Expr.subst, kind_subst, Expr.subst]
  exact congrArg (Expr.lam _) (lifts.foldr Expr.lam (fun _ _ _ => rfl) body)
theorem lifted_motive {σ : Subst ζ ℓ n m} : σ.lift.liftN chain.cases (motive_in n chain.cases) = .var (motive_in m chain.cases) := by
  rw [motive_in, Subst.liftN_castAdd, Subst.lift_last, Expr.var_wkN]; rfl
theorem lifted_minor {σ : Subst ζ ℓ n m} {case : Fin chain.cases} : σ.lift.liftN chain.cases (Fin.natAdd (n + 1) case) = .var (Fin.natAdd (m + 1) case) := Subst.liftN_var _ _
@[simp] theorem recursor_subst {σ : Subst ζ ℓ n m} : (recursor η levels into).subst σ = recursor η levels into := by
  rw [recursor, over_subst, Expr.subst, kind_subst, taken_subst]
  simp only [Expr.subst, Subst.lift_castSucc, Subst.lift_last, lifted_motive, lifted_minor, var_wk]
  rfl
theorem apps_subst {f : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : ∀ {count : Nat} {xs : Fin count → Expr ζ ℓ n}, (f.apps xs).subst σ = (f.subst σ).apps fun i => (xs i).subst σ := fun {_} {xs} => Expr.apps_hom (Expr.subst σ) (fun _ _ => rfl) f xs
@[simp] theorem rule_subst {case : Fin chain.cases} {σ : Subst ζ ℓ n m} : (rule η levels into case).subst σ = rule η levels into case := by
  rw [rule, over_subst, rule]
  split
  · simp only [again, Expr.subst, kind_subst, apps_subst, recursor_subst, Subst.lift_castSucc, Subst.lift_last, lifted_motive, lifted_minor, var_wk]
  · simp only [Expr.subst, lifted_minor]
/-- The recursor computes at each case as its rule does, both given what is to be shown and what shows it, and what the case holds. -/
theorem recursor_computes (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (takes : Takes E Γ η levels into motive minors) (large : (chain.block ζ).LargeElim E ∨ into = .zero) {case : Fin chain.cases} {fields : List (Expr ζ ℓ n)} (long : fields.length = (chain.holds case).toNat)
    (each : ∀ field ∈ fields, E[Γ] ⊢ field : kind η levels) :
    ∃ A, E[Γ] ⊢ (((recursor η levels into).app motive).apps minors).app ((word η levels case).appList fields) ≡ (((rule η levels into case).app motive).apps minors).appList fields : A := by
  obtain ⟨what, minors_⟩ := over_binders (into := into) (levels := levels) at_ sane good
  by_cases holds : chain.holds case = true
  · obtain ⟨x, rfl⟩ : ∃ x, fields = [x] := List.length_eq_one_iff.mp (by rw [long, holds]; rfl)
    have x_ := each x (by simp)
    have good_ := over_context (levels := levels) (into := into) at_ sane good
    have k_ := kind_typed (Γ := Γ.snoc (.forallE (kind η levels) (.sort into)) ++ telescope (n := n) η levels) (levels := levels) at_
    have good' := good_.snoc ⟨_, k_⟩
    have what_ := what.wk (kind η levels)
    simp only [function_wk, kind_wk, var_wk] at what_
    have asked_ := fun case => by
      have := (minors_ case).wk (kind η levels)
      rwa [var_wk, ← Expr.subst_wk, asked_subst, Expr.subst_wk, var_wk] at this
    have inner : Takes E _ η levels into (.var (motive_in n chain.cases).castSucc) fun case => .var (Fin.natAdd (n + 1) case).castSucc := ⟨takes.allowed, what_, fun case => .defeqDF (asked_is at_ sane good' what_ case).choose_spec (asked_ case)⟩
    have last_ := k_.varLast
    rw [kind_wk] at last_
    have again_ := (recursor_applied at_ sane good' inner last_).left
    have minor_ := inner.minors case
    rw [asks, ite_eq_left holds] at minor_
    have body_ := minor_.app last_
    rw [Expr.inst, Expr.subst] at body_
    have body_ := body_.app (by simp only [Expr.subst, Expr.wk_subst_extend, Subst.extend_last]; exact again_)
    obtain ⟨_, t_⟩ := body_.regular
    have applied := over_applied at_ sane good (.lamDF k_ t_ t_ body_ body_) takes.what fun case => .defeqDF (asked_is at_ sane good takes.what case).choose_spec.symm (takes.minors case)
    simp only [Expr.subst, kind_subst] at applied
    have whole := applied.app x_
    have right := whole.trans (lambda_applied sane good whole.right)
    simp only [Expr.inst, Expr.subst, apps_subst, recursor_subst, Subst.lift_castSucc, Subst.lift_last, both_motive, both_minor, Expr.wk_subst_extend, Expr.subst_id, Subst.extend_last] at right
    have major := word_applied (levels := levels) at_ sane good holds x_
    have made_ := made_congruent (levels := levels) at_ sane good (case := case) (held := fun _ => x) (held' := fun _ => x) fun _ => x_
    have one := recursor_applied at_ sane good takes major.left
    have two := (recursor_applied at_ sane good takes made_).left
    obtain ⟨_, _, f_, _, _⟩ := Defeq.app_inv two
    obtain ⟨_, _, f_', m_', _⟩ := Defeq.app_inv one.left
    have same := f_'.app ((major.left.uniqTy sane good m_').conv major)
    have three := recursor_applied at_ sane good takes made_
    have four := taken_computes at_ sane good takes large (case := case) (held := fun _ => x) fun _ => x_
    have opened : (minors case).apps (Fin.interleave (fun _ : Fin (chain.holds case).toNat => x) fun _ => taken η levels into motive minors x) = ((minors case).app x).app (taken η levels into motive minors x) := by
      have : ∀ {count : Nat}, count = 1 → ∀ f y : Expr ζ ℓ n, f.apps (Fin.interleave (fun _ : Fin count => x) fun _ => y) = (f.app x).app y := by rintro _ rfl f y; rfl
      exact this (by rw [holds]; rfl) _ _
    rw [opened] at four
    have five := recursor_applied at_ sane good takes x_
    obtain ⟨_, _, g_, t_', _⟩ := Defeq.app_inv four.right
    have six := g_.app ((five.right.uniqTy sane good t_').conv five.symm)
    rw [rule, ite_eq_left holds]
    have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
    have final := join same (join three (join four (join six right.symm)))
    exact ⟨_, final⟩
  · obtain rfl : fields = [] := List.length_eq_zero_iff.mp (by rw [long, Bool.eq_false_iff.mpr holds]; rfl)
    have empty := holds_none holds
    have one := recursor_applied at_ sane good takes (of := made η levels case fun _ => .prop) (made_congruent at_ sane good fun i => empty.elim i)
    have two := taken_computes at_ sane good takes large (case := case) (held := fun _ => .prop) fun i => empty.elim i
    have three := over_applied at_ sane good (minors_ case) takes.what fun case => .defeqDF (asked_is at_ sane good takes.what case).choose_spec.symm (takes.minors case)
    rw [asked_subst, Expr.subst, Expr.subst, both_minor, both_motive, asked, ite_eq_right holds, word, ite_eq_right holds] at three
    rw [Expr.apps_eq_self_of_zero (by rw [Bool.eq_false_iff.mpr holds]; rfl)] at two
    rw [word, ite_eq_right holds, rule, ite_eq_right holds]
    exact ⟨_, (one.trans two).trans three.symm⟩
theorem sort_no_function (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {level : Metalean.Level ℓ} {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ .sort level ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, eval_eq E Γ (.sort _), eval_pi, pi, evaluate] at e
/-- The type is no function's. -/
theorem kind_no_function (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ kind η levels ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, kind, IndArgs.ind, eval_eq E Γ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e
/-- What has a type that is no function's is given nothing. -/
theorem stuck (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {rest : List (Expr ζ ℓ n)} {f T A : Expr ζ ℓ n} (never : ∀ domain body, ¬ E[Γ] ⊢ T ≡ .forallE domain body typ) (f_ : E[Γ] ⊢ f : T) (typed : E[Γ] ⊢ f.appList rest : A) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons one rest =>
    obtain ⟨_, inner⟩ := appList_head (f := .app f one) typed
    obtain ⟨_, _, f_', _⟩ := Defeq.app_inv inner
    exact (never _ _ (f_.uniqTy sane good f_')).elim
/-- What is given to a case, where the whole has a type, is what it holds, and the whole is of the type. -/
theorem word_inverted (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {case : Fin chain.cases} {fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (word η levels case).appList fields : A) :
    fields.length ≤ (chain.holds case).toNat ∧ (∀ field ∈ fields, E[Γ] ⊢ field : kind η levels) ∧ (fields.length = (chain.holds case).toNat → E[Γ] ⊢ (word η levels case).appList fields : kind η levels) := by
  have word_ := word_typed (levels := levels) at_ sane good case
  by_cases holds : chain.holds case = true
  · rw [ite_eq_left holds] at word_
    rw [holds]
    cases fields with
    | nil => exact ⟨Nat.zero_le _, by simp, by simp⟩
    | cons one rest =>
      obtain ⟨_, inner⟩ := appList_head (f := .app _ one) typed
      obtain ⟨_, _, f_', one_, _⟩ := Defeq.app_inv inner
      have one_ := (((f_'.uniqTy sane good word_).forallE_inj sane good).1).conv one_
      have whole := word_.app one_
      rw [Expr.inst, kind_subst] at whole
      obtain rfl := stuck sane good (fun _ _ => kind_no_function sane good) whole typed
      exact ⟨Nat.le_refl _, by simpa using one_, fun _ => whole⟩
  · rw [ite_eq_right holds] at word_
    obtain rfl := stuck sane good (fun _ _ => kind_no_function sane good) word_ typed
    exact ⟨Nat.zero_le _, by simp, fun _ => word_⟩

/-- A type of one case that holds nothing has no more values than that. -/
theorem eta (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lone : chain.lone = true) {case : Fin chain.cases} {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} (of_ : E[Γ] ⊢ of : kind η levels) : E[Γ] ⊢ of ≡ made η levels case held : kind η levels := by
  have structure_ : IsStructure chain.sig 0 case := {
    ctor_unique := fun d => Fin.ext (by have := (of_decide_eq_true lone).1; have := d.isLt; have := case.isLt; simp only at *; omega)
    no_indices := Fin.isEmpty
    enabled := lone
    no_recursive := fun j => (lone_empty lone case).elim j
    eta := lone }
  have empty := lone_empty lone case
  have is : structure_.rebuildTerm (args η levels) of = made η levels case held := congrArg₂ (fun f g => IndArgs.ctor (args η levels) 0 case f g) none_is (funext fun i => empty.elim i)
  have type_is : (args η levels : IndArgs ζ ℓ n chain.sig).ind 0 (fun i => i.elim0) = kind η levels := congrArg _ none_is
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels) (is := fun i => i.elim0) structure_ (fun i => i.elim0) (fun i => i.elim0) (type_is ▸ of_) (by rw [is, type_is]; exact made_congruent (levels := levels) (held := held) (held' := held) at_ sane good fun i => empty.elim i)
  rw [is, type_is] at this
  exact this.symm
#print axioms recursor_applied
/-- It names no other type. -/
def declarable (chain : Chain) : Declarable := ⟨chain.sig, chain.block, fun E _ => chain.block_wf E, chain.block_map⟩
end Chain

/-! ### An environment that declares as many as are asked for -/

namespace Declarable
/-- One more such type declared after all there are. -/
theorem declared_after (new : Declarable) {ζ : Sigs} {E : Env ζ} (since : Env.Prefix ClassicalEnv.E E) (axiomless : since.Forall (¬IsAxiom ·)) (sane : E ⊢ ok) : ∃ (ζ' : Sigs) (E' : Env ζ') (since : Env.Prefix ClassicalEnv.E E'), since.Forall (¬IsAxiom ·) ∧ E' ⊢ ok ∧
    ∃ (here : Head ζ' (.inductive new.sig)) (there : ∀ {ι}, Head ζ (.inductive ι) → Head ζ' (.inductive ι)), (E'.get here).block = new.block ζ' ∧ (∀ (other : Declarable) (η : Head ζ (.inductive other.sig)), (E.get η).block = other.block ζ → (E'.get (there η)).block = other.block ζ') ∧
      ∀ {ι} (η : Head ζ (.inductive ι)), (there η).position = η.position ∧ η.position < here.position :=
  ⟨_, E.snoc (.inductive (new.block ζ)), .step since, .step axiomless nofun, .snoc sane (.inductive (new.right E sane)), .here, .there, (congrArg Entry.block (Env.get_here E (.inductive (new.block ζ)))).trans (new.still _),
    fun other η is => (congrArg Entry.block (Env.get_there E (.inductive (new.block ζ)) η)).trans ((Entry.block_map _ _).trans ((congrArg (Inductive.map _) is).trans (other.still _))), fun η => ⟨rfl, η.position_lt⟩⟩
theorem declared {α : Type} (shape : α → Declarable) (all : List α) : ∃ (ζ : Sigs) (E : Env ζ) (since : Env.Prefix ClassicalEnv.E E), since.Forall (¬IsAxiom ·) ∧ E ⊢ ok ∧
    ∃ heads : (place : Fin all.length) → Head ζ (.inductive (shape all[place]).sig), (∀ place, (E.get (heads place)).block = (shape all[place]).block ζ) ∧ ∀ one other, (heads one).position = (heads other).position → one = other := by
  induction all with
  | nil => exact ⟨_, ClassicalEnv.E, .refl, .refl, ClassicalEnv.wf₇, fun place => place.elim0, fun place => place.elim0, fun place => place.elim0⟩
  | cons first rest ih =>
    obtain ⟨_, _, since, axiomless, sane, heads, each, apart⟩ := ih
    obtain ⟨ζ, E, since, axiomless, sane, here, there, here_, there_, places⟩ := declared_after (shape first) since axiomless sane
    refine ⟨ζ, E, since, axiomless, sane, Fin.cases here fun place => there (heads place), fun place => ?_, fun one other same => ?_⟩
    · cases place using Fin.cases with
      | zero => exact here_
      | succ place => exact there_ _ _ (each place)
    · have below := fun place => (places (heads place)).1 ▸ (places (heads place)).2
      cases one using Fin.cases with
      | zero => cases other using Fin.cases with
        | zero => rfl
        | succ other => exact absurd same.symm (Nat.ne_of_lt (below other))
      | succ one => cases other using Fin.cases with
        | zero => exact absurd same (Nat.ne_of_lt (below one))
        | succ other => exact congrArg Fin.succ (apart one other ((places _).1.symm.trans (same.trans (places _).1)))
#print axioms declared
end Declarable
end Language.Kernel
