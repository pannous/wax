/- Types of MetaLean with parameters and indices, whose cases hold values of types over these and values of the type itself, as many of each and in whatever order: a tree of branches. MetaLean takes the values of the type itself last, each with what is shown of it beside it; the words here take them where they stand, and what is shown of them after all of them. -/
import applied
import chains
import Metalean.Strengthening.Basic
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- Such a type by its counts: its level parameters, parameters, indices and cases; how many values of other types each case holds, how many of the type itself and how many in all, which of these stands at each place, and how many of the others stand before each of the type itself; the level it lies in, and whether it is a proposition that holds what lies above it. -/
structure Branching where
  levels : Nat
  params : Nat
  indices : Nat
  cases : Nat
  fields : Fin cases → Nat
  holds : Fin cases → Nat
  size : Fin cases → Nat
  turn (case : Fin cases) : Fin (size case) ≃ Fin (fields case) ⊕ Fin (holds case)
  /-- the values of other types stand in their own order -/
  early : ∀ case (one other : Fin (fields case)), one < other → (turn case).symm (.inl one) < (turn case).symm (.inl other)
  ahead (case : Fin cases) : Fin (holds case) → Nat
  ahead_low : ∀ case own, ahead case own ≤ fields case
  behind : ∀ case own (field : Fin (fields case)), field.val < ahead case own → (turn case).symm (.inl field) < (turn case).symm (.inr own)
  level : Metalean.Level levels
  above : Bool
namespace Branching
theorem var_fits {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {Δ : Ctx ζ ℓ 0 k} (whole : E[Δ] ⊢ ok) : E[Δ] ⊢ Expr.var ⊣ Δ := .id whole
theorem comp_wk {ζ : Sigs} {ℓ count n : Nat} {ps : Subst ζ ℓ count n} : ps.comp Subst.wk = fun p => (ps p).wk := funext fun _ => Expr.subst_wk _
theorem wkN_twice {ζ : Sigs} {ℓ n : Nat} {e : Expr ζ ℓ n} {one two : Nat} : e.subst ((Subst.wkN one).comp (Subst.wkN two)) = (e.wkN one).wkN two := by rw [← Expr.subst_subst, Expr.wkN_eq_subst _ two, Expr.wkN_eq_subst _ one]; rfl
open Chain (none_is function_wk)
variable (t : Branching)
/-- Where each of these stands. -/
def at_field {t : Branching} {case : Fin t.cases} (field : Fin (t.fields case)) : Fin (t.size case) := (t.turn case).symm (.inl field)
def at_own {t : Branching} {case : Fin t.cases} (own : Fin (t.holds case)) : Fin (t.size case) := (t.turn case).symm (.inr own)
/-- A type without indices, of one case that holds no value of the type. -/
def lone : Bool := decide (t.cases = 1 ∧ (∀ case, t.holds case = 0) ∧ t.above = false ∧ t.indices = 0)
@[reducible] def sig : IndSig where
  nlevels := t.levels
  nparams := t.params
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := t.indices
  nctors _ := t.cases
  ctors _ case := ⟨t.fields case, t.holds case⟩
  isImpredicative := t.above
  isK := false
  hasProjections := #v[t.lone]
  hasEta := #v[t.lone]
  hasLargeElim := !t.above && (decide (Metalean.Level.one ≤ t.level) || decide (t.cases = 0) || t.lone)
  fields _ _ _ := .leaf 0
/-- These parameters, and of so many values the first. -/
def given {ζ : Sigs} {ℓ params k n count : Nat} (ps : Subst ζ ℓ params n) (xs : Subst ζ ℓ k n) (low : count ≤ k) : Subst ζ ℓ (params + count) n := Fin.append ps fun before => xs (before.castLE low)
/-- What it says: the types of its parameters and of its indices, each over those before, and those of its fields over the parameters and the fields before, with their levels; and at which indices each value of the type itself lies, over the same, and each case, over all it holds. -/
structure Text (ζ : Sigs) where
  params : Ctx ζ t.levels 0 t.params
  indices : Ctx ζ t.levels t.params (t.params + t.indices)
  field (case : Fin t.cases) (place : Fin (t.fields case)) : Expr ζ t.levels (t.params + place)
  rank (case : Fin t.cases) (place : Fin (t.fields case)) : Metalean.Level t.levels
  aim (case : Fin t.cases) (own : Fin (t.holds case)) : Subst ζ t.levels t.indices (t.params + t.ahead case own)
  target (case : Fin t.cases) : Subst ζ t.levels t.indices (t.params + t.fields case)
variable {t} {ζ : Sigs}
namespace Text
variable (text : t.Text ζ)
/-- All the type is a function of. -/
def all : Ctx ζ t.levels 0 (t.params + t.indices) := text.params ++ text.indices
def block : Inductive ζ t.sig where
  params := text.params
  inputs := nofun
  inputLevels := nofun
  indices _ := text.indices
  level := t.level
  ctors _ case := { ordinary := fun place => ⟨text.field case place, text.rank case place⟩, positive := fun own => .leaf fun i => (text.aim case own i).subst (given (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) (t.ahead_low case own)), targetIndices := text.target case }
/-- The fields of a case that hold no value of the type, over the parameters. -/
def fields (case : Fin t.cases) (count : Nat) (low : count ≤ t.fields case) : Ctx ζ t.levels t.params (t.params + count) := .ofEntries fun place : Fin count => text.field case (place.castLE low)
/-- It is well said: each type has its level, and none lies above the type's own but where that is allowed. -/
structure Right (E : Env ζ) : Prop where
  params : E[text.params] ⊢ ok
  indices : E[text.params] ⊢ text.indices ctx
  field : ∀ case (place : Fin (t.fields case)), E[text.params ++ text.fields case place (Nat.le_of_lt place.isLt)] ⊢ text.field case place : .sort (text.rank case place)
  aims : ∀ case own, E[text.params ++ text.fields case _ (t.ahead_low case own)] ⊢ Fin.append (fun p => .var (p.castAdd _)) (text.aim case own) ⊣ text.all
  targets : ∀ case, E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var (p.castAdd _)) (text.target case) ⊣ text.all
  below : ∀ case (place : Fin (t.fields case)), text.rank case place ≤ t.level ∨ t.above = true
  above : t.above = true → t.level = .zero
variable {text}
theorem lone_empty (lone : t.lone = true) (case : Fin t.cases) : IsEmpty (Fin (t.holds case)) := by
  rw [(of_decide_eq_true lone).2.1 case]; exact Fin.isEmpty
/-- Where the parameters and the first of the fields go in a longer row. -/
theorem fields_early {E : Env ζ} {case : Fin t.cases} {count more : Nat} (low : count ≤ more) (all : more ≤ t.fields case) (good : E[text.params ++ text.fields case more all] ⊢ ok) : E[text.params ++ text.fields case more all] ⊢ given (fun p => .var (p.castAdd _)) (fun field : Fin more => .var (field.natAdd _)) low ⊣ text.params ++ text.fields case count (low.trans all) := by
  intro v
  have vars : Fin.append (fun p => .var (p.castAdd more)) (fun field => .var (field.natAdd _)) = (Expr.var : Subst ζ t.levels (t.params + more) _) := Fin.append_castAdd_natAdd (f := Expr.var)
  have there := good.var
  have types : ∀ {count : Nat} {low : count ≤ t.fields case} (field : Fin count), (text.fields case count low).proj field = text.field case (field.castLE low) := fun field => by rw [fields, Ctx.proj_ofEntries]
  induction v using Fin.addCases with
  | left p =>
    have := there (p.castAdd more)
    rw [Ctx.get_append] at this ⊢
    rw [given, Fin.append_left, Expr.wkN_eq_subst, Expr.subst_subst]
    refine (congrArg (Defeq E _ _ _) ?_).mp this
    rw [Expr.wkN_eq_subst]; congr 1; funext v; exact (Fin.append_left (fun p : Fin t.params => (Expr.var (p.castAdd more) : Expr ζ t.levels _)) _ v).symm
  | right field =>
    have := there ((field.castLE low).natAdd t.params)
    have big := Ctx.get_subst_append_right text.params (text.fields case more all) (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) (field.castLE low)
    rw [vars, show Expr.subst Expr.var (Ctx.get ((field.castLE low).natAdd t.params) (text.params ++ text.fields case more all)) = _ from Expr.subst_id _, types] at big
    rw [given, Fin.append_right, Ctx.get_subst_append_right, types]
    exact (congrArg (Defeq E _ _ _) big).mp this
theorem fields_right {E : Env ζ} (params : E[text.params] ⊢ ok) {case : Fin t.cases} (field : ∀ place : Fin (t.fields case), E[text.params ++ text.fields case place (Nat.le_of_lt place.isLt)] ⊢ text.field case place : .sort (text.rank case place)) (count : Nat) (low : count ≤ t.fields case) : E[text.params ++ text.fields case count low] ⊢ ok := by
  induction count with
  | zero => exact params
  | succ count ih => exact (ih (Nat.le_of_succ_le low)).snoc ⟨_, field ⟨count, low⟩⟩
/-- What each value of the type itself lies at, seen from past all the fields. -/
theorem Right.aims_all {E : Env ζ} (right : text.Right E) (case : Fin t.cases) (own : Fin (t.holds case)) : E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var (p.castAdd _)) (fun i => (text.aim case own i).subst (given (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) (t.ahead_low case own))) ⊣ text.all := by
  have := SubstWF.comp (right.aims case own) (fields_early (t.ahead_low case own) (Nat.le_refl _) (fields_right right.params (right.field case) _ _))
  refine (congrArg (fun σ : Subst ζ t.levels _ _ => E[_] ⊢ σ ⊣ text.all) (funext fun v => ?_)).mp this
  induction v using Fin.addCases with
  | left p => rw [Fin.append_left]; simp only [Subst.comp, Fin.append_left, Expr.subst, given]
  | right i => rw [Fin.append_right]; simp only [Subst.comp, Fin.append_right]
/-- What a value of the type itself lies at, seen from past so many of the fields. -/
def seen_aim (text : t.Text ζ) (case : Fin t.cases) (own : Fin (t.holds case)) (count : Nat) (low : t.ahead case own ≤ count) : Subst ζ t.levels (t.params + t.indices) (t.params + count) :=
  Fin.append (fun p => .var (p.castAdd _)) fun i => (text.aim case own i).subst (given (fun p => .var (p.castAdd _)) (fun field : Fin count => .var (field.natAdd _)) low)
/-- It names none but those before it, so it lies there where only these are. -/
theorem aims_down {E : Env ζ} (sane : E ⊢ ok) {case : Fin t.cases} {own : Fin (t.holds case)} (fields : ∀ count (low : count ≤ t.fields case), E[text.params ++ text.fields case count low] ⊢ ok) (fit : E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ seen_aim text case own _ (t.ahead_low case own) ⊣ text.all) : E[text.params ++ text.fields case _ (t.ahead_low case own)] ⊢ Fin.append (fun p => .var (p.castAdd _)) (text.aim case own) ⊣ text.all := by
  have down : ∀ more count (is : count + more = t.fields case) (low : t.ahead case own ≤ count), E[text.params ++ text.fields case count (by omega)] ⊢ seen_aim text case own count low ⊣ text.all := by
    intro more
    induction more with
    | zero => intro count is low; obtain rfl : count = t.fields case := is; exact fit
    | succ more ih =>
      intro count is low v
      have above := ih (count + 1) (by omega) (by omega) v
      have wk : ∀ v, seen_aim text case own (count + 1) (by omega) v = (seen_aim text case own count low v).wk := fun v => by
        induction v using Fin.addCases with
        | left p => rw [seen_aim, seen_aim, Fin.append_left, Fin.append_left, Chain.var_wk]; rfl
        | right i =>
          rw [seen_aim, seen_aim, Fin.append_right, Fin.append_right, ← Expr.subst_wk, Expr.subst_subst]
          congr 1; funext v
          induction v using Fin.addCases with
          | left p => simp only [given, Subst.comp, Fin.append_left]; rfl
          | right f => simp only [given, Subst.comp, Fin.append_right]; rfl
      rw [wk, show (Ctx.get v text.all).subst (seen_aim text case own (count + 1) (by omega)) = ((Ctx.get v text.all).subst (seen_aim text case own count low)).wk by rw [← Expr.subst_wk, Expr.subst_subst]; congr 1; funext v; exact (wk v).trans (Expr.subst_wk _).symm] at above
      have next : count < t.fields case := by omega
      have good : E[(text.params ++ text.fields case count next.le).snoc (text.field case ⟨count, next⟩)] ⊢ ok := fields (count + 1) next
      exact Defeq.strengthen sane good above
  have := down _ (t.ahead case own) (Nat.add_sub_cancel' (t.ahead_low case own)) (Nat.le_refl _)
  refine (congrArg (fun σ : Subst ζ t.levels _ _ => E[_] ⊢ σ ⊣ text.all) (congrArg (Fin.append _) (funext fun i => ?_))).mp this
  refine Eq.trans (congrArg (Expr.subst · _) ?_) (Expr.subst_id _)
  exact Fin.append_castAdd_natAdd (f := Expr.var)
theorem block_aims {E : Env ζ} {case : Fin t.cases} {is : Subst ζ t.levels t.indices (t.params + t.fields case)} (fit : E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var (p.castAdd _)) is ⊣ text.all) : text.block.IdxWF E (text.params ++ text.fields case _ (Nat.le_refl _)) 0 Metalean.Level.param (Subst.wkN _) is := by
  have := ((text.block.forall_argSubst (s := 0) Metalean.Level.param (Defeq E _)).mp (by rw [Ctx.instL_param]; exact fit)).2
  exact this
theorem aims_block {E : Env ζ} {case : Fin t.cases} {is : Subst ζ t.levels t.indices (t.params + t.fields case)} (good : E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ ok) (fit : text.block.IdxWF E (text.params ++ text.fields case _ (Nat.le_refl _)) 0 Metalean.Level.param (Subst.wkN _) is) : E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var (p.castAdd _)) is ⊣ text.all := by
  have params : ∀ p, E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ Subst.wkN (t.fields case) p : text.block.paramType Metalean.Level.param (Subst.wkN (t.fields case)) p := (Inductive.forall_paramSubst text.block Metalean.Level.param (Defeq E _)).mp fun p => by
    have := good.var (p.castAdd (t.fields case))
    rw [Ctx.get_append, Expr.wkN_eq_subst] at this
    rw [Ctx.instL_param]; exact this
  have := (text.block.forall_argSubst (s := 0) Metalean.Level.param (Defeq E _)).mpr ⟨params, fit⟩
  rw [Ctx.instL_param] at this; exact this
theorem block_right {E : Env ζ} (right : text.Right E) : InductiveWF E text.block where
  flags := {
    impredicative := right.above
    k := nofun
    projections := fun s is => by
      obtain rfl := Fin.eq_zero s
      have lone := of_decide_eq_true (show t.lone = true from is)
      exact ⟨by simp [lone.2.2.1], lone.1, lone.2.2.2⟩
    eta := fun s is => by
      obtain rfl := Fin.eq_zero s
      exact ⟨is, fun _ c j => (lone_empty (show t.lone = true from is) c).elim j⟩
    largeElim := fun is => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at is
      refine ⟨by simp [is.1], ?_⟩
      rcases is.2 with (is | is) | is
      · exact .inl is
      · exact .inr ⟨rfl, fun _ => .inl is⟩
      · exact .inr ⟨rfl, fun s => .inr (.inl (by obtain rfl := Fin.eq_zero s; exact is))⟩ }
  params := right.params.teleWF
  inputs := nofun
  indices _ := right.indices
  ctors _ case := {
    ordinary := fun place => ⟨right.field case place, (right.below case place).symm.imp_left fun is => ⟨right.above is, is⟩⟩
    positive := fun own => .leaf (block_aims (right.aims_all case own))
    levelOK := fun _ => .inr (by simp [block, PosField.level])
    targetIndices := block_aims (right.targets case) }
/-- It is taken apart into every level where it lies in no Prop, or has no case, or one that holds nothing but proofs. -/
theorem large (E : Env ζ) (apart : t.above = false) (below : ∀ case place, text.rank case place ≤ t.level) (is : Metalean.Level.one ≤ t.level ∨ t.cases = 0 ∨ t.lone = true) : text.block.LargeElim E := by
  refine ⟨by simp only [apart, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; tauto, ?_⟩
  rcases is with is | is | is
  · exact .inr is
  · exact .inl ⟨rfl, fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is])⟩
  · exact .inl ⟨rfl, fun _ a b => Fin.ext (by have := (of_decide_eq_true is).1; have := a.isLt; have := b.isLt; simp only at *; omega), fun _ c j => (lone_empty is c).elim j, fun s c => .inl ⟨by obtain rfl := Fin.eq_zero s; exact is, (of_decide_eq_true is).2.2.2⟩, fun _ => below, fun _ c j => (lone_empty is c).elim j⟩
/-- A type an environment declares is well said there. -/
theorem stood {E : Env ζ} {η : Head ζ (.inductive t.sig)} (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) : text.Right E := by
  have well : InductiveWF E text.block := at_ ▸ (sane.entryWF η).block
  have fields : ∀ case count (low : count ≤ t.fields case), E[text.params ++ text.fields case count low] ⊢ ok := fun case => fields_right well.params.ctxWF fun place => ((well.ctors 0 case).ordinary place).typeExact
  exact {
    params := well.params.ctxWF
    indices := well.indices 0
    aims := fun case own => aims_down sane (fields case) (aims_block (fields case _ _) (by
      have := (well.ctors 0 case).positive own
      cases this; assumption))
    targets := fun case => aims_block (fields case _ _) (well.ctors 0 case).targetIndices
    field := fun case place => ((well.ctors 0 case).ordinary place).typeExact
    below := fun case place => ((well.ctors 0 case).ordinary place).levelOK.symm.imp_right And.right
    above := well.flags.impredicative }
end Text

/-! ### Its words, given their parameters and indices -/

variable {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat}
def args (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : IndArgs ζ ℓ n t.sig := ⟨η, levels, ps, nofun⟩
/-- The type at these parameters and indices. -/
def kind (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (is : Subst ζ ℓ t.indices n) : Expr ζ ℓ n := (args η levels ps).ind 0 is
/-- What a case is given: values of other types, and of the type itself, each from its place. -/
def others {case : Fin t.cases} (held : Fin (t.size case) → Expr ζ ℓ n) : Subst ζ ℓ (t.fields case) n := fun field => held (at_field field)
def owns {case : Fin t.cases} (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own => held (at_own own)
/-- A case, given its parameters and what it holds. -/
def made (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (args η levels ps).ctor 0 case (others held) (owns held)
variable {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {is is' : Subst ζ ℓ t.indices n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : Fin t.cases} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n}
theorem args_subst : (args η levels ps).subst σ = args η levels (ps.comp σ) := by simp only [args, IndArgs.subst]; congr 1; exact none_is
@[simp] theorem kind_subst : (kind η levels ps is).subst σ = kind η levels (ps.comp σ) (is.comp σ) := by rw [kind, IndArgs.ind_subst, args_subst]; rfl
@[simp] theorem made_subst : (made η levels ps case held).subst σ = made η levels (ps.comp σ) case fun place => (held place).subst σ := by rw [made, IndArgs.ctor_subst, args_subst]; rfl
theorem params_are (at_ : (E.get η).block = text.block) : (∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType levels ps p) ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} := by
  rw [at_]; exact (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm
/-- Parameters and indices fit where each of both does. -/
theorem all_are : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ text.all{levels} ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ ∀ i, E[Γ] ⊢ is i ≡ is' i : text.block.indexType levels 0 ps is i :=
  (text.block.forall_argSubst (s := 0) levels (Defeq E Γ)).trans (and_congr (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm Iff.rfl)
theorem args_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ (args η levels ps) ≡ (args η levels ps') args := ⟨rfl, rfl, (params_are at_).mpr same, fun i => i.elim0⟩
theorem kind_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ text.all{levels}) : E[Γ] ⊢ kind η levels ps is ≡ kind η levels ps' is' : .sort t.level{levels} := by
  obtain ⟨params, spots⟩ := all_are.mp same
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels ps) (a₂ := args η levels ps') (s := 0) (is₁ := is) (is₂ := is') rfl rfl ((params_are at_).mpr params) (fun i => i.elim0) (by rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_]; exact spots)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
/-- The type a field has, given the parameters and the values of other types before it. -/
def Text.lies (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : Fin t.cases} (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : Expr ζ ℓ n :=
  ((text.field case field){levels}).subst (given ps xs field.isLt.le)
/-- The indices a value of the type itself lies at, given these, and those the case lies at, given all it holds of other types. -/
def Text.aims (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : Fin t.cases} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Subst ζ ℓ t.indices n := fun i => ((text.aim case own i){levels}).subst (given ps xs (t.ahead_low case own))
def Text.targets (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (xs : Subst ζ ℓ (t.fields case) n) : Subst ζ ℓ t.indices n := fun i => ((text.target case i){levels}).subst (Fin.append ps xs)
/-- Two that a case may be given are the same, place by place, those of the type itself at this type and the indices of each. -/
structure Fits (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (type : Subst ζ ℓ t.indices n → Expr ζ ℓ n) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (held held' : Fin (t.size case) → Expr ζ ℓ n) : Prop where
  others : ∀ field : Fin (t.fields case), E[Γ] ⊢ held (at_field field) ≡ held' (at_field field) : text.lies levels ps (Branching.others held) field
  owns : ∀ own : Fin (t.holds case), E[Γ] ⊢ held (at_own own) ≡ held' (at_own own) : type (text.aims levels ps (Branching.others held) own)
theorem lies_is (at_ : (E.get η).block = text.block) (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : ((E.get η).block.ctors 0 case).ordinaryFieldExpr levels ps xs field = text.lies levels ps xs field := by rw [at_]; rfl
theorem owned_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} {i} : ((E.get η).block.ctors 0 case).positiveFieldExpr (args η levels ps) fds i = kind η levels ps (text.aims levels ps fds i) := by
  rw [at_]
  refine congrArg ((args η levels ps).ind 0) (funext fun j => ?_)
  change (((text.aim case i j).subst (given _ _ _)){levels}).subst (Fin.append ps fds) = _
  rw [Expr.instL_subst, Expr.subst_subst]
  refine congrArg (Expr.subst · _) (funext fun v => ?_)
  induction v using Fin.addCases with
  | left p => exact (congrArg (fun e : Expr ζ t.levels _ => (e{levels}).subst (Fin.append ps fds)) (Fin.append_left _ _ p)).trans ((Fin.append_left ps fds p).trans (Fin.append_left _ _ p).symm)
  | right f => exact (congrArg (fun e : Expr ζ t.levels _ => (e{levels}).subst (Fin.append ps fds)) (Fin.append_right _ _ f)).trans ((Fin.append_right ps fds _).trans (Fin.append_right ps (fun before => fds (before.castLE (t.ahead_low case i))) f).symm)
theorem target_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} : ((E.get η).block.ctors 0 case).targetIndex levels ps fds = text.targets levels ps case fds := by rw [at_]; rfl
theorem made_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (each : Fits E Γ text (kind η levels ps) levels ps case held held') :
    E[Γ] ⊢ made η levels ps case held ≡ made η levels ps' case held' : kind η levels ps (text.targets levels ps case (others held)) := by
  have := Defeq.ctor_congr (s := 0) (c := case) (posFds₁ := owns held) (posFds₂ := owns held') sane (.id good) (args_same (η := η) at_ same) (fds₁ := others held) (fds₂ := others held') (fun f => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl]; exact (lies_is at_ _ f).symm ▸ each.others f) (fun i => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, owned_is at_]; exact each.owns i)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, target_is at_] at this
/-- What a case is given, where the whole has a type, is what it holds. -/
theorem made_inverted (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ made η levels ps case held : A) : E[Γ] ⊢ ps ⊣ text.params{levels} ∧ Fits E Γ text (kind η levels ps) levels ps case held held := by
  obtain ⟨params, _, fields, positive⟩ := Defeq.ctor_typed sane good typed
  exact ⟨(params_are at_).mp params, fun f => lies_is at_ _ f ▸ fields f, fun i => owned_is at_ ▸ positive i⟩

/-! ### As closed functions of all they take, in the order they stand -/

/-- What stands at a place is one of the two. -/
theorem places {motive : Fin (t.size case) → Prop} (field : ∀ field, motive (at_field field)) (own : ∀ own, motive (at_own own)) (place : Fin (t.size case)) : motive place := by
  rw [← (t.turn case).symm_apply_apply place]
  cases (t.turn case) place with
  | inl one => exact field one
  | inr one => exact own one
theorem Fits.retyped {type type' : Subst ζ ℓ t.indices n → Expr ζ ℓ n} (fits : Fits E Γ text type levels ps case held held') (same : ∀ own, E[Γ] ⊢ type (text.aims levels ps (Branching.others held) own) ≡ type' (text.aims levels ps (Branching.others held) own) typ) : Fits E Γ text type' levels ps case held held' := ⟨fits.others, fun own => (same own).conv (fits.owns own)⟩
theorem params_right (right : text.Right E) : E[text.params{levels}] ⊢ ok := right.params.instLevel levels
theorem all_right (right : text.Right E) : E[text.all{levels}] ⊢ ok := (right.indices.appendCtxWF right.params).instLevel levels
/-- The type given parameters and indices, where both are its own. -/
def Text.own (_ : t.Text ζ) {ℓ : Nat} : Subst ζ ℓ t.params (t.params + t.indices) × Subst ζ ℓ t.indices (t.params + t.indices) := ⟨fun p => .var (p.castAdd _), fun i => .var (i.natAdd _)⟩
variable (text η levels) in
/-- The type, a function of its parameters and indices. -/
def type_word : Expr ζ ℓ 0 := text.all{levels}.lam (kind η levels text.own.1 text.own.2)
/-- The type given parameters and indices. -/
def called (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (is : Subst ζ ℓ t.indices n) : Expr ζ ℓ n := (type_word text η levels).wkClosed.apps (Fin.append ps is)
@[simp] theorem called_subst : (called text η levels ps is).subst σ = called text η levels (ps.comp σ) (is.comp σ) := by rw [called, Expr.subst_apps, Expr.wkClosed_subst, called]; congr 1; exact Subst.append_comp ..
theorem kind_own (at_ : (E.get η).block = text.block) (right : text.Right E) : E[text.all{levels}] ⊢ kind η levels text.own.1 text.own.2 : .sort t.level{levels} := kind_same at_ (by
  rw [show Fin.append text.own.1 text.own.2 = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var)]; exact var_fits (all_right right))
theorem type_typed (at_ : (E.get η).block = text.block) (right : text.Right E) : E[.nil] ⊢ type_word text η levels : text.all{levels}.pi (.sort t.level{levels}) := closed_typed (all_right right) (kind_own at_ right)
theorem called_is (at_ : (E.get η).block = text.block) (right : text.Right E) (fit : E[Γ] ⊢ Fin.append ps is ⊣ text.all{levels}) : E[Γ] ⊢ called text η levels ps is ≡ kind η levels ps is : .sort t.level{levels} := by
  have := closed_applied (all_right right) (kind_own (η := η) at_ right) fit
  rwa [kind_subst, show Subst.comp text.own.1 (Fin.append ps is) = ps from funext fun p => Fin.append_left _ _ p, show Subst.comp text.own.2 (Fin.append ps is) = is from funext fun i => Fin.append_right _ _ i] at this
/-- The values of other types that stand before a place, seen from there. -/
def seen (n : Nat) (case : Fin t.cases) (place : Nat) : Subst ζ ℓ (t.fields case) (n + place) := fun before => if low : (at_field before).val < place then .var ⟨n + (at_field before).val, by omega⟩ else .prop
/-- The type of what stands at a place, over the parameters and all before it. -/
def Text.entry (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) (place : Fin (t.size case)) : Expr ζ ℓ (t.params + place) :=
  match t.turn case place with
  | .inl field => text.lies levels (fun p => .var (p.castAdd _)) (seen _ case place) field
  | .inr own => called text η levels (fun p => .var (p.castAdd _)) (text.aims levels (fun p => .var (p.castAdd _)) (seen _ case place) own)
theorem given_subst {k count : Nat} {xs : Subst ζ ℓ k n} {low : count ≤ k} : (given ps xs low).comp σ = given (ps.comp σ) (xs.comp σ) low := Subst.append_comp ..
theorem lies_subst {xs : Subst ζ ℓ (t.fields case) n} {field : Fin (t.fields case)} : (text.lies levels ps xs field).subst σ = text.lies levels (ps.comp σ) (xs.comp σ) field := by
  rw [Text.lies, Text.lies, Expr.subst_subst, given_subst]
theorem aims_subst {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (text.aims levels ps xs own).comp σ = text.aims levels (ps.comp σ) (xs.comp σ) own := funext fun i => by
  rw [Text.aims, ← given_subst, ← Expr.subst_subst]; rfl
theorem targets_subst {xs : Subst ζ ℓ (t.fields case) n} : (text.targets levels ps case xs).comp σ = text.targets levels (ps.comp σ) case (xs.comp σ) := funext fun i => by
  rw [Text.targets, ← Subst.append_comp, ← Expr.subst_subst]; rfl
/-- What rests on the values of other types before it rests on these alone. -/
theorem given_before {k count : Nat} {xs ys : Subst ζ ℓ k n} {low : count ≤ k} (same : ∀ before : Fin k, before.val < count → xs before = ys before) : given ps xs low = given ps ys low := congrArg (Fin.append ps) (funext fun f => same _ f.isLt)
theorem entry_at_field (field : Fin (t.fields case)) : text.entry η levels case (at_field field) = text.lies levels (fun p => .var (p.castAdd _)) (seen _ case (at_field field)) field := by
  unfold Text.entry
  rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem entry_at_own (own : Fin (t.holds case)) : text.entry η levels case (at_own own) = called text η levels (fun p => .var (p.castAdd _)) (text.aims levels (fun p => .var (p.castAdd _)) (seen _ case (at_own own)) own) := by
  unfold Text.entry
  rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
theorem seen_low {place : Nat} {before : Fin (t.fields case)} (low : (at_field before).val < place) : (seen n case place before : Expr ζ ℓ _) = .var ⟨n + (at_field before).val, by omega⟩ := dite_eq_left low
/-- What is seen from a place is seen from there wherever all before stands. -/
theorem seen_lifted {place : Nat} : (seen (ζ := ζ) (ℓ := ℓ) n case place).comp (σ.liftN place) = seen m case place := funext fun before => by
  by_cases low : (at_field before).val < place
  · rw [seen_low low, Subst.comp, seen_low low]; exact Subst.liftN_var σ ⟨_, low⟩
  · rw [show (seen m case place before : Expr ζ ℓ _) = .prop from dite_eq_right low, Subst.comp, show (seen n case place before : Expr ζ ℓ _) = .prop from dite_eq_right low]; rfl
/-- Those seen from a place, once what stands before it is given. -/
theorem seen_given {place : Nat} {early : place ≤ t.size case} {before : Fin (t.fields case)} (low : (at_field before).val < place) : (seen (ζ := ζ) (ℓ := ℓ) t.params case place).comp (Fin.append ps fun before : Fin place => held (before.castLE early)) before = others held before := by
  simp only [seen, Subst.comp, low, ↓reduceDIte, Expr.subst]
  exact Fin.append_right ps (fun before : Fin place => held (before.castLE early)) ⟨(at_field before).val, low⟩
theorem lead_given {place : Nat} {xs : Subst ζ ℓ place n} : Subst.comp (fun p : Fin t.params => (.var (p.castAdd _) : Expr ζ ℓ (t.params + place))) (Fin.append ps xs) = ps := funext fun p => Fin.append_left _ _ p
theorem entry_field (field : Fin (t.fields case)) : (text.entry η levels case (at_field field)).subst (Fin.append ps fun before => held (before.castLE (at_field field).isLt.le)) = text.lies levels ps (others held) field := by
  rw [entry_at_field, lies_subst, lead_given]; exact congrArg (Expr.subst · _) (given_before fun before low => seen_given (t.early case before field low))
theorem entry_own (own : Fin (t.holds case)) : (text.entry η levels case (at_own own)).subst (Fin.append ps fun before => held (before.castLE (at_own own).isLt.le)) = called text η levels ps (text.aims levels ps (others held) own) := by
  rw [entry_at_own, called_subst, aims_subst, lead_given]
  refine congrArg (called text η levels ps) (funext fun i => congrArg (Expr.subst · _) (given_before fun before low => seen_given (t.behind case own before low)))
/-- All a case holds, over the parameters. -/
def Text.entries (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Ctx ζ ℓ t.params (t.params + t.size case) := .ofEntries (text.entry η levels case)
/-- What a case holds fits its places where it fits as MetaLean asks, whatever stands before. -/
theorem entries_fit {k : Nat} {Δ : Ctx ζ ℓ 0 k} {lead : Subst ζ ℓ t.params k} {before before' : Subst ζ ℓ k n} :
    E[Γ] ⊢ Fin.append before held ≡ Fin.append before' held' ⊣ Δ ++ Ctx.substN lead _ (text.entries η levels case) ↔ E[Γ] ⊢ before ≡ before' ⊣ Δ ∧ Fits E Γ text (called text η levels (lead.comp before)) levels (lead.comp before) case held held' := by
  have first : ∀ p, (Ctx.get (p.castAdd (t.size case)) (Δ ++ Ctx.substN lead _ (text.entries η levels case))).subst (Fin.append before held) = (Ctx.get p Δ).subst before := fun p => by
    rw [Ctx.get_append, Expr.wkN_eq_subst, Expr.subst_subst]; congr 1; funext v; exact Fin.append_left _ _ v
  have next : ∀ place : Fin (t.size case), (Ctx.get (place.natAdd k) (Δ ++ Ctx.substN lead _ (text.entries η levels case))).subst (Fin.append before held) = (text.entry η levels case place).subst (Fin.append (lead.comp before) fun earlier => held (earlier.castLE place.isLt.le)) := fun place => by
    rw [Ctx.get_subst_append_right, Ctx.proj_substN, Expr.subst_subst, Subst.liftN_comp_append, Text.entries, Ctx.proj_ofEntries]
  constructor
  · intro fit
    refine ⟨fun p => ?_, fun field => ?_, fun own => ?_⟩
    · have := fit (p.castAdd _); rwa [first, Fin.append_left, Fin.append_left] at this
    · have := fit ((at_field field).natAdd k); rwa [next, entry_field, Fin.append_right, Fin.append_right] at this
    · have := fit ((at_own own).natAdd k); rwa [next, entry_own, Fin.append_right, Fin.append_right] at this
  · rintro ⟨early, late⟩ v
    induction v using Fin.addCases with
    | left p => rw [first, Fin.append_left, Fin.append_left]; exact early p
    | right place =>
      rw [next, Fin.append_right, Fin.append_right]
      refine places (motive := fun place => E[Γ] ⊢ held place ≡ held' place : (text.entry η levels case place).subst (Fin.append (lead.comp before) fun earlier => held (earlier.castLE place.isLt.le))) (fun field => ?_) (fun own => ?_) place
      · rw [entry_field]; exact late.others field
      · rw [entry_own]; exact late.owns own
/-- So many of the fields fit where each is of its type. -/
theorem fields_fit (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} {count : Nat} (low : count ≤ t.fields case) (early : ∀ before : Fin (t.fields case), before.val < count → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ given ps xs low ⊣ (text.params ++ text.fields case count low){levels} :=
  Ctor.forall_ordinarySubst (I := text.block) (ctor := text.block.ctors 0 case) low (motive := Defeq E Γ) (ps₁ := ps) (ps₂ := ps) (fds₁ := fun f => xs (f.castLE low)) (fds₂ := fun f => xs (f.castLE low)) ((Inductive.forall_paramSubst text.block levels (Defeq E Γ)).mp fit) fun f => early (f.castLE low) f.isLt
/-- A field's type is a type once the values before it are of theirs. -/
theorem lies_typed (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (field : Fin (t.fields case)) (early : ∀ before, before < field → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ text.lies levels ps xs field : .sort (text.rank case field){levels} :=
  ((right.field case field).instLevel levels).substitution (fields_fit fit field.isLt.le early)
/-- So do the indices a value of the type itself lies at, and those of the case. -/
theorem spots_fit {Δ : Ctx ζ t.levels 0 (t.params + k)} {spots : Subst ζ t.levels t.indices (t.params + k)} {xs : Subst ζ ℓ k n} (there : E[Δ] ⊢ Fin.append (fun p => .var (p.castAdd _)) spots ⊣ text.all) (fit : E[Γ] ⊢ Fin.append ps xs ⊣ Δ{levels}) : E[Γ] ⊢ Fin.append ps (fun i => ((spots i){levels}).subst (Fin.append ps xs)) ⊣ text.all{levels} := fun v => by
  have := ((there v).instLevel levels).substitution fit
  rw [Expr.instL_subst, Expr.subst_subst, Ctx.get_instL] at this
  have is : (fun v => ((Fin.append (fun p : Fin t.params => (.var (p.castAdd k) : Expr ζ t.levels _)) spots v){levels}).subst (Fin.append ps xs)) = Fin.append ps fun i => ((spots i){levels}).subst (Fin.append ps xs) := funext fun v => by
    induction v using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left]; exact Fin.append_left _ _ p
    | right i => rw [Fin.append_right, Fin.append_right]
  rw [← is]; exact this
theorem aims_fit (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (own : Fin (t.holds case)) (early : ∀ before : Fin (t.fields case), before.val < t.ahead case own → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ Fin.append ps (text.aims levels ps xs own) ⊣ text.all{levels} := spots_fit (right.aims case own) (fields_fit fit (t.ahead_low case own) early)
theorem targets_fit (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (each : ∀ field, E[Γ] ⊢ xs field : text.lies levels ps xs field) : E[Γ] ⊢ Fin.append ps (text.targets levels ps case xs) ⊣ text.all{levels} := spots_fit (right.targets case) (fields_fit fit (Nat.le_refl _) fun before _ => each before)
/-- What is given at the type as a word is given at the type, and back. -/
theorem Fits.kind (at_ : (E.get η).block = text.block) (right : text.Right E) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (called text η levels ps) levels ps case held held) : Fits E Γ text (Branching.kind η levels ps) levels ps case held held := fits.retyped fun own => .ofDefEq (called_is at_ right (aims_fit right params own fun before _ => fits.others before))
theorem Fits.called (at_ : (E.get η).block = text.block) (right : text.Right E) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (Branching.kind η levels ps) levels ps case held held) : Fits E Γ text (Branching.called text η levels ps) levels ps case held held := fits.retyped fun own => .ofDefEq (called_is at_ right (aims_fit right params own fun before _ => fits.others before)).symm
/-- All a case holds, wherever its parameters are. -/
def Text.held_at (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) {k : Nat} (lead : Subst ζ ℓ t.params k) : Ctx ζ ℓ k (k + t.size case) := Ctx.substN lead _ (text.entries η levels case)
theorem held_at_right (at_ : (E.get η).block = text.block) (right : text.Right E) {k : Nat} {Δ : Ctx ζ ℓ 0 k} {lead : Subst ζ ℓ t.params k} (good : E[Δ] ⊢ ok) (fit : E[Δ] ⊢ lead ⊣ text.params{levels}) : E[Δ ++ text.held_at η levels case lead] ⊢ ok := by
  let entries : (place : Fin (t.size case)) → Expr ζ ℓ (k + place) := fun place => (text.entry η levels case place).subst (lead.liftN place)
  have is : text.held_at η levels case lead = .ofEntries entries := by rw [Text.held_at, Text.entries, Ctx.ofEntries_substN]
  rw [is]
  suffices ∀ count (low : count ≤ t.size case), E[Δ ++ Ctx.ofEntries fun place : Fin count => entries (place.castLE low)] ⊢ ok from this _ le_rfl
  intro count
  induction count with
  | zero => exact fun _ => good
  | succ count ih =>
    intro low
    have before := ih (Nat.le_of_succ_le low)
    refine before.snoc ?_
    -- the values before it, each a variable of its type
    let vars : Fin (t.size case) → Expr ζ ℓ (k + count) := fun place => if is : place.val < count then .var ⟨k + place.val, by omega⟩ else .prop
    let ps_ : Subst ζ ℓ t.params (k + count) := lead.comp fun v => .var (v.castAdd count)
    have fit_ : E[Δ ++ Ctx.ofEntries fun place : Fin count => entries (place.castLE (Nat.le_of_succ_le low))] ⊢ ps_ ⊣ text.params{levels} := fun p => by
      have := (fit p).wkN (Δ := Ctx.ofEntries fun place : Fin count => entries (place.castLE (Nat.le_of_succ_le low)))
      rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst] at this
      exact this
    have entry_is : ∀ place : Fin (t.size case), (entries place).subst (Fin.append (fun v => .var (v.castAdd count)) fun earlier : Fin place => vars (earlier.castLE place.isLt.le)) = (text.entry η levels case place).subst (Fin.append ps_ fun earlier : Fin place => vars (earlier.castLE place.isLt.le)) := fun place => by
      rw [Expr.subst_subst, Subst.liftN_comp_append]
    have typed : ∀ place : Fin (t.size case), place.val < count → E[Δ ++ Ctx.ofEntries fun place : Fin count => entries (place.castLE (Nat.le_of_succ_le low))] ⊢ vars place : (text.entry η levels case place).subst (Fin.append ps_ fun earlier : Fin place => vars (earlier.castLE place.isLt.le)) := fun place is => by
      have := var_fits before (Fin.natAdd k ⟨place.val, is⟩)
      have type := Ctx.get_subst_append_right Δ (Ctx.ofEntries fun place : Fin count => entries (place.castLE (Nat.le_of_succ_le low))) (fun v => .var (v.castAdd count)) (fun f => .var (f.natAdd k)) ⟨place.val, is⟩
      rw [show Fin.append (fun v : Fin k => (.var (v.castAdd count) : Expr ζ ℓ (k + count))) (fun f => .var (f.natAdd k)) = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var), Ctx.proj_ofEntries] at type
      rw [type] at this
      rw [← entry_is]
      have same : (fun earlier : Fin place => vars (earlier.castLE place.isLt.le)) = fun j : Fin place => .var (Fin.natAdd k (j.castLE is.le)) := funext fun j => dite_eq_left (show j.val < count by have := j.isLt; omega)
      rw [same, show vars place = .var (Fin.natAdd k ⟨place.val, is⟩) from dite_eq_left is]
      exact this
    have fields_ : ∀ field : Fin (t.fields case), (at_field field).val < count → E[Δ ++ Ctx.ofEntries fun place : Fin count => entries (place.castLE (Nat.le_of_succ_le low))] ⊢ others vars field : text.lies levels ps_ (others vars) field := fun field is => by
      have := typed _ is; rwa [entry_field] at this
    have last : ∀ place : Fin (t.size case), place.val = count → ∃ u, E[Δ ++ Ctx.ofEntries fun place : Fin count => entries (place.castLE (Nat.le_of_succ_le low))] ⊢ (text.entry η levels case place).subst (Fin.append ps_ fun earlier : Fin place => vars (earlier.castLE place.isLt.le)) : .sort u := by
      refine places (fun field is => ?_) (fun own is => ?_)
      · rw [entry_field]; exact ⟨_, lies_typed right fit_ field fun earlier less => fields_ earlier (is ▸ t.early case earlier field less)⟩
      · rw [entry_own]; exact ⟨_, (called_is at_ right (aims_fit right fit_ own fun earlier less => fields_ earlier (is ▸ t.behind case own earlier less))).left⟩
    obtain ⟨u, last⟩ := last ⟨count, low⟩ rfl
    rw [← entry_is] at last
    refine ⟨u, ?_⟩
    have still : Fin.append (fun v : Fin k => (.var (v.castAdd count) : Expr ζ ℓ (k + count))) (fun earlier : Fin count => vars (earlier.castLE (Nat.le_of_succ_le low))) = Expr.var := by
      refine Eq.trans (congrArg _ (funext fun j => dite_eq_left j.isLt)) (Fin.append_castAdd_natAdd (f := Expr.var))
    rw [show (fun earlier : Fin (⟨count, low⟩ : Fin (t.size case)) => vars (earlier.castLE (Fin.isLt ⟨count, low⟩).le)) = fun earlier : Fin count => vars (earlier.castLE (Nat.le_of_succ_le low)) from rfl, still] at last
    exact (congrArg (fun e => Defeq E _ e e _) (Expr.subst_id _)).mp last
theorem fits_places {type : Subst ζ ℓ t.indices n → Expr ζ ℓ n} (same : called text η levels ps = type) (fits : Fits E Γ text type levels ps case held held') (place : Fin (t.size case)) :
    E[Γ] ⊢ held place ≡ held' place : ((text.held_at η levels case ps).proj place).subst (Fin.append Subst.id fun earlier => held (earlier.castLE place.isLt.le)) := by
  subst same
  rw [Text.held_at, Ctx.proj_substN, Expr.subst_subst, Subst.liftN_comp_append, Text.entries, Ctx.proj_ofEntries, show ps.comp Subst.id = ps from funext fun p => Expr.subst_id _]
  refine places (motive := fun place => E[Γ] ⊢ held place ≡ held' place : (text.entry η levels case place).subst (Fin.append ps fun earlier => held (earlier.castLE place.isLt.le))) (fun field => ?_) (fun own => ?_) place
  · rw [entry_field]; exact fits.others field
  · rw [entry_own]; exact fits.owns own
/-- A case, a function of its parameters and of all it holds. -/
def Text.whole (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Ctx ζ ℓ 0 (t.params + t.size case) := text.params{levels} ++ text.held_at η levels case .var
def case_word (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 :=
  (text.whole η levels case).lam (made η levels (fun p => .var (p.castAdd _)) case fun place => .var (place.natAdd _))
def case_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 := (text.whole η levels case).pi (called text η levels (fun p => .var (p.castAdd _)) (text.targets levels (fun p => .var (p.castAdd _)) case (others fun place => .var (place.natAdd _))))
/-- A case given these. -/
def cased (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n := (case_word text η levels case).wkClosed.apps (Fin.append ps held)
@[simp] theorem cased_subst : (cased text η levels ps case held).subst σ = cased text η levels (ps.comp σ) case fun place => (held place).subst σ := by
  rw [cased, Expr.subst_apps, Expr.wkClosed_subst, cased]; congr 1; exact Subst.append_comp ..
theorem cased_wkN {k : Nat} : (cased text η levels ps case held).wkN k = cased text η levels (fun p => (ps p).wkN k) case fun place => (held place).wkN k := by
  rw [Expr.wkN_eq_subst, cased_subst]; exact congrArg₂ (fun ps held => cased text η levels ps case held) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
theorem whole_right (at_ : (E.get η).block = text.block) (right : text.Right E) (case : Fin t.cases) : E[text.whole η levels case] ⊢ ok := held_at_right at_ right (params_right right) (var_fits (params_right right))
theorem whole_fits : E[Γ] ⊢ Fin.append ps held ≡ Fin.append ps' held' ⊣ text.whole η levels case ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ Fits E Γ text (called text η levels ps) levels ps case held held' := entries_fit (lead := .var)
theorem case_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : Fin t.cases) : E[text.whole η levels case] ⊢ made η levels (fun p => .var (p.castAdd _)) case (fun place => .var (place.natAdd _)) : called text η levels (fun p => .var (p.castAdd _)) (text.targets levels (fun p => .var (p.castAdd _)) case (others fun place => .var (place.natAdd _))) := by
  have good := whole_right (levels := levels) at_ right case
  have fit := var_fits good
  rw [show (Expr.var : Subst ζ ℓ (t.params + t.size case) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  exact .defeqDF (called_is at_ right (targets_fit right params fits.others)).symm (made_same at_ sane good params (fits.kind at_ right params))
theorem case_word_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : Fin t.cases) : E[.nil] ⊢ case_word text η levels case : case_type text η levels case := closed_typed (whole_right at_ right case) (case_typed at_ sane right case)
theorem cased_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kind η levels ps) levels ps case held held) : E[Γ] ⊢ cased text η levels ps case held ≡ made η levels ps case held : kind η levels ps (text.targets levels ps case (others held)) := by
  have := closed_applied (whole_right at_ right case) (case_typed (η := η) at_ sane right case) (whole_fits.mpr ⟨params, fits.called at_ right params⟩)
  rw [made_subst, called_subst, targets_subst, lead_given] at this
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _).subst (Fin.append ps held)) = held := funext fun p => Fin.append_right _ _ p
  rw [show Subst.comp (others fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _)) (Fin.append ps held) = others held from funext fun f => congrFun rest (at_field f), rest] at this
  exact .defeqDF (called_is at_ right (targets_fit right params fits.others)) this
/-! ### A value taken apart -/

/-- The indices, over parameters that stand elsewhere. -/
def Text.spots (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Ctx ζ ℓ n (n + t.indices) := Ctx.substN ps _ text.indices{levels}
/-- What says something of each value of a type at each of its indices is of this type. -/
def Text.claims (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (type : Subst ζ ℓ t.params (n + t.indices) → Subst ζ ℓ t.indices (n + t.indices) → Expr ζ ℓ (n + t.indices)) : Expr ζ ℓ n :=
  (text.spots levels ps).pi (.forallE (type (fun p => (ps p).wkN _) fun i => .var (i.natAdd n)) (.sort into))
theorem wkN_append {k m : Nat} {e : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {xs : Subst ζ ℓ k m} : (e.wkN k).subst (Fin.append σ xs) = e.subst σ := by rw [Expr.wkN_eq_subst, Expr.subst_subst]; congr 1; funext v; exact Fin.append_left _ _ v
theorem away {k : Nat} {e : Expr ζ ℓ n} : (e.wkN k).subst (σ.liftN k) = (e.subst σ).wkN k := Expr.wkN_subst ..
theorem claims_subst {type : {k : Nat} → Subst ζ ℓ t.params k → Subst ζ ℓ t.indices k → Expr ζ ℓ k} (natural : ∀ {n m : Nat} {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ t.indices n} {σ : Subst ζ ℓ n m}, (type ps is).subst σ = type (ps.comp σ) (is.comp σ)) : (text.claims levels ps into type).subst σ = text.claims levels (ps.comp σ) into type := by
  rw [Text.claims, Ctx.pi_subst, Text.claims, Text.spots, Ctx.substN_substN, Expr.subst, natural]
  exact congrArg (Ctx.pi · _) (congrArg (Expr.forallE · _) (congrArg₂ type (funext fun p => away) (funext fun i => Subst.liftN_var σ i)))
/-- What is said of a value at its indices. -/
theorem claims_given {type : {k : Nat} → Subst ζ ℓ t.params k → Subst ζ ℓ t.indices k → Expr ζ ℓ k} (natural : ∀ {n m : Nat} {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ t.indices n} {σ : Subst ζ ℓ n m}, (type ps is).subst σ = type (ps.comp σ) (is.comp σ)) {motive' of' : Expr ζ ℓ n}
    (what : E[Γ] ⊢ motive ≡ motive' : text.claims levels ps into type) (spots : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ text.all{levels}) (same : E[Γ] ⊢ of ≡ of' : type ps is) : E[Γ] ⊢ .app (motive.apps is) of ≡ .app (motive'.apps is') of' : .sort into := by
  have first := Ctx.pi_applyFamily (Δ := text.spots levels ps) (σ := Subst.id) (by rw [Expr.subst_id]; exact what) (xs₁ := is) (xs₂ := is') fun i => by
    have := (all_are.mp spots).2 i
    have type := Inductive.indexTele_proj_subst (I := text.block) (ls := levels) 0 ps Subst.id is i
    simp only [Expr.subst_id] at type
    exact (congrArg (Defeq E Γ _ _) type).mpr this
  rw [Expr.subst, natural, show Subst.comp (fun p => (ps p).wkN t.indices) (Fin.append Subst.id is) = ps from funext fun p => wkN_append.trans (Expr.subst_id _), show Subst.comp (fun i : Fin t.indices => (.var (i.natAdd n) : Expr ζ ℓ _)) (Fin.append Subst.id is) = is from funext fun i => Fin.append_right _ _ i] at first
  exact first.app same
/-- What is to be shown of each value of the type itself that a case holds, and of the case. -/
def Text.hoped (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own => .app (motive.apps (text.aims levels ps (others held) own)) (held (at_own own))
def Text.due (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) (whole : Expr ζ ℓ n) : Expr ζ ℓ n := .app (motive.apps (text.targets levels ps case (others held))) whole
theorem hoped_subst {own : Fin (t.holds case)} : (text.hoped levels ps motive case held own).subst σ = text.hoped levels (ps.comp σ) (motive.subst σ) case (fun place => (held place).subst σ) own := by
  rw [Text.hoped, Expr.subst, Expr.subst_apps]; exact congrArg (fun is => Expr.app (Expr.apps _ is) _) aims_subst
theorem due_subst {whole : Expr ζ ℓ n} : (text.due levels ps motive case held whole).subst σ = text.due levels (ps.comp σ) (motive.subst σ) case (fun place => (held place).subst σ) (whole.subst σ) := by
  rw [Text.due, Expr.subst, Expr.subst_apps]; exact congrArg (fun is => Expr.app (Expr.apps _ is) _) targets_subst
theorem apps_wkN {k count : Nat} {f : Expr ζ ℓ n} {xs : Subst ζ ℓ count n} : (f.apps xs).wkN k = (f.wkN k).apps fun i => (xs i).wkN k := by
  rw [Expr.wkN_eq_subst, Expr.subst_apps, ← Expr.wkN_eq_subst]; exact congrArg _ (funext fun _ => (Expr.wkN_eq_subst _ _).symm)
theorem hoped_wkN {k : Nat} {own : Fin (t.holds case)} : (text.hoped levels ps motive case held own).wkN k = text.hoped levels (fun p => (ps p).wkN k) (motive.wkN k) case (fun place => (held place).wkN k) own := by
  simp only [Expr.wkN_eq_subst]; exact hoped_subst
theorem due_wkN {k : Nat} {whole : Expr ζ ℓ n} : (text.due levels ps motive case held whole).wkN k = text.due levels (fun p => (ps p).wkN k) (motive.wkN k) case (fun place => (held place).wkN k) (whole.wkN k) := by
  simp only [Expr.wkN_eq_subst]; exact due_subst
/-- What shows it at a case: for all the case holds and what is shown of each value of the type itself, what is to be shown of the case. -/
def asked (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) : Expr ζ ℓ n :=
  let held : Fin (t.size case) → Expr ζ ℓ (n + t.size case) := fun place => .var (place.natAdd n)
  (text.held_at η levels case ps).pi ((Ctx.ofTypes (text.hoped levels (fun p => (ps p).wkN _) (motive.wkN _) case held)).pi ((text.due levels (fun p => (ps p).wkN _) (motive.wkN _) case held (cased text η levels (fun p => (ps p).wkN _) case held)).wkN _))
/-- The parameters and what a case holds, once these are given. -/
theorem lead_once {k : Nat} {xs : Subst ζ ℓ k n} : Subst.comp (fun p => (ps p).wkN k) (Fin.append Subst.id xs) = ps := funext fun _ => wkN_append.trans (Expr.subst_id _)
/-- What is shown at a case given all it asks for. -/
theorem asked_given {one other : Expr ζ ℓ n} {hopes hopes' : Fin (t.holds case) → Expr ζ ℓ n} (shows : E[Γ] ⊢ one ≡ other : asked text η levels ps motive case) (fits : Fits E Γ text (called text η levels ps) levels ps case held held') (each : ∀ own, E[Γ] ⊢ hopes own ≡ hopes' own : text.hoped levels ps motive case held own) :
    E[Γ] ⊢ (one.apps held).apps hopes ≡ (other.apps held').apps hopes' : text.due levels ps motive case held (cased text η levels ps case held) := by
  have vars : (fun place : Fin (t.size case) => (Expr.var (place.natAdd n) : Expr ζ ℓ _).subst (Fin.append Subst.id held)) = held := funext fun p => Fin.append_right _ _ p
  have first := Ctx.pi_applyFamily (Δ := text.held_at η levels case ps) (σ := Subst.id) (by rw [Expr.subst_id]; exact shows) (fits_places rfl fits)
  rw [Ctx.pi_subst] at first
  have next := Ctx.pi_applyFamily (σ := Subst.id) (xs₁ := hopes) (xs₂ := hopes') (by rw [Expr.subst_id]; exact first) fun own => by
    rw [Ctx.proj_substN, Expr.subst_subst, Ctx.proj_ofEntries, Subst.liftN_comp_append, wkN_append, Subst.comp_id, hoped_subst, lead_once, wkN_append, Expr.subst_id, vars]
    exact each own
  rw [Expr.subst_subst, Subst.liftN_comp_append, wkN_append, Subst.comp_id, due_subst, cased_subst, lead_once, wkN_append, Expr.subst_id, vars] at next
  exact next
def elimination (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin t.cases → Expr ζ ℓ n) : Eliminator ζ ℓ n t.sig :=
  ⟨args η levels ps, nofun, nofun, nofun, into, fun _ => motive, fun _ => minors, fun _ _ _ => .leaf⟩
/-- A value of the type itself among what MetaLean gives a premise, with what is shown of it. -/
def Text.lifted (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) (own : Fin (t.holds case)) : Lifting ζ ℓ (n + t.fields case) :=
  let is : Subst ζ ℓ t.indices (n + t.fields case) := text.aims levels (fun p => (ps p).wkN _) (fun field => .var (field.natAdd n)) own
  ⟨kind η levels (fun p => (ps p).wkN _) is, .zero, .app ((motive.wkN _).wk.apps fun i => (is i).wk) (.var (Fin.last _)), .prop⟩
/-- What MetaLean gives a premise: the values of other types, and then each of the type itself with what is shown of it. -/
def Text.gives (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) : Ctx ζ ℓ n (n + t.fields case + 2 * t.holds case) :=
  (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)) ++ Lifting.tele (text.lifted η levels ps motive case)
/-- All the case holds, in the order it stands, among what MetaLean gives. -/
def given_held (n : Nat) (case : Fin t.cases) : Fin (t.size case) → Expr ζ ℓ (n + t.fields case + 2 * t.holds case) := fun place => match t.turn case place with
  | .inl field => .var ((field.natAdd n).castAdd _)
  | .inr own => .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val, by omega⟩ : Fin (2 * t.holds case)))
def given_hopes (n : Nat) (case : Fin t.cases) : Fin (t.holds case) → Expr ζ ℓ (n + t.fields case + 2 * t.holds case) := fun own => .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val + 1, by omega⟩ : Fin (2 * t.holds case)))
theorem given_field (field : Fin (t.fields case)) : (given_held n case (at_field field) : Expr ζ ℓ _) = .var ((field.natAdd n).castAdd _) := by
  unfold given_held; rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem given_own (own : Fin (t.holds case)) : (given_held n case (at_own own) : Expr ζ ℓ _) = .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val, by omega⟩ : Fin (2 * t.holds case))) := by
  unfold given_held; rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
/-- A premise that takes what the case holds in its order and what is shown of it last, as MetaLean asks for it. -/
def turned (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) (shown : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (text.gives η levels ps motive case).lam ((((shown.wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case))
variable {minors : Fin t.cases → Expr ζ ℓ n}
theorem tele_alike {k : Nat} {one other : Fin k → Lifting ζ ℓ n} (same : ∀ j, (one j).type = (other j).type ∧ (one j).predicate = (other j).predicate) : Lifting.tele one = Lifting.tele other := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Lifting.tele]; rw [ih fun j => same j.castSucc]; simp only [Lifting.subst, same]
theorem field_is (at_ : (E.get η).block = text.block) : Eliminator.field E (elimination η levels ps into motive minors) 0 case = fun own => .ofEliminator ((elimination η levels ps into motive minors).subst (Subst.wkN _)) 0 (text.aims levels (fun p => (ps p).wkN _) (fun field => .var (field.natAdd n)) own) := by
  funext own
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  refine congrArg (Lifting.ofEliminator _ 0) (funext fun i => ?_)
  change (((text.aim case own i).subst (given _ _ _)){levels}).subst _ = _
  rw [Expr.instL_subst, Expr.subst_subst]
  refine congrArg (Expr.subst · _) (funext fun v => ?_)
  induction v using Fin.addCases with
  | left p => exact (congrArg (fun e : Expr ζ t.levels _ => (e{levels}).subst _) (Fin.append_left _ _ p)).trans ((Subst.liftN_castAdd _ _ _).trans (Fin.append_left (fun p => (ps p).wkN (t.fields case)) _ p).symm)
  | right f => exact (congrArg (fun e : Expr ζ t.levels _ => (e{levels}).subst _) (Fin.append_right _ _ f)).trans ((Subst.liftN_var _ _).trans (Fin.append_right _ (fun before : Fin (t.ahead case own) => (Expr.var ((before.castLE (t.ahead_low case own)).natAdd n) : Expr ζ ℓ _)) f).symm)
theorem gives_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseTele E 0 case = text.gives η levels ps motive case := by
  rw [Eliminator.caseTele, field_is at_, Text.gives]
  refine congrArg₂ (fun Δ Ξ => Tele.append Δ Ξ) ?_ (tele_alike fun own => ⟨?_, ?_⟩)
  · rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_]; rfl
  · change ((args η levels ps).subst (Subst.wkN _)).ind 0 _ = _
    rw [args_subst]; exact congrArg (kind η levels · _) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
  · simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult]; exact congrArg (fun motive : Expr ζ ℓ _ => Expr.app (motive.wk.apps _) _) (Expr.wkN_eq_subst _ _).symm
/-- What is to be shown of the case, there. -/
theorem goal_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseType E 0 case = text.due levels (fun p => ((ps p).wkN _).wkN _) ((motive.wkN _).wkN _) case (given_held n case) (made η levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case)) := by
  have ps_ : ps.comp ((Subst.wkN (t.fields case)).comp (Subst.wkN (2 * t.holds case))) = fun p => ((ps p).wkN _).wkN _ := funext fun p => wkN_twice
  have others_ : (CtorSig.caseOrdinary (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.fields case) → Expr ζ ℓ _) = others (given_held n case) := (funext given_field).symm
  have owns_ : (CtorSig.casePositive (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.holds case) → Expr ζ ℓ _) = owns (given_held n case) := (funext given_own).symm
  simp only [Eliminator.caseType, Eliminator.iotaType, Inductive.motiveResult, elimination, Eliminator.targetIndices]
  rw [args_subst, wkN_twice, Text.due, made]
  change Expr.app (Expr.apps _ (((E.get η).block.ctors 0 case).targetIndex levels (ps.comp _) (CtorSig.caseOrdinary ⟨t.fields case, t.holds case⟩))) ((args η levels _).ctor 0 case (CtorSig.caseOrdinary ⟨t.fields case, t.holds case⟩) (CtorSig.casePositive ⟨t.fields case, t.holds case⟩)) = _
  rw [target_is at_, ps_, others_, owns_]
theorem asked_subst : (asked text η levels ps motive case).subst σ = asked text η levels (ps.comp σ) (motive.subst σ) case := by
  have vars : ∀ place : Fin (t.size case), (Expr.var (place.natAdd n) : Expr ζ ℓ (n + t.size case)).subst (σ.liftN _) = .var (place.natAdd m) := fun place => Subst.liftN_var σ place
  have lead : Subst.comp (fun p => (ps p).wkN (t.size case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ := funext fun p => away
  rw [asked, Ctx.pi_subst, Ctx.pi_subst, Ctx.ofTypes_substN, asked]
  refine congrArg₂ Ctx.pi (congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofTypes (funext fun own => ?_))) (Ctx.substN_substN ..)
  · rw [away, due_subst, cased_subst, lead, away, funext vars]
  · rw [hoped_subst, lead, away, funext vars]
theorem motive_is (at_ : (E.get η).block = text.block) {s} : (elimination η levels ps into motive minors).motiveType s E = text.claims levels ps into (kind η levels) := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change Ctx.pi (Expr.forallE (((args η levels ps).subst (Subst.wkN _)).ind 0 _) _) _ = _
  rw [args_subst]
  exact congrArg (Ctx.pi · _) (congrArg (fun ps => Expr.forallE (kind η levels ps _) _) (funext fun p => (Expr.wkN_eq_subst _ _).symm))
theorem choices_same (at_ : (E.get η).block = text.block) (s c j) :
    E[Γ ++ ((E.get (elimination η levels ps into motive minors).args.head).block.ctors s c).ordinaryFieldTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params] ⊢
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j ≡
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j := by
  rw [IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  exact .leaf
/-- What a value is taken apart with: what is to be shown, and what shows it at each case. -/
structure Takes (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (shown : Fin t.cases → Expr ζ ℓ n) : Prop where
  allowed : text.block.RecAllowed E into
  params : E[Γ] ⊢ ps ⊣ text.params{levels}
  what : E[Γ] ⊢ motive : text.claims levels ps into (kind η levels)
  shows : ∀ case, E[Γ] ⊢ shown case : asked text η levels ps motive case
theorem gives_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : text.claims levels ps into (kind η levels)) (case : Fin t.cases) : E[Γ] ⊢ (text.gives η levels ps motive case) ctx := by
  let F := elimination η levels ps into motive fun _ => .prop
  have hp := (args_same (η := η) at_ params).params
  have := InductiveWF.caseTele_congr (F₁ := F) (F₂ := F) (s := 0) (c := case) (Γ := Γ) (sane.entryWF F.args.head).block rfl rfl hp fun j =>
    (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good 0 case j rfl rfl hp (fun i => i.elim0) rfl (fun s => (motive_is (minors := fun _ => .prop) at_).symm ▸ what) (choices_same at_ 0 case j)).1
  rw [gives_is at_] at this
  exact this.left
theorem fits_wkN {k m : Nat} {Δ : Ctx ζ ℓ 0 m} {xs : Subst ζ ℓ m n} {Ξ : Ctx ζ ℓ n (n + k)} (fit : E[Γ] ⊢ xs ⊣ Δ) : E[Γ ++ Ξ] ⊢ (fun p => (xs p).wkN k) ⊣ Δ := fun p => by
  have := (fit p).wkN (Δ := Ξ)
  rw [Expr.wkN_eq_subst ((Ctx.get _ _).subst _), Expr.subst_subst, show (xs.comp fun v => Expr.var (Ren.wkN k v)) = fun p => (xs p).wkN k from funext fun p => (Expr.wkN_eq_subst _ _).symm] at this
  exact this
/-- What MetaLean gives a premise is what the case holds, and what is shown of its own values. -/
theorem gives_fit (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : text.claims levels ps into (kind η levels)) (case : Fin t.cases) :
    E[Γ ++ text.gives η levels ps motive case] ⊢ ok ∧ E[Γ ++ text.gives η levels ps motive case] ⊢ (fun p => ((ps p).wkN _).wkN _) ⊣ text.params{levels} ∧
      Fits E (Γ ++ text.gives η levels ps motive case) text (kind η levels fun p => ((ps p).wkN _).wkN _) levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case) (given_held n case) ∧
      ∀ own, E[Γ ++ text.gives η levels ps motive case] ⊢ given_hopes n case own : text.hoped levels (fun p => ((ps p).wkN _).wkN _) ((motive.wkN _).wkN _) case (given_held n case) own := by
  let F := elimination η levels ps into motive fun _ => .prop
  have good_ := (gives_right at_ sane good params what case).appendCtxWF good
  have places := Eliminator.caseFields (Γ := Γ) (F := F) (E := E) (s := 0) (c := case) (motive := fun e T => E[Γ ++ F.caseTele E 0 case] ⊢ e : T) (by rw [gives_is at_]; exact good_.var)
  rw [gives_is at_] at places
  obtain ⟨fields, owned⟩ := places
  have lead : (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case)) : IndArgs ζ ℓ _ t.sig) = args η levels fun p => ((ps p).wkN _).wkN _ := by
    rw [args_subst, args_subst]; congr 1; funext p; exact (Expr.subst_subst ..).trans wkN_twice
  change ∀ f, E[_] ⊢ _ : ((E.get η).block.ctors 0 case).ordinaryFieldExpr (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))).levels (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))).params _ f at fields
  change ∀ j, E[_] ⊢ _ : ((E.get η).block.ctors 0 case).positiveFieldExpr (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))) _ j at owned
  rw [lead] at fields owned
  have others_ : others (given_held n case) = (CtorSig.caseOrdinary (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.fields case) → Expr ζ ℓ _) := funext given_field
  refine ⟨good_, ?_, ⟨fun field => ?_, fun own => ?_⟩, fun own => ?_⟩
  · rw [Text.gives, ← Tele.append_assoc]; exact fits_wkN (fits_wkN params)
  · have := fields field
    rw [lies_is at_] at this
    rw [given_field, others_]
    exact this
  · have := owned own
    rw [owned_is at_] at this
    rw [given_own, others_]; exact this
  · have there := good_.var (Fin.natAdd (n + t.fields case) (⟨2 * own.val + 1, by omega⟩ : Fin (2 * t.holds case)))
    rw [Text.gives, ← Tele.append_assoc] at there ⊢
    have type := Ctx.get_subst_append_right (Γ ++ (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case))) (Lifting.tele (text.lifted η levels ps motive case)) (fun v => .var (v.castAdd _)) (fun f => .var (f.natAdd _)) ⟨2 * own.val + 1, by omega⟩
    rw [show Fin.append (fun v : Fin (n + t.fields case) => (.var (v.castAdd (2 * t.holds case)) : Expr ζ ℓ _)) (fun f => .var (f.natAdd _)) = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var), (Lifting.tele_proj _ own).2] at type
    refine (congrArg (Defeq E _ _ _) ?_).mp there
    refine (Expr.subst_id _).symm.trans (type.trans ?_)
    -- where its type is read, what is shown of it is seen from past all given before
    let past : Subst ζ ℓ (n + t.fields case + (2 * own.val + 1)) (n + t.fields case + 2 * t.holds case) := Fin.append (fun v => .var (v.castAdd _)) fun j => .var (Fin.natAdd (n + t.fields case) (j.castLE (by omega)))
    have moved : ∀ e : Expr ζ ℓ (n + t.fields case), Expr.subst past (e.subst (Subst.wkN (2 * own.val))).wk = e.wkN _ := fun e => by
      rw [← Expr.subst_wk, Expr.subst_subst, Expr.subst_subst, Expr.wkN_eq_subst]
      refine congrArg (Expr.subst · e) (funext fun v => ?_)
      change past (v.castAdd (2 * own.val + 1)) = _
      exact Fin.append_left _ _ v
    rw [Text.hoped, given_own, others_]
    simp only [Lifting.subst, Text.lifted, Expr.subst, Expr.subst_apps, Subst.lift_last, Expr.wk_subst_lift]
    refine congrArg₂ Expr.app (congrArg₂ Expr.apps (moved _) (funext fun i => (moved _).trans ?_)) (Fin.append_right _ _ (Fin.last (2 * own.val)))
    rw [Expr.wkN_eq_subst]
    refine (congrFun (aims_subst (σ := Subst.wkN (2 * t.holds case)) (own := own)) i).trans ?_
    refine congrArg₂ (fun ps xs => text.aims levels ps xs own i) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun field => ?_)
    rfl
theorem asked_wkN {k : Nat} : (asked text η levels ps motive case).wkN k = asked text η levels (fun p => (ps p).wkN k) (motive.wkN k) case := by
  rw [Expr.wkN_eq_subst, asked_subst, ← Expr.wkN_eq_subst]; congr 1; funext p; exact (Expr.wkN_eq_subst _ _).symm
theorem goal_wkN {k : Nat} : (text.claims levels ps into (kind η levels)).wkN k = text.claims levels (fun p => (ps p).wkN k) into (kind η levels) := by
  rw [Expr.wkN_eq_subst, claims_subst (type := fun {_} => kind η levels) kind_subst]; exact congrArg (text.claims levels · into _) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
variable {shown : Fin t.cases → Expr ζ ℓ n}
/-- So turned a premise is what MetaLean asks for. -/
theorem turned_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (case : Fin t.cases) :
    E[Γ] ⊢ turned text η levels ps motive case (shown case) : (elimination η levels ps into motive minors).caseFnType E 0 case ∧
      E[Γ ++ text.gives η levels ps motive case] ⊢ ((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case) : (elimination η levels ps into motive minors).caseType E 0 case := by
  obtain ⟨good_, params_, fits, hopes⟩ := gives_fit (η := η) at_ sane good takes.params takes.what case
  have shows := ((takes.shows case).wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele (text.lifted η levels ps motive case))
  have what := (takes.what.wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele (text.lifted η levels ps motive case))
  rw [Tele.append_assoc, asked_wkN, asked_wkN] at shows
  rw [Tele.append_assoc, goal_wkN, goal_wkN] at what
  have given_ := asked_given shows (fits.called at_ right params_) hopes
  have body := Defeq.defeqDF (claims_given (type := fun {_} => kind η levels) kind_subst what (targets_fit right params_ fits.others) (cased_is at_ sane right params_ fits)) given_
  rw [Eliminator.caseFnType, gives_is at_, goal_is at_]
  exact ⟨Ctx.lam_congr (gives_right at_ sane good takes.params takes.what case) body, body⟩
/-- A value taken apart, with premises that take what a case holds in its order. -/
def taken (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (shown : Fin t.cases → Expr ζ ℓ n) (is : Subst ζ ℓ t.indices n) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).apply 0 is of
theorem taken_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (spots : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ text.all{levels}) {of' : Expr ζ ℓ n} (of_ : E[Γ] ⊢ of ≡ of' : kind η levels ps is) : E[Γ] ⊢ taken text η levels ps into motive shown is of ≡ taken text η levels ps into motive shown is' of' : .app (motive.apps is) of := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  exact Defeq.recr (F₁ := F) (F₂ := F) (s := 0) (is₁ := is) (is₂ := is') (args_same at_ takes.params) rfl (fun i => i.elim0) (fun i => i.elim0) rfl (by rw [show F.args.head = η from rfl, at_]; exact takes.allowed)
    (fun _ => by rw [motive_is at_]; exact takes.what) (fun s c => by obtain rfl := Fin.eq_zero s; exact (turned_typed at_ sane right good takes c).1) (choices_same at_) (by rw [show F.args.head = η from rfl, at_]; exact (all_are.mp spots).2) of_
/-- It computes at each case to what shows it there, given all the case holds and each of its own values taken apart. -/
theorem taken_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (fits : Fits E Γ text (kind η levels ps) levels ps case held held) :
    E[Γ] ⊢ taken text η levels ps into motive shown (text.targets levels ps case (others held)) (made η levels ps case held) ≡ ((shown case).apps held).apps (fun own => taken text η levels ps into motive shown (text.aims levels ps (others held) own) (held (at_own own))) : text.due levels ps motive case held (made η levels ps case held) := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  have head : F.args.head = η := rfl
  have params := (args_same (η := η) at_ takes.params).params
  have fields : ∀ f, E[Γ] ⊢ others held f : ((E.get F.args.head).block.ctors 0 case).ordinaryFieldExpr F.args.levels F.args.params (others held) f := fun f => (lies_is (η := η) at_ _ f).symm ▸ fits.others f
  have a := fun s => (motive_is at_ (s := s) (into := into) (motive := motive) (minors := fun case => turned text η levels ps motive case (shown case))) ▸ takes.what
  have b : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c := fun s c => by obtain rfl := Fin.eq_zero s; exact (turned_typed at_ sane right good takes c).1
  have c : ∀ i, E[Γ] ⊢ owns held i : ((E.get F.args.head).block.ctors 0 case).positiveFieldExpr F.args (others held) i := fun i => (owned_is (ps := ps) (fds := others held) (i := i) at_).symm ▸ fits.owns i
  have allowed : (E.get F.args.head).block.RecAllowed E into := by rw [head, at_]; exact takes.allowed
  have left := Eliminator.iotaLhs_hasType (F := F) (s := 0) (c := case) sane (.id good) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have right_ := Eliminator.iotaRhs_hasType (F := F) (s := 0) (c := case) sane good params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have targets_ : F.targetIndices E 0 case (others held) = text.targets levels ps case (others held) := target_is (η := η) at_
  have type_is : F.iotaType E 0 case (others held) (owns held) = text.due levels ps motive case held (made η levels ps case held) := by rw [Eliminator.iotaType, targets_]; rfl
  have left_is : F.iotaLhs E 0 case (others held) (owns held) = taken text η levels ps into motive shown (text.targets levels ps case (others held)) (made η levels ps case held) := by rw [Eliminator.iotaLhs, targets_]; rfl
  have hopes_ : F.iotaIH E 0 case (others held) (owns held) = fun own => taken text η levels ps into motive shown (text.aims levels ps (others held) own) (held (at_own own)) := by
    funext own
    rw [Eliminator.iotaIH, field_is at_]
    change ((Lifting.ofEliminator _ _ _).subst _).value.inst (held (at_own own)) = _
    rw [Lifting.ofEliminator_subst, Eliminator.subst_subst, Subst.wkN_comp_append, Eliminator.subst_id]
    simp only [Lifting.ofEliminator, Expr.inst]
    rw [Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_extend, Eliminator.subst_id]
    refine congrArg₂ (fun is x => Eliminator.apply F 0 is x) (funext fun i => ?_) (Subst.extend_last _ _)
    change Expr.subst _ (Expr.wk _) = _
    rw [Expr.wk_subst_extend, Expr.subst_id]
    refine (congrFun aims_subst i).trans (congrArg₂ (fun ps xs => text.aims levels ps xs own i) lead_once (funext fun field => Fin.append_right _ _ field))
  have opened := Eliminator.iotaRhs_lam_of_fields (F := F) (s := 0) (c := case) (fs := others held) (xs := owns held) sane (.id good) (by
      have := (turned_typed (minors := fun case => turned text η levels ps motive case (shown case)) at_ sane right good takes case).2
      rwa [← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_] at this) (by
      change turned text η levels ps motive case (shown case) = _
      rw [turned, ← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_]) params
    (fun j => (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good 0 case j rfl rfl params (fun i => i.elim0) rfl a (choices_same at_ 0 case j)).2 (fun i => i.elim0) allowed b (choices_same at_)) fields c
  have opened_is : (((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case)).subst (CtorSig.caseSubst ⟨t.fields case, t.holds case⟩ (others held) (owns held) (F.iotaIH E 0 case (others held) (owns held))) = ((shown case).apps held).apps (fun own => taken text η levels ps into motive shown (text.aims levels ps (others held) own) (held (at_own own))) := by
    rw [Expr.subst_apps, Expr.subst_apps, CtorSig.caseSubst, wkN_append, wkN_append, Expr.subst_id, hopes_]
    refine congrArg₂ (fun held hopes => ((shown case).apps held).apps hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field]; exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
    · rw [given_own]; exact (Fin.append_right _ _ _).trans (Fin.interleave_left _ _ own)
    · exact (Fin.append_right _ _ _).trans (Fin.interleave_right _ _ own)
  rw [opened_is] at opened
  rw [type_is] at left right_ opened
  rw [left_is] at left
  have whole_ := claims_given (type := fun {_} => kind η levels) kind_subst takes.what (targets_fit right takes.params fits.others) (made_same at_ sane good takes.params fits)
  rcases takes.allowed with large | rfl
  · have := Defeq.iota (F := F) (s := 0) (c := case) (by rw [head, at_]; exact large) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) a b (choices_same at_) fields c (by rw [type_is]; exact whole_) (by rw [type_is, left_is]; exact left) (by rw [type_is]; exact right_)
    rw [type_is, left_is] at this
    exact this.trans opened
  · exact .proofIrrel whole_ left opened.right

/-! ### Its recursor, a function of its parameters, of what is to be shown, of what shows it at each case, of the indices and of a value -/

theorem fits_vars {k : Nat} {Δ : Ctx ζ ℓ 0 (n + k)} (good : E[Δ] ⊢ ok) : E[Δ] ⊢ Fin.append (fun p => .var (p.castAdd k)) (fun place => .var (place.natAdd n)) ⊣ Δ := by
  rw [show Fin.append (fun p => .var (p.castAdd k)) (fun place => .var (place.natAdd n)) = (Expr.var : Subst ζ ℓ (n + k) _) from Fin.append_castAdd_natAdd (f := Expr.var)]; exact var_fits good
theorem comp_wkN {k : Nat} : ps.comp (fun p => (.var (p.castAdd k) : Expr ζ ℓ (n + k))) = fun p => (ps p).wkN _ := funext fun _ => (Expr.wkN_eq_subst _ _).symm
/-- What shows it at a case is a proposition or a type. -/
theorem asked_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : text.claims levels ps into (kind η levels)) (case : Fin t.cases) : ∃ u, E[Γ] ⊢ asked text η levels ps motive case : .sort u := by
  have good_ := held_at_right (levels := levels) (case := case) at_ right good params
  obtain ⟨_, fits⟩ := entries_fit.mp (fits_vars good_)
  rw [comp_wkN] at fits
  have params_ := fits_wkN (Ξ := text.held_at η levels case ps) params
  have fits_ := fits.kind at_ right params_
  have what_ := what.wkN (Δ := text.held_at η levels case ps)
  rw [goal_wkN] at what_
  have hopes : ∀ own, E[Γ ++ text.held_at η levels case ps] ⊢ text.hoped levels (fun p => (ps p).wkN _) (motive.wkN _) case (fun place => .var (place.natAdd n)) own : .sort into := fun own => claims_given (type := fun {_} => kind η levels) kind_subst what_ (aims_fit right params_ own fun before _ => fits_.others before) (fits_.owns own)
  have good__ := TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun own => ⟨_, trivial, hopes own⟩) good_
  have body := (claims_given (type := fun {_} => kind η levels) kind_subst what_ (targets_fit right params_ fits_.others) (cased_is at_ sane right params_ fits_)).left.wkN (Δ := Ctx.ofTypes (text.hoped levels (fun p => (ps p).wkN _) (motive.wkN _) case fun place => .var (place.natAdd n)))
  rw [Expr.wkN_sort] at body
  obtain ⟨_, inner⟩ := Ctx.pi_isType good__ body
  exact Ctx.pi_isType good_ inner
/-- The indices stand where the parameters fit. -/
theorem spots_right (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) : E[Γ ++ text.spots levels ps] ⊢ ok ∧ E[Γ ++ text.spots levels ps] ⊢ Fin.append (fun p => (ps p).wkN _) (fun i => .var (i.natAdd n)) ⊣ text.all{levels} := by
  have indices := right.indices.instLevel (Q := fun _ => True) levels fun _ => trivial
  refine ⟨(indices.substitution params).appendCtxWF good, ?_⟩
  have := SubstEq.liftN indices params
  rw [show ps.liftN t.indices = Fin.append (fun p => (ps p).wkN _) fun i => .var (i.natAdd n) from funext fun v => by
    induction v using Fin.addCases with
    | left p => rw [Fin.append_left]; exact Subst.liftN_castAdd ..
    | right i => rw [Fin.append_right]; exact Subst.liftN_var ..] at this
  rw [Text.all, Ctx.instL_append]; exact this
/-- What is said of the type as a word is said of the type. -/
theorem claims_same (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) : ∃ l, E[Γ] ⊢ text.claims levels ps into (called text η levels) ≡ text.claims levels ps into (kind η levels) : .sort l := by
  obtain ⟨good_, fit⟩ := spots_right right good params
  exact pi_same good_ (.forallEDF (called_is at_ right fit) .sortDF .sortDF)
/-- What holds in a context and at indices holds in the context with the indices behind. -/
theorem spots_behind {k : Nat} {Δ : Ctx ζ ℓ 0 k} {lead : Subst ζ ℓ t.params k} {xs : Subst ζ ℓ k n} (params : E[Γ] ⊢ lead.comp xs ⊣ text.params{levels}) : E[Γ] ⊢ Fin.append xs is ⊣ Δ ++ text.spots levels lead ↔ E[Γ] ⊢ xs ⊣ Δ ∧ E[Γ] ⊢ Fin.append (lead.comp xs) is ⊣ text.all{levels} := by
  have first : ∀ p, (Ctx.get (p.castAdd t.indices) (Δ ++ text.spots levels lead)).subst (Fin.append xs is) = (Ctx.get p Δ).subst xs := fun p => by rw [Ctx.get_append, wkN_append]
  have next : ∀ i : Fin t.indices, (Ctx.get (i.natAdd k) (Δ ++ text.spots levels lead)).subst (Fin.append xs is) = text.block.indexType levels 0 (lead.comp xs) is i := fun i => by
    rw [Ctx.get_subst_append_right]; exact Inductive.indexTele_proj_subst (I := text.block) (ls := levels) 0 lead xs is i
  constructor
  · intro fit
    refine ⟨fun p => ?_, all_are.mpr ⟨params, fun i => ?_⟩⟩
    · have := fit (p.castAdd _); rwa [first, Fin.append_left] at this
    · have := fit (i.natAdd _); rwa [next, Fin.append_right] at this
  · rintro ⟨early, late⟩ v
    induction v using Fin.addCases with
    | left p => rw [first, Fin.append_left]; exact early p
    | right i => rw [next, Fin.append_right]; exact (all_are.mp late).2 i
/-- What a type's recursor and its rules share, as one: the parameters, what is to be shown, and what shows it at each case. -/
abbrev Shares (t : Branching) (ζ : Sigs) (ℓ n : Nat) := Subst ζ ℓ (t.params + 1 + t.cases) n
namespace Shares
def leads (xs : Shares t ζ ℓ n) : Subst ζ ℓ t.params n := fun p => xs (p.castSucc.castAdd t.cases)
def goal (xs : Shares t ζ ℓ n) : Expr ζ ℓ n := xs ((Fin.last t.params).castAdd t.cases)
def shows (xs : Shares t ζ ℓ n) : Fin t.cases → Expr ζ ℓ n := fun case => xs (case.natAdd (t.params + 1))
/-- The same, seen from past the indices and a value. -/
def within (all : Shares t ζ ℓ n) : Shares t ζ ℓ (n + t.indices + 1) := fun p => ((all p).wkN _).wk
end Shares
/-- The shared, indices and a value, in a row. -/
def row (all : Shares t ζ ℓ n) (is : Subst ζ ℓ t.indices n) (of : Expr ζ ℓ n) : Subst ζ ℓ (t.params + 1 + t.cases + t.indices + 1) n := Subst.extend (Fin.append all is) of
theorem row_last {all : Shares t ζ ℓ n} : row all is of (Fin.last _) = of := Subst.extend_last _ _
theorem row_early {all : Shares t ζ ℓ n} (v : Fin (t.params + 1 + t.cases + t.indices)) : row all is of v.castSucc = Fin.append all is v := Fin.snoc_castSucc (α := fun _ => Expr ζ ℓ n) ..
/-- What they are, as binders. -/
def shared (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + 1 + t.cases) :=
  (text.params{levels}.snoc (text.claims levels .var into (called text η levels))) ++ Ctx.ofTypes fun case => asked text η levels (fun p : Fin t.params => .var p.castSucc) (.var (Fin.last t.params)) case
variable {all : Shares t ζ ℓ n}
theorem shared_fits : E[Γ] ⊢ all ⊣ shared text η levels into ↔ E[Γ] ⊢ all.leads ⊣ text.params{levels} ∧ E[Γ] ⊢ all.goal : text.claims levels all.leads into (called text η levels) ∧ ∀ case, E[Γ] ⊢ all.shows case : asked text η levels all.leads all.goal case := by
  have early : ∀ {e : Expr ζ ℓ (t.params + 1)}, (e.wkN t.cases).subst all = e.subst fun p => all (p.castAdd t.cases) := fun {e} => by rw [Expr.wkN_eq_subst, Expr.subst_subst]; rfl
  have asks_ : ∀ case, (asked text η levels (fun p : Fin t.params => (.var p.castSucc : Expr ζ ℓ (t.params + 1))) (.var (Fin.last t.params)) case).subst (fun p => all (p.castAdd t.cases)) = asked text η levels all.leads all.goal case := fun case => by rw [asked_subst]; rfl
  have what_ : (text.claims levels .var into (called text η levels)).subst (Fin.init fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) = text.claims levels all.leads into (called text η levels) := by rw [claims_subst (type := fun {_} => called text η levels) called_subst]; rfl
  constructor
  · intro fit
    have first : E[Γ] ⊢ (fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) ⊣ (text.params{levels}.snoc (text.claims levels .var into (called text η levels))) := fun p => by
      have := fit (p.castAdd t.cases)
      rwa [shared, Ctx.get_append, early] at this
    obtain ⟨params, what⟩ := fits_more.mp first
    rw [what_] at what
    refine ⟨params, what, fun case => ?_⟩
    have := fit (case.natAdd (t.params + 1))
    rwa [shared, Ctx.get_append_ofTypes, early, asks_] at this
  · rintro ⟨params, what, minors⟩ p
    induction p using Fin.addCases with
    | left p =>
      have first := (fits_more (xs := fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) (t := text.claims levels .var into (called text η levels))).mpr ⟨params, by rw [what_]; exact what⟩ p
      rw [shared, Ctx.get_append, early]; exact first
    | right case => rw [shared, Ctx.get_append_ofTypes, early, asks_]; exact minors case
theorem shared_takes (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : Takes E Γ text η levels all.leads into all.goal all.shows := by
  obtain ⟨params, what, minors⟩ := shared_fits.mp fit
  exact ⟨allowed, params, .defeqDF (claims_same at_ right good params).choose_spec what, minors⟩
theorem shared_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[shared text η levels into] ⊢ ok := by
  have params := params_right (levels := levels) right
  have good := params.snoc ⟨_, (claims_same (η := η) (into := into) at_ right params (var_fits params)).choose_spec.left⟩
  have both := fits_more.mp (var_fits good)
  refine TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun case => ?_) good
  have first := both.1
  have what := both.2
  rw [claims_subst (type := fun {_} => called text η levels) called_subst] at what
  obtain ⟨u, lies⟩ := asked_right (motive := .var (Fin.last t.params)) at_ sane right good first (into := into) (.defeqDF (claims_same at_ right good first).choose_spec what) case
  exact ⟨u, trivial, lies⟩
theorem turned_subst {one : Expr ζ ℓ n} : (turned text η levels ps motive case one).subst σ = turned text η levels (ps.comp σ) (motive.subst σ) case (one.subst σ) := by
  have split : ∀ {n : Nat} {ps : Subst ζ ℓ t.params n} {motive : Expr ζ ℓ n} {body : Expr ζ ℓ (n + t.fields case + 2 * t.holds case)}, (text.gives η levels ps motive case).lam body = (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)).lam ((Lifting.tele (text.lifted η levels ps motive case)).lam body) := by
    intros; rw [Text.gives, Ctx.lam, Tele.foldr_append]
  rw [turned, turned, split, split, Ctx.lam_subst, Ctx.lam_subst, Lifting.tele_subst, Ctx.substN_substN]
  refine congrArg (fun body => Ctx.lam body _) (congrArg₂ Ctx.lam ?_ (congrArg Lifting.tele (funext fun own => ?_)))
  · rw [Expr.subst_apps, Expr.subst_apps, away, away]
    refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field, given_field]
      exact (Subst.liftN_castAdd _ _ _).trans ((congrArg (Expr.wkN · _) (Subst.liftN_var σ field)).trans (Expr.var_wkN _ _))
    · rw [given_own, given_own]; exact Subst.liftN_var _ _
    · exact Subst.liftN_var _ _
  · have is : (text.aims levels (fun p => (ps p).wkN (t.fields case)) (fun field => .var (field.natAdd n)) own).comp (σ.liftN _) = text.aims levels (fun p => ((ps.comp σ) p).wkN _) (fun field => .var (field.natAdd m)) own := by
      rw [aims_subst]; exact congrArg₂ (fun ps xs => text.aims levels ps xs own) (funext fun p => away) (funext fun field => Subst.liftN_var σ field)
    simp only [Text.lifted, Lifting.subst, kind_subst, Expr.subst, Expr.subst_apps, Expr.wk_subst_lift, Subst.lift_last, away]
    rw [is, show Subst.comp (fun p => (ps p).wkN (t.fields case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ from funext fun p => away]
    exact congrArg (fun is => (⟨_, .zero, .app (Expr.apps _ is) _, .prop⟩ : Lifting ζ ℓ _)) (funext fun i => congrArg Expr.wk (congrFun is i))
@[simp] theorem taken_subst : (taken text η levels ps into motive shown is of).subst σ = taken text η levels (ps.comp σ) into (motive.subst σ) (fun case => (shown case).subst σ) (is.comp σ) (of.subst σ) := by
  rw [taken, Eliminator.apply_subst, taken]
  refine congrArg (fun F => Eliminator.apply F 0 _ _) ?_
  simp only [elimination, Eliminator.subst, args_subst, turned_subst]; congr 1 <;> exact none_is
/-- What the recursor takes: the shared, the indices and a value there. -/
def taking (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + 1 + t.cases + t.indices + 1) :=
  (shared text η levels into ++ text.spots levels (Shares.leads (t := t) .var)).snoc (called text η levels (fun p => (Shares.leads (t := t) .var p).wkN _) fun i => .var (i.natAdd _))
/-- The recursor: a value taken apart. -/
def recursor (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Expr.var
  (taking text η levels into).lam (taken text η levels all.within.leads into all.within.goal all.within.shows (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)))
def recursor_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Expr.var
  (taking text η levels into).pi (.app (all.within.goal.apps fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)))
variable {all : Shares t ζ ℓ n}
/-- What it takes fits place by place. -/
theorem taking_fits (at_ : (E.get η).block = text.block) (right : text.Right E) : E[Γ] ⊢ row all is of ⊣ taking text η levels into ↔ E[Γ] ⊢ all ⊣ shared text η levels into ∧ E[Γ] ⊢ Fin.append all.leads is ⊣ text.all{levels} ∧ E[Γ] ⊢ of : kind η levels all.leads is := by
  have value : (called text η levels (fun p => (Shares.leads (t := t) (.var : Shares t ζ ℓ _) p).wkN _) fun i => .var (i.natAdd _)).subst (Fin.append all is) = called text η levels all.leads is := by
    rw [called_subst]; exact congrArg₂ (called text η levels) (funext fun p => wkN_append) (funext fun i => Fin.append_right _ _ i)
  rw [taking, fits_more, show Fin.init (row all is of) = Fin.append all is from funext row_early, show (row all is of) (Fin.last _) = of from row_last, value]
  constructor
  · rintro ⟨early, last⟩
    have shared_ : E[Γ] ⊢ all ⊣ shared text η levels into := fun p => by
      have := early (p.castAdd _); rwa [Ctx.get_append, wkN_append, Fin.append_left] at this
    obtain ⟨_, spots⟩ := (spots_behind (lead := Shares.leads (t := t) .var) (shared_fits.mp shared_).1).mp early
    exact ⟨shared_, spots, .defeqDF (called_is at_ right spots) last⟩
  · rintro ⟨shared_, spots, last⟩
    exact ⟨(spots_behind (lead := Shares.leads (t := t) .var) (shared_fits.mp shared_).1).mpr ⟨shared_, spots⟩, .defeqDF (called_is at_ right spots).symm last⟩
theorem taking_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[taking text η levels into] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  obtain ⟨good_, fit⟩ := spots_right right good (shared_fits.mp (var_fits good)).1
  exact good_.snoc ⟨_, (called_is at_ right fit).left⟩
theorem recursor_body (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) :
    E[taking text η levels into] ⊢ taken text η levels (Shares.within (t := t) .var).leads into (Shares.within (t := t) .var).goal (Shares.within (t := t) .var).shows (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) :
      .app ((Shares.within (t := t) .var).goal.apps fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) := by
  have good := taking_right (levels := levels) (into := into) at_ sane right
  have fit := var_fits good
  have vars : (Expr.var : Subst ζ ℓ (t.params + 1 + t.cases + t.indices + 1) _) = row (Shares.within (t := t) .var) (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) := funext fun v => by
    induction v using Fin.lastCases with
    | last => exact (row_last (all := Shares.within (t := t) .var)).symm
    | cast v =>
      refine Eq.trans ?_ (row_early _).symm
      induction v using Fin.addCases with
      | left p => rw [Fin.append_left]; exact ((congrArg Expr.wk (Expr.var_wkN _ _)).trans Chain.var_wk).symm
      | right i => rw [Fin.append_right]
  rw [vars] at fit
  obtain ⟨shared_, spots, last⟩ := (taking_fits at_ right).mp fit
  exact taken_same at_ sane right good (shared_takes at_ right good allowed shared_) spots last
theorem recursor_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) : E[.nil] ⊢ recursor text η levels into : recursor_type text η levels into :=
  closed_typed (taking_right at_ sane right) (recursor_body at_ sane right allowed)
/-- The recursor given the shared, indices and a value there. -/
def again (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (is : Subst ζ ℓ t.indices n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := (recursor text η levels into).wkClosed.apps (row all is of)
theorem again_subst : (again text η levels into all is of).subst σ = again text η levels into (all.comp σ) (is.comp σ) (of.subst σ) := by
  rw [again, Expr.subst_apps, Expr.wkClosed_subst, again]
  refine congrArg _ (funext fun v => ?_)
  induction v using Fin.lastCases with
  | last => exact (congrArg (Expr.subst σ) row_last).trans row_last.symm
  | cast v => exact (congrArg (Expr.subst σ) (row_early _)).trans ((congrFun (Subst.append_comp ..) v).trans (row_early _).symm)
/-- The value comes last. -/
theorem again_is : again text η levels into all is of = ((recursor text η levels into).wkClosed.apps (Fin.append all is)).app of := by
  rw [again, Expr.apps_last, row_last]; exact congrArg (fun xs => Expr.app (Expr.apps _ xs) _) (funext row_early)
/-- Whatever of such a type is given to the recursor is taken apart. -/
theorem recursor_applied (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (spots : E[Γ] ⊢ Fin.append all.leads is ⊣ text.all{levels}) (of_ : E[Γ] ⊢ of : kind η levels all.leads is) :
    E[Γ] ⊢ again text η levels into all is of ≡ taken text η levels all.leads into all.goal all.shows is of : .app (all.goal.apps is) of := by
  have first := closed_applied (taking_right at_ sane right) (recursor_body (levels := levels) at_ sane right allowed) ((taking_fits at_ right).mpr ⟨fit, spots, of_⟩)
  have within_ : (Shares.within (t := t) (.var : Shares t ζ ℓ _)).comp (row all is of) = all := funext fun p => by
    change (((Expr.var p : Expr ζ ℓ _).wkN _).wk).subst _ = _
    rw [row, Expr.wk_subst_extend, wkN_append]; rfl
  have is_ : Subst.comp (fun i : Fin t.indices => (.var (i.natAdd (t.params + 1 + t.cases)).castSucc : Expr ζ ℓ _)) (row all is of) = is := funext fun i => (row_early _).trans (Fin.append_right _ _ i)
  refine (congrArg₂ (Defeq E Γ _) ?_ ?_).mp first
  · rw [taken_subst]
    congr 1
    · exact funext fun p => congrFun within_ _
    · exact congrFun within_ _
    · exact funext fun case => congrFun within_ _
    · exact row_last
  · rw [Expr.subst, Expr.subst_apps]
    exact congrArg₂ Expr.app (congrArg₂ Expr.apps (congrFun within_ _) is_) row_last

/-! ### What the recursor computes to, as a function of the shared and of what the case holds -/

/-- What shows it at the case, given all the case holds and the recursor at each of its own values. -/
def fed (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  ((all.shows case).apps held).apps fun own => again text η levels into all (text.aims levels all.leads (others held) own) (held (at_own own))
theorem fed_subst : (fed text η levels into all case held).subst σ = fed text η levels into (all.comp σ) case fun place => (held place).subst σ := by
  rw [fed, Expr.subst_apps, Expr.subst_apps, fed]; congr 1; funext own; rw [again_subst, aims_subst]; rfl
/-- What the rule at a case is in: the shared, and what the case holds. -/
def beside (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : Fin t.cases) : Ctx ζ ℓ 0 (t.params + 1 + t.cases + t.size case) := shared text η levels into ++ text.held_at η levels case (Shares.leads (t := t) .var)
/-- What the recursor computes to at a case. -/
def rule (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 :=
  (beside text η levels into case).lam (fed text η levels into (fun p => .var (p.castAdd _)) case fun place => .var (place.natAdd _))
theorem beside_fits : E[Γ] ⊢ Fin.append all held ⊣ beside text η levels into case ↔ E[Γ] ⊢ all ⊣ shared text η levels into ∧ Fits E Γ text (called text η levels all.leads) levels all.leads case held held := entries_fit (lead := Shares.leads (t := t) .var)
theorem beside_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[beside text η levels into case] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  exact held_at_right at_ right good (shared_fits.mp (var_fits good)).1
/-- A value taken apart at a case is what shows it there, given the recursor at each value of the type itself. -/
theorem fed_again (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kind η levels all.leads) levels all.leads case held held) :
    E[Γ] ⊢ taken text η levels all.leads into all.goal all.shows (text.targets levels all.leads case (others held)) (made η levels all.leads case held) ≡ fed text η levels into all case held : text.due levels all.leads all.goal case held (made η levels all.leads case held) := by
  have takes := shared_takes at_ right good allowed fit
  have first := taken_computes at_ sane right good takes fits
  have next := asked_given (takes.shows case) (fits.called at_ right takes.params) fun own => (recursor_applied at_ sane right allowed fit (aims_fit right takes.params own fun before _ => fits.others before) (fits.owns own)).symm
  exact first.trans ((next.left.uniqTy sane good first.right).conv next)
/-- A rule given these is that. -/
theorem rule_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kind η levels all.leads) levels all.leads case held held) :
    ∃ A, E[Γ] ⊢ (rule text η levels into case).wkClosed.apps (Fin.append all held) ≡ fed text η levels into all case held : A := by
  have good_ := beside_right (levels := levels) (into := into) (case := case) at_ sane right
  have fit_ := fits_vars good_
  obtain ⟨early, late⟩ := beside_fits.mp fit_
  have inner := (fed_again at_ sane right good_ allowed early (late.kind at_ right (shared_fits.mp early).1)).right
  have := closed_applied good_ inner (beside_fits.mpr ⟨fit, fits.called at_ right (shared_fits.mp fit).1⟩)
  rw [fed_subst] at this
  have lead : Subst.comp (fun p : Fin (t.params + 1 + t.cases) => (.var (p.castAdd (t.size case)) : Expr ζ ℓ _)) (Fin.append all held) = all := funext fun p => Fin.append_left _ _ p
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd (t.params + 1 + t.cases)) : Expr ζ ℓ _).subst (Fin.append all held)) = held := funext fun p => Fin.append_right _ _ p
  rw [lead, rest] at this
  exact ⟨_, this⟩
/-- The recursor computes at each case as its rule does, both given the shared and all the case holds. -/
theorem recursor_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kind η levels all.leads) levels all.leads case held held)
    (spots : E[Γ] ⊢ Fin.append all.leads is ≡ Fin.append all.leads (text.targets levels all.leads case (others held)) ⊣ text.all{levels}) (major : E[Γ] ⊢ of ≡ made η levels all.leads case held : kind η levels all.leads is) :
    ∃ A, E[Γ] ⊢ again text η levels into all is of ≡ (rule text η levels into case).wkClosed.apps (Fin.append all held) : A := by
  have one := recursor_applied at_ sane right allowed fit (fun v => (spots v).left) major.left
  have two := taken_same at_ sane right good (shared_takes at_ right good allowed fit) spots major
  have three := fed_again at_ sane right good allowed fit fits
  obtain ⟨_, four⟩ := rule_is at_ sane right allowed fit fits
  have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
  exact ⟨_, join one (join two (join three four.symm))⟩

/-! ### Its words given lists, as terms are -/

theorem kind_never (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ kind η levels ps is ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, kind, IndArgs.ind, eval_eq E Γ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e
theorem called_never (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ Fin.append ps is ⊣ text.all{levels}) (domain body) : ¬ E[Γ] ⊢ called text η levels ps is ≡ .forallE domain body typ := fun same =>
  kind_never sane good ((TypeEq.ofDefEq (called_is at_ right fit).symm).trans same)
theorem listed_append {one other : List (Expr ζ ℓ n)} {count more : Nat} (long : one.length = count) : (listed (one ++ other) : Subst ζ ℓ (count + more) n) = Fin.append (listed one) (listed other) := funext fun place => by
  subst long
  induction place using Fin.addCases with
  | left place => rw [Fin.append_left]; exact congrArg (·.getD .prop) (List.getElem?_append_left place.isLt)
  | right place => rw [Fin.append_right]; exact congrArg (·.getD .prop) ((List.getElem?_append_right (Nat.le_add_right _ _)).trans (congrArg (other[·]?) (Nat.add_sub_cancel_left _ _)))
/-- The parameters and what a case holds, in a list. -/
def list_leads (case : Fin t.cases) (arguments : List (Expr ζ ℓ n)) : Subst ζ ℓ t.params n := fun p => (listed (count := t.params + t.size case) arguments) (p.castAdd _)
def list_held (case : Fin t.cases) (arguments : List (Expr ζ ℓ n)) : Fin (t.size case) → Expr ζ ℓ n := fun place => (listed (count := t.params + t.size case) arguments) (place.natAdd _)
/-- A case given what makes no function of it is given all its parameters and all it holds, and these fit. -/
theorem case_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (never : ∀ domain body, ¬ E[Γ] ⊢ A ≡ .forallE domain body typ) (typed : E[Γ] ⊢ (case_word text η levels case).wkClosed.appList arguments : A) :
    arguments.length = t.params + t.size case ∧ (case_word text η levels case).wkClosed.appList arguments = cased text η levels (list_leads case arguments) case (list_held case arguments) ∧
      E[Γ] ⊢ list_leads case arguments ⊣ text.params{levels} ∧ Fits E Γ text (kind η levels (list_leads case arguments)) levels (list_leads case arguments) case (list_held case arguments) (list_held case arguments) := by
  have function_ := closed_anywhere (Γ := Γ) (case_word_typed (η := η) (levels := levels) at_ sane right case)
  have split : ∀ xs : Subst ζ ℓ (t.params + t.size case) n, xs = Fin.append (fun p => xs (p.castAdd _)) fun place => xs (place.natAdd _) := fun xs => (Fin.append_castAdd_natAdd (f := xs)).symm
  obtain ⟨all, is, fit, _⟩ := closed_given sane good function_ never (fun xs fit => by
    rw [split xs] at fit ⊢
    obtain ⟨params, fits⟩ := whole_fits.mp fit
    rw [called_subst, targets_subst, lead_given]
    exact called_never at_ sane right good (targets_fit right params fun field => by
      rw [show Subst.comp (others fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _)) (Fin.append (fun p => xs (p.castAdd _)) fun place => xs (place.natAdd _)) = others fun place => xs (place.natAdd _) from funext fun f => Fin.append_right _ _ (at_field f)]
      exact fits.others field)) typed
  rw [split (listed arguments)] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  exact ⟨all, is.trans (congrArg _ (split _)), params, fits.kind at_ right params⟩
/-- The recursor given a case computes as its rule does, given the shared and what the case holds. The levels and parameters the case is given are those the recursor is, and the indices those of the case. -/
theorem recursor_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) {others_ : Fin t.levels → Metalean.Level ℓ} {before spots parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = t.params + 1 + t.cases) (indices_ : spots.length = t.indices) (count : fields.length = t.size case)
    (typed : E[Γ] ⊢ (recursor text η levels into).wkClosed.appList (before ++ spots ++ [(case_word text η others_ case).wkClosed.appList (parameters ++ fields)]) : A) :
    E[Γ] ⊢ (recursor text η levels into).wkClosed.appList (before ++ spots ++ [(case_word text η others_ case).wkClosed.appList (parameters ++ fields)]) ≡ (rule text η levels into case).wkClosed.appList (before ++ fields) : A := by
  let all : Shares t ζ ℓ n := listed before
  let is : Subst ζ ℓ t.indices n := listed spots
  have in_row : ∀ of, (recursor text η levels into).wkClosed.appList (before ++ spots ++ [of]) = again text η levels into all is of := fun of => by
    rw [listed_fits (count := t.params + 1 + t.cases + t.indices + 1) (by simp; omega), again]
    refine congrArg _ (funext fun v => ?_)
    induction v using Fin.lastCases with
    | last =>
      refine Eq.trans ?_ row_last.symm
      change (before ++ spots ++ [of])[t.params + 1 + t.cases + t.indices]?.getD .prop = of
      rw [List.getElem?_append_right (by simp; omega), show t.params + 1 + t.cases + t.indices - (before ++ spots).length = 0 by simp; omega]; rfl
    | cast v =>
      refine Eq.trans ?_ (row_early v).symm
      change (before ++ spots ++ [of])[v.val]?.getD .prop = _
      rw [List.getElem?_append_left (by simp; omega)]
      exact congrFun (listed_append (more := t.indices) long) v
  rw [in_row] at typed ⊢
  have function_ := closed_anywhere (Γ := Γ) (recursor_typed (η := η) (levels := levels) at_ sane right allowed)
  obtain ⟨fit, _⟩ := closed_inverted sane good function_ typed
  obtain ⟨shared_, spots_, major⟩ := (taking_fits at_ right).mp fit
  have leads := (shared_fits.mp shared_).1
  obtain ⟨all_long, major_is, params, fits⟩ := case_given (levels := others_) at_ sane right good (fun _ _ => kind_never sane good) major
  have params_long : parameters.length = t.params := by rw [List.length_append] at all_long; omega
  revert major_is params fits
  have held_is : list_held case (parameters ++ fields) = fun place : Fin (t.size case) => (before ++ fields)[t.params + 1 + t.cases + place.val]?.getD .prop := funext fun place => by
    change (parameters ++ fields)[t.params + place.val]?.getD .prop = _
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), long, params_long, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  generalize list_held case (parameters ++ fields) = held at held_is
  generalize list_leads case (parameters ++ fields) = ps
  intro major_is params fits
  rw [major_is] at major typed ⊢
  have cased_ := cased_is at_ sane right params fits
  obtain ⟨levels_, same, _⟩ := (cased_.left.uniqTy sane good major).ind_inj sane good
  have levels_ : others_ = levels := levels_
  subst levels_
  have params_ := (params_are at_).mp same
  have both := made_same at_ sane good params_ fits
  have fits' : Fits E Γ text (kind η others_ all.leads) others_ all.leads case held held := (made_inverted at_ sane good both.right).2
  have moved := (cased_.left.uniqTy sane good major).conv (cased_.trans both)
  -- so its indices are those the recursor is given
  obtain ⟨_, _, _, spots_same⟩ := (moved.right.uniqTy sane good (made_same at_ sane good leads fits')).ind_inj sane good
  have indices_same : E[Γ] ⊢ Fin.append all.leads is ≡ Fin.append all.leads (text.targets others_ all.leads case (Branching.others held)) ⊣ text.all{others_} := all_are.mpr ⟨leads, by
    rw [show (args η others_ all.leads : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at spots_same; exact spots_same⟩
  have ruled : (rule text η others_ into case).wkClosed.appList (before ++ fields) = (rule text η others_ into case).wkClosed.apps (Fin.append all held) := by
    rw [listed_fits (count := t.params + 1 + t.cases + t.size case) (by rw [List.length_append]; omega), listed_append long]
    refine congrArg (fun held => Expr.apps _ (Fin.append all held)) (funext fun place => ?_)
    rw [held_is]; change _ = (before ++ fields)[_]?.getD Expr.prop
    rw [List.getElem?_append_right (by omega), long, Nat.add_sub_cancel_left]; rfl
  obtain ⟨_, computes⟩ := recursor_computes at_ sane right good allowed shared_ fits' indices_same moved
  rw [ruled]
  exact (computes.left.uniqTy sane good typed).conv computes
#print axioms recursor_given

/-! ### A type of one case is no more than its fields -/

theorem projectible (lone : t.lone = true) (case : Fin t.cases) : IsStructure t.sig 0 case where
  ctor_unique := fun d => Fin.ext (by have := (of_decide_eq_true lone).1; have := d.isLt; have := case.isLt; simp only at *; omega)
  no_indices := by change IsEmpty (Fin t.indices); rw [(of_decide_eq_true lone).2.2.2]; exact Fin.isEmpty
  enabled := lone
  no_recursive := fun j => (Text.lone_empty lone case).elim j
  eta := lone
/-- Where a type has no indices, those are what they may. -/
theorem no_spots (lone : t.lone = true) : is = is' := funext fun i => absurd i.isLt (by simp [(of_decide_eq_true lone).2.2.2])
theorem field_congruent (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (lone : t.lone = true) (field : Fin (t.fields case)) {of of' : Expr ζ ℓ n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (same : E[Γ] ⊢ of ≡ of' : kind η levels ps is) :
    E[Γ] ⊢ .proj field of ≡ .proj field of' : text.lies levels ps (fun before : Fin (t.fields case) => .proj before of) field := by
  have := (projectible lone case).projTerm_congr sane field (args_same (η := η) at_ params) (maj₁ := of) (maj₂ := of') (by rw [show (projectible lone case).indices = is from no_spots lone]; exact same)
  rw [Projectible.projType, show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
  exact this
theorem field_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lone : t.lone = true) (field : Fin (t.fields case)) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kind η levels ps) levels ps case held held) :
    ∃ T, E[Γ] ⊢ .proj field (made η levels ps case held) ≡ held (at_field field) : T := by
  have h := (projectible lone case).toProjectible
  have := h.projection_ctor sane (.id good) (.inl field) (a := args η levels ps) (fs := others held) (xs := owns held) (args_same (η := η) at_ params).params (fun i => i.elim0) (fun f => (lies_is (η := η) at_ _ f).symm ▸ fits.others f) fun i => (Text.lone_empty lone case).elim i
  exact ⟨_, this⟩
/-- What a value of a type of one case holds: each of its fields taken of it. -/
def parts (case : Fin t.cases) (of : Expr ζ ℓ n) : Fin (t.size case) → Expr ζ ℓ n := fun place => match t.turn case place with
  | .inl field => .proj field of
  | .inr _ => .prop
theorem parts_field (field : Fin (t.fields case)) : parts case of (at_field field) = .proj field of := by
  unfold parts; rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
/-- A value of a type of one case is the case, given its fields. -/
theorem eta_cased (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (right : text.Right E) (lone : t.lone = true) (case : Fin t.cases) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind η levels ps is) :
    E[Γ] ⊢ of ≡ cased text η levels ps case (parts case of) : kind η levels ps is := by
  have h := projectible lone case
  have others_ : others (parts case of) = fun before : Fin (t.fields case) => .proj before of := funext parts_field
  have fits : Fits E Γ text (kind η levels ps) levels ps case (parts case of) (parts case of) := ⟨fun field => by rw [parts_field, others_]; exact field_congruent at_ sane lone field params of_, fun own => (Text.lone_empty lone case).elim own⟩
  have made_ := made_same at_ sane good params fits
  have rebuilt : h.rebuildTerm (args η levels ps) of = made η levels ps case (parts case of) := by
    rw [made, others_]; exact congrArg (IndArgs.ctor (args η levels ps) 0 case _) (funext fun i => (Text.lone_empty lone case).elim i)
  have spots : h.indices = is := no_spots lone
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels ps) (is := h.indices) h ((args_same (η := η) at_ params).params) (fun i => i.elim0) (by rw [spots]; exact of_) (by rw [rebuilt, spots, show is = text.targets levels ps case (others (parts case of)) from no_spots lone]; exact made_)
  rw [rebuilt, spots] at this
  have cased_ := cased_is at_ sane right params fits
  rw [show text.targets levels ps case (others (parts case of)) = is from no_spots lone] at cased_
  exact this.symm.trans cased_.symm
end Branching
end Language.Kernel
