/- Types of MetaLean with parameters, whose cases hold values of types over these and values of the type itself, as many of each and in whatever order: a tree of branches. MetaLean takes the values of the type itself last, each with what is shown of it beside it; the words here take them where they stand, and what is shown of them after all of them. -/
import applied
import chains
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- Such a type by its counts: its level parameters, parameters and cases; how many values of other types each case holds, how many of the type itself and how many in all, and which of these stands at each place; the level it lies in, and whether it is a proposition that holds what lies above it. -/
structure Branching where
  levels : Nat
  params : Nat
  cases : Nat
  fields : Fin cases → Nat
  holds : Fin cases → Nat
  size : Fin cases → Nat
  turn (case : Fin cases) : Fin (size case) ≃ Fin (fields case) ⊕ Fin (holds case)
  /-- the values of other types stand in their own order -/
  early : ∀ case (one other : Fin (fields case)), one < other → (turn case).symm (.inl one) < (turn case).symm (.inl other)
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
/-- A type of one case that holds no value of the type. -/
def lone : Bool := decide (t.cases = 1 ∧ (∀ case, t.holds case = 0) ∧ t.above = false)
@[reducible] def sig : IndSig where
  nlevels := t.levels
  nparams := t.params
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := 0
  nctors _ := t.cases
  ctors _ case := ⟨t.fields case, t.holds case⟩
  isImpredicative := t.above
  isK := false
  hasProjections := #v[t.lone]
  hasEta := #v[t.lone]
  hasLargeElim := !t.above && (decide (Metalean.Level.one ≤ t.level) || decide (t.cases = 0) || t.lone)
  fields _ _ _ := .leaf 0
/-- What it says: the types of its parameters, each over those before, and those of its fields over the parameters and the fields before, with their levels. -/
structure Text (ζ : Sigs) where
  params : Ctx ζ t.levels 0 t.params
  field (case : Fin t.cases) (place : Fin (t.fields case)) : Expr ζ t.levels (t.params + place)
  rank (case : Fin t.cases) (place : Fin (t.fields case)) : Metalean.Level t.levels
variable {t} {ζ : Sigs}
namespace Text
variable (text : t.Text ζ)
def block : Inductive ζ t.sig where
  params := text.params
  inputs := nofun
  inputLevels := nofun
  indices _ := .nil
  level := t.level
  ctors _ case := { ordinary := fun place => ⟨text.field case place, text.rank case place⟩, positive := fun _ => .leaf nofun, targetIndices := nofun }
/-- The fields of a case that hold no value of the type, over the parameters. -/
def fields (case : Fin t.cases) (count : Nat) (low : count ≤ t.fields case) : Ctx ζ t.levels t.params (t.params + count) := .ofEntries fun place : Fin count => text.field case (place.castLE low)
/-- It is well said: each type has its level, and none lies above the type's own but where that is allowed. -/
structure Right (E : Env ζ) : Prop where
  params : E[text.params] ⊢ ok
  field : ∀ case (place : Fin (t.fields case)), E[text.params ++ text.fields case place (Nat.le_of_lt place.isLt)] ⊢ text.field case place : .sort (text.rank case place)
  below : ∀ case (place : Fin (t.fields case)), text.rank case place ≤ t.level ∨ t.above = true
  above : t.above = true → t.level = .zero
variable {text}
theorem lone_empty (lone : t.lone = true) (case : Fin t.cases) : IsEmpty (Fin (t.holds case)) := by
  rw [(of_decide_eq_true lone).2.1 case]; exact Fin.isEmpty
theorem block_right {E : Env ζ} (right : text.Right E) : InductiveWF E text.block where
  flags := {
    impredicative := right.above
    k := nofun
    projections := fun s is => by
      obtain rfl := Fin.eq_zero s
      have lone := of_decide_eq_true (show t.lone = true from is)
      exact ⟨by simp [lone.2.2], lone.1, rfl⟩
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
  indices _ := .nil
  ctors _ case := {
    ordinary := fun place => ⟨right.field case place, (right.below case place).symm.imp_left fun is => ⟨right.above is, is⟩⟩
    positive := fun _ => .leaf nofun
    levelOK := fun _ => .inr (by simp [block, PosField.level])
    targetIndices := nofun }
/-- It is taken apart into every level where it lies in no Prop, or has no case, or one that holds nothing but proofs. -/
theorem large (E : Env ζ) (apart : t.above = false) (below : ∀ case place, text.rank case place ≤ t.level) (is : Metalean.Level.one ≤ t.level ∨ t.cases = 0 ∨ t.lone = true) : text.block.LargeElim E := by
  refine ⟨by simp only [apart, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; tauto, ?_⟩
  rcases is with is | is | is
  · exact .inr is
  · exact .inl ⟨rfl, fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is])⟩
  · exact .inl ⟨rfl, fun _ a b => Fin.ext (by have := (of_decide_eq_true is).1; have := a.isLt; have := b.isLt; simp only at *; omega), fun _ c j => (lone_empty is c).elim j, fun s c => .inl ⟨by obtain rfl := Fin.eq_zero s; exact is, rfl⟩, fun _ => below, fun _ c j => (lone_empty is c).elim j⟩
/-- A type an environment declares is well said there. -/
theorem stood {E : Env ζ} {η : Head ζ (.inductive t.sig)} (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) : text.Right E := by
  have well : InductiveWF E text.block := at_ ▸ (sane.entryWF η).block
  exact {
    params := well.params.ctxWF
    field := fun case place => ((well.ctors 0 case).ordinary place).typeExact
    below := fun case place => ((well.ctors 0 case).ordinary place).levelOK.symm.imp_right And.right
    above := well.flags.impredicative }
end Text

/-! ### Its words, given their parameters -/

variable {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat}
def args (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : IndArgs ζ ℓ n t.sig := ⟨η, levels, ps, nofun⟩
/-- The type at these parameters. -/
def kind (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Expr ζ ℓ n := (args η levels ps).ind 0 nofun
/-- What a case is given: values of other types, and of the type itself, each from its place. -/
def others {case : Fin t.cases} (held : Fin (t.size case) → Expr ζ ℓ n) : Subst ζ ℓ (t.fields case) n := fun field => held (at_field field)
def owns {case : Fin t.cases} (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own => held (at_own own)
/-- A case, given its parameters and what it holds. -/
def made (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (args η levels ps).ctor 0 case (others held) (owns held)
variable {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : Fin t.cases} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n}
theorem args_subst : (args η levels ps).subst σ = args η levels (ps.comp σ) := by simp only [args, IndArgs.subst]; congr 1; exact none_is
@[simp] theorem kind_subst : (kind η levels ps).subst σ = kind η levels (ps.comp σ) := by rw [kind, IndArgs.ind_subst, args_subst]; exact congrArg _ none_is
@[simp] theorem made_subst : (made η levels ps case held).subst σ = made η levels (ps.comp σ) case fun place => (held place).subst σ := by rw [made, IndArgs.ctor_subst, args_subst]; rfl
@[simp] theorem kind_wk : (kind η levels ps).wk = kind η levels fun p => (ps p).wk := by rw [← Expr.subst_wk, kind_subst, comp_wk]
theorem params_are (at_ : (E.get η).block = text.block) : (∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType levels ps p) ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} := by
  rw [at_]; exact (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm
theorem args_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ (args η levels ps) ≡ (args η levels ps') args := ⟨rfl, rfl, (params_are at_).mpr same, fun i => i.elim0⟩
theorem kind_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ kind η levels ps ≡ kind η levels ps' : .sort t.level{levels} := by
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels ps) (a₂ := args η levels ps') (s := 0) (is₁ := nofun) (is₂ := nofun) rfl rfl ((params_are at_).mpr same) (fun i => i.elim0) (fun i => i.elim0)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
/-- The type a field has, given the parameters and the values of other types before it. -/
def Text.lies (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : Fin t.cases} (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : Expr ζ ℓ n :=
  ((text.field case field){levels}).subst (Fin.append ps fun before : Fin field => xs (before.castLE field.isLt.le))
/-- Two that a case may be given are the same, place by place, those of the type itself at this type. -/
structure Fits (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (type : Expr ζ ℓ n) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (held held' : Fin (t.size case) → Expr ζ ℓ n) : Prop where
  others : ∀ field : Fin (t.fields case), E[Γ] ⊢ held (at_field field) ≡ held' (at_field field) : text.lies levels ps (Branching.others held) field
  owns : ∀ own : Fin (t.holds case), E[Γ] ⊢ held (at_own own) ≡ held' (at_own own) : type
theorem lies_is (at_ : (E.get η).block = text.block) (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : ((E.get η).block.ctors 0 case).ordinaryFieldExpr levels ps xs field = text.lies levels ps xs field := by rw [at_]; rfl
theorem owned_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} {i} : ((E.get η).block.ctors 0 case).positiveFieldExpr (args η levels ps) fds i = kind η levels ps := by
  rw [at_]; exact congrArg _ none_is
theorem made_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (each : Fits E Γ text (kind η levels ps) levels ps case held held') :
    E[Γ] ⊢ made η levels ps case held ≡ made η levels ps' case held' : kind η levels ps := by
  have := Defeq.ctor_congr (s := 0) (c := case) (posFds₁ := owns held) (posFds₂ := owns held') sane (.id good) (args_same (η := η) at_ same) (fds₁ := others held) (fds₂ := others held') (fun f => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl]; exact (lies_is at_ _ f).symm ▸ each.others f) (fun i => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, owned_is at_]; exact each.owns i)
  rwa [show IndArgs.ind _ _ _ = kind η levels ps from congrArg _ none_is] at this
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
theorem Fits.each {type : Expr ζ ℓ n} (fits : Fits E Γ text type levels ps case held held') (place : Fin (t.size case)) : ∃ T, E[Γ] ⊢ held place ≡ held' place : T := places (motive := fun place => ∃ T, E[Γ] ⊢ held place ≡ held' place : T) (fun field => ⟨_, fits.others field⟩) (fun own => ⟨_, fits.owns own⟩) place
theorem Fits.retyped {type type' : Expr ζ ℓ n} (fits : Fits E Γ text type levels ps case held held') (same : E[Γ] ⊢ type ≡ type' typ) : Fits E Γ text type' levels ps case held held' := ⟨fits.others, fun own => same.conv (fits.owns own)⟩
theorem params_right (right : text.Right E) : E[text.params{levels}] ⊢ ok := right.params.instLevel levels
variable (text η levels) in
/-- The type, a function of its parameters. -/
def type_word : Expr ζ ℓ 0 := text.params{levels}.lam (kind η levels .var)
/-- The type given parameters. -/
def called (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Expr ζ ℓ n := (type_word text η levels).wkClosed.apps ps
@[simp] theorem called_subst : (called text η levels ps).subst σ = called text η levels (ps.comp σ) := by rw [called, Expr.subst_apps, Expr.wkClosed_subst]; rfl
theorem type_typed (at_ : (E.get η).block = text.block) (right : text.Right E) : E[.nil] ⊢ type_word text η levels : text.params{levels}.pi (.sort t.level{levels}) :=
  closed_typed (params_right right) (kind_same at_ (var_fits (params_right right)))
theorem called_is (at_ : (E.get η).block = text.block) (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) : E[Γ] ⊢ called text η levels ps ≡ kind η levels ps : .sort t.level{levels} := by
  have := closed_applied (params_right right) (kind_same (η := η) at_ (var_fits (params_right right))) fit
  rwa [kind_subst] at this
/-- The type of what stands at a place, over the parameters and all before it. -/
def Text.entry (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) (place : Fin (t.size case)) : Expr ζ ℓ (t.params + place) :=
  match t.turn case place with
  | .inl field => text.lies levels (fun p => .var (p.castAdd _)) (fun before : Fin (t.fields case) => if low : (at_field before).val < place.val then .var ⟨t.params + (at_field before).val, by omega⟩ else .prop) field
  | .inr _ => called text η levels fun p => .var (p.castAdd _)
theorem lies_subst {xs : Subst ζ ℓ (t.fields case) n} {field : Fin (t.fields case)} : (text.lies levels ps xs field).subst σ = text.lies levels (ps.comp σ) (xs.comp σ) field := by
  rw [Text.lies, Text.lies, Expr.subst_subst]; congr 1
  funext v; induction v using Fin.addCases with
  | left p => simp only [Subst.comp, Fin.append_left]
  | right f => simp only [Subst.comp, Fin.append_right]
/-- A field's type rests on the values before it alone. -/
theorem lies_before {xs ys : Subst ζ ℓ (t.fields case) n} {field : Fin (t.fields case)} (same : ∀ before, before < field → xs before = ys before) : text.lies levels ps xs field = text.lies levels ps ys field := by
  rw [Text.lies, Text.lies]; congr 1; congr 1
  funext f; exact same _ f.isLt
theorem entry_at_field (field : Fin (t.fields case)) : text.entry η levels case (at_field field) = text.lies levels (fun p => .var (p.castAdd _)) (fun before : Fin (t.fields case) => if low : (at_field before).val < (at_field field).val then .var ⟨t.params + (at_field before).val, by omega⟩ else .prop) field := by
  unfold Text.entry
  rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem entry_at_own (own : Fin (t.holds case)) : text.entry η levels case (at_own own) = called text η levels fun p => .var (p.castAdd _) := by
  unfold Text.entry
  rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
theorem entry_field (field : Fin (t.fields case)) : (text.entry η levels case (at_field field)).subst (Fin.append ps fun before => held (before.castLE (at_field field).isLt.le)) = text.lies levels ps (others held) field := by
  rw [entry_at_field, lies_subst]
  rw [show Subst.comp (fun p : Fin t.params => (.var (p.castAdd _) : Expr ζ ℓ (t.params + (at_field field).val))) (Fin.append ps fun before => held (before.castLE (at_field field).isLt.le)) = ps from funext fun p => Fin.append_left _ _ p]
  refine lies_before fun before low => ?_
  have low : (at_field before).val < (at_field field).val := t.early case before field low
  simp only [Subst.comp, low, ↓reduceDIte, Expr.subst]
  exact Fin.append_right ps (fun before : Fin (at_field field).val => held (before.castLE (at_field field).isLt.le)) ⟨(at_field before).val, low⟩
theorem entry_own (own : Fin (t.holds case)) : (text.entry η levels case (at_own own)).subst (Fin.append ps fun before => held (before.castLE (at_own own).isLt.le)) = called text η levels ps := by
  rw [entry_at_own, called_subst]; congr 1; funext p; exact Fin.append_left _ _ p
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
/-- A field's type is a type once the values before it are of theirs. -/
theorem lies_typed (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (field : Fin (t.fields case)) (early : ∀ before, before < field → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ text.lies levels ps xs field : .sort (text.rank case field){levels} := by
  have whole := (right.field case field).instLevel levels
  have := Ctor.forall_ordinarySubst (I := text.block) (ctor := text.block.ctors 0 case) (Nat.le_of_lt field.isLt) (motive := Defeq E Γ) (ps₁ := ps) (ps₂ := ps) (fds₁ := fun f => xs (f.castLE field.isLt.le)) (fds₂ := fun f => xs (f.castLE field.isLt.le)) ((Inductive.forall_paramSubst text.block levels (Defeq E Γ)).mp fit) fun f => early (f.castLE field.isLt.le) f.isLt
  exact whole.substitution this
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
      · rw [entry_own]; exact ⟨_, (called_is at_ right fit_).left⟩
    obtain ⟨u, last⟩ := last ⟨count, low⟩ rfl
    rw [← entry_is] at last
    refine ⟨u, ?_⟩
    have still : Fin.append (fun v : Fin k => (.var (v.castAdd count) : Expr ζ ℓ (k + count))) (fun earlier : Fin count => vars (earlier.castLE (Nat.le_of_succ_le low))) = Expr.var := by
      refine Eq.trans (congrArg _ (funext fun j => dite_eq_left j.isLt)) (Fin.append_castAdd_natAdd (f := Expr.var))
    rw [show (fun earlier : Fin (⟨count, low⟩ : Fin (t.size case)) => vars (earlier.castLE (Fin.isLt ⟨count, low⟩).le)) = fun earlier : Fin count => vars (earlier.castLE (Nat.le_of_succ_le low)) from rfl, still] at last
    exact (congrArg (fun e => Defeq E _ e e _) (Expr.subst_id _)).mp last
theorem fits_places {type : Expr ζ ℓ n} (same : called text η levels ps = type) (fits : Fits E Γ text type levels ps case held held') (place : Fin (t.size case)) :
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
def case_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 := (text.whole η levels case).pi (called text η levels fun p => .var (p.castAdd _))
/-- A case given these. -/
def cased (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n := (case_word text η levels case).wkClosed.apps (Fin.append ps held)
@[simp] theorem cased_subst : (cased text η levels ps case held).subst σ = cased text η levels (ps.comp σ) case fun place => (held place).subst σ := by
  rw [cased, Expr.subst_apps, Expr.wkClosed_subst, cased]; congr 1; exact Subst.append_comp ..
theorem cased_wkN {k : Nat} : (cased text η levels ps case held).wkN k = cased text η levels (fun p => (ps p).wkN k) case fun place => (held place).wkN k := by
  rw [Expr.wkN_eq_subst, cased_subst]; exact congrArg₂ (fun ps held => cased text η levels ps case held) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
theorem whole_right (at_ : (E.get η).block = text.block) (right : text.Right E) (case : Fin t.cases) : E[text.whole η levels case] ⊢ ok := held_at_right at_ right (params_right right) (var_fits (params_right right))
theorem whole_fits : E[Γ] ⊢ Fin.append ps held ≡ Fin.append ps' held' ⊣ text.whole η levels case ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ Fits E Γ text (called text η levels ps) levels ps case held held' := entries_fit (lead := .var)
theorem case_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : Fin t.cases) : E[text.whole η levels case] ⊢ made η levels (fun p => .var (p.castAdd _)) case (fun place => .var (place.natAdd _)) : called text η levels fun p => .var (p.castAdd _) := by
  have good := whole_right (levels := levels) at_ right case
  have fit := var_fits good
  rw [show (Expr.var : Subst ζ ℓ (t.params + t.size case) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  have is := called_is at_ right params
  exact .defeqDF is.symm (made_same at_ sane good params (fits.retyped (.ofDefEq is)))
theorem case_word_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : Fin t.cases) : E[.nil] ⊢ case_word text η levels case : case_type text η levels case := closed_typed (whole_right at_ right case) (case_typed at_ sane right case)
theorem cased_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kind η levels ps) levels ps case held held) : E[Γ] ⊢ cased text η levels ps case held ≡ made η levels ps case held : kind η levels ps := by
  have is := called_is at_ right params
  have := closed_applied (whole_right at_ right case) (case_typed (η := η) at_ sane right case) (whole_fits.mpr ⟨params, fits.retyped (.ofDefEq is.symm)⟩)
  rw [made_subst, called_subst] at this
  have lead : Subst.comp (fun p : Fin t.params => (.var (p.castAdd (t.size case)) : Expr ζ ℓ _)) (Fin.append ps held) = ps := funext fun p => Fin.append_left _ _ p
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _).subst (Fin.append ps held)) = held := funext fun p => Fin.append_right _ _ p
  rw [lead, rest] at this
  exact .defeqDF is this

/-! ### A value taken apart -/

/-- What is to be shown of each value of the type itself that a case holds. -/
def hoped (motive : Expr ζ ℓ n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own => .app motive (held (at_own own))
/-- What shows it at a case: for all the case holds and what is shown of each value of the type itself, what is to be shown of the case. -/
def asked (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) : Expr ζ ℓ n :=
  (text.held_at η levels case ps).pi ((Ctx.ofTypes (hoped (motive.wkN _) case fun place => .var (place.natAdd n))).pi ((Expr.app (motive.wkN _) (cased text η levels (fun p => (ps p).wkN _) case fun place => .var (place.natAdd n))).wkN _))
theorem wkN_append {k m : Nat} {e : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {xs : Subst ζ ℓ k m} : (e.wkN k).subst (Fin.append σ xs) = e.subst σ := by rw [Expr.wkN_eq_subst, Expr.subst_subst]; congr 1; funext v; exact Fin.append_left _ _ v
/-- What is shown at a case given all it asks for. -/
theorem asked_given {one other : Expr ζ ℓ n} {hopes hopes' : Fin (t.holds case) → Expr ζ ℓ n} (shows : E[Γ] ⊢ one ≡ other : asked text η levels ps motive case) (fits : Fits E Γ text (called text η levels ps) levels ps case held held') (each : ∀ own, E[Γ] ⊢ hopes own ≡ hopes' own : hoped motive case held own) :
    E[Γ] ⊢ (one.apps held).apps hopes ≡ (other.apps held').apps hopes' : .app motive (cased text η levels ps case held) := by
  have first := Ctx.pi_applyFamily (Δ := text.held_at η levels case ps) (σ := Subst.id) (by rw [Expr.subst_id]; exact shows) (fits_places rfl fits)
  rw [Ctx.pi_subst] at first
  have next := Ctx.pi_applyFamily (σ := Subst.id) (xs₁ := hopes) (xs₂ := hopes') (by rw [Expr.subst_id]; exact first) fun own => by
    rw [Ctx.proj_substN, Expr.subst_subst, Ctx.proj_ofEntries, Subst.liftN_comp_append, wkN_append]
    refine (congrArg (Defeq E Γ _ _) ?_).mpr (each own)
    simp only [hoped, Expr.subst, Subst.comp_id, wkN_append, Expr.subst_id, Fin.append_right]
  rw [Expr.subst_subst, Subst.liftN_comp_append, wkN_append] at next
  simp only [Subst.comp_id, Expr.subst, wkN_append, Expr.subst_id, cased_subst, Fin.append_right] at next
  exact (congrArg (fun ps => Defeq E Γ _ _ (.app motive (cased text η levels ps case held))) (funext fun p => (wkN_append (e := ps p)).trans (Expr.subst_id _))).mp next
def elimination (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin t.cases → Expr ζ ℓ n) : Eliminator ζ ℓ n t.sig :=
  ⟨args η levels ps, nofun, nofun, nofun, into, fun _ => motive, fun _ => minors, fun _ _ _ => .leaf⟩
/-- What MetaLean gives a premise: the values of other types, and then each of the type itself with what is shown of it. -/
def Text.gives (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) : Ctx ζ ℓ n (n + t.fields case + 2 * t.holds case) :=
  (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)) ++ Lifting.tele fun _ : Fin (t.holds case) => (⟨kind η levels fun p => (ps p).wkN (t.fields case), .zero, .app (motive.wkN (t.fields case)).wk (.var (Fin.last _)), .prop⟩ : Lifting ζ ℓ (n + t.fields case))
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
theorem field_is (at_ : (E.get η).block = text.block) : Eliminator.field E (elimination η levels ps into motive minors) 0 case = fun _ => .ofEliminator ((elimination η levels ps into motive minors).subst (Subst.wkN _)) 0 nofun := by
  funext i
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  exact congrArg _ none_is
theorem gives_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseTele E 0 case = text.gives η levels ps motive case := by
  rw [Eliminator.caseTele, field_is at_, Text.gives]
  refine congrArg₂ (fun Δ Ξ => Tele.append Δ Ξ) ?_ (tele_alike fun _ => ⟨?_, ?_⟩)
  · rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_]; rfl
  · change ((args η levels ps).subst (Subst.wkN _)).ind 0 _ = _
    rw [args_subst, kind]; congr 2; funext p; exact (Expr.wkN_eq_subst _ _).symm
  · simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult]; rw [Expr.wkN_eq_subst]; rfl
/-- What is to be shown of the case, there. -/
theorem goal_is : (elimination η levels ps into motive minors).caseType E 0 case = .app ((motive.wkN _).wkN _) (made η levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case)) := by
  simp only [Eliminator.caseType, Eliminator.iotaType, Inductive.motiveResult, elimination, Eliminator.subst]
  rw [args_subst]
  refine congrArg₂ Expr.app wkN_twice ?_
  rw [made]
  refine congr (congrArg₂ (fun ps fds => IndArgs.ctor (args η levels ps) 0 case fds) (funext fun p => wkN_twice) (funext fun field => ?_)) (funext fun own => ?_)
  · rw [others, given_field]; rfl
  · rw [owns, given_own]; rfl
theorem asked_subst : (asked text η levels ps motive case).subst σ = asked text η levels (ps.comp σ) (motive.subst σ) case := by
  have away : ∀ {k : Nat} {e : Expr ζ ℓ n}, (e.wkN k).subst (σ.liftN k) = (e.subst σ).wkN k := fun {_ _} => (Expr.wkN_subst ..)
  have vars : ∀ place : Fin (t.size case), (Expr.var (place.natAdd n) : Expr ζ ℓ (n + t.size case)).subst (σ.liftN _) = .var (place.natAdd m) := fun place => Subst.liftN_var σ place
  rw [asked, Ctx.pi_subst, Ctx.pi_subst, Ctx.ofTypes_substN, asked]
  refine congrArg₂ Ctx.pi (congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofTypes (funext fun own => ?_))) (Ctx.substN_substN ..)
  · rw [Expr.wkN_subst, Expr.subst, away, cased_subst]
    refine congrArg (Expr.wkN · _) (congrArg₂ (fun ps held => Expr.app _ (cased text η levels ps case held)) (funext fun p => away) (funext vars))
  · simp only [hoped, Expr.subst, away]; exact congrArg _ (Subst.liftN_var σ (at_own own))
theorem motive_is (at_ : (E.get η).block = text.block) {s} : (elimination η levels ps into motive minors).motiveType s E = .forallE (kind η levels ps) (.sort into) := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change Expr.forallE (((args η levels ps).subst (Subst.wkN 0)).ind 0 _) _ = _
  rw [args_subst, kind]
  refine congrArg₂ (fun ps is => Expr.forallE (IndArgs.ind (args η levels ps) _ is) _) (funext fun p => ?_) none_is
  exact Chain.subst_still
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
  what : E[Γ] ⊢ motive : .forallE (kind η levels ps) (.sort into)
  shows : ∀ case, E[Γ] ⊢ shown case : asked text η levels ps motive case
theorem gives_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : .forallE (kind η levels ps) (.sort into)) (case : Fin t.cases) : E[Γ] ⊢ (text.gives η levels ps motive case) ctx := by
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
theorem gives_fit (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : .forallE (kind η levels ps) (.sort into)) (case : Fin t.cases) :
    E[Γ ++ text.gives η levels ps motive case] ⊢ ok ∧ E[Γ ++ text.gives η levels ps motive case] ⊢ (fun p => ((ps p).wkN _).wkN _) ⊣ text.params{levels} ∧
      Fits E (Γ ++ text.gives η levels ps motive case) text (kind η levels fun p => ((ps p).wkN _).wkN _) levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case) (given_held n case) ∧
      ∀ own, E[Γ ++ text.gives η levels ps motive case] ⊢ given_hopes n case own : hoped ((motive.wkN _).wkN _) case (given_held n case) own := by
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
  refine ⟨good_, ?_, ⟨fun field => ?_, fun own => ?_⟩, fun own => ?_⟩
  · rw [Text.gives, ← Tele.append_assoc]; exact fits_wkN (fits_wkN params)
  · have := fields field
    rw [lies_is at_] at this
    rw [given_field, show others (given_held n case) = CtorSig.caseOrdinary (n := n) ⟨t.fields case, t.holds case⟩ from funext given_field]
    exact this
  · have := owned own
    rw [owned_is at_] at this
    rw [given_own]; exact this
  · have there := good_.var (Fin.natAdd (n + t.fields case) (⟨2 * own.val + 1, by omega⟩ : Fin (2 * t.holds case)))
    rw [Text.gives, ← Tele.append_assoc] at there ⊢
    have type := Ctx.get_subst_append_right (Γ ++ (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case))) (Lifting.tele fun _ : Fin (t.holds case) => (⟨kind η levels fun p => (ps p).wkN (t.fields case), .zero, .app (motive.wkN (t.fields case)).wk (.var (Fin.last _)), .prop⟩ : Lifting ζ ℓ (n + t.fields case))) (fun v => .var (v.castAdd _)) (fun f => .var (f.natAdd _)) ⟨2 * own.val + 1, by omega⟩
    rw [show Fin.append (fun v : Fin (n + t.fields case) => (.var (v.castAdd (2 * t.holds case)) : Expr ζ ℓ _)) (fun f => .var (f.natAdd _)) = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var), (Lifting.tele_proj _ own).2] at type
    refine (congrArg (Defeq E _ _ _) ?_).mp there
    refine (Expr.subst_id _).symm.trans (type.trans ?_)
    rw [hoped, given_own]
    simp only [Lifting.subst, Expr.subst, Subst.lift_last, Expr.wk_subst_lift]
    refine congrArg₂ Expr.app ?_ (Fin.append_right _ _ (Fin.last (2 * own.val)))
    rw [← Expr.subst_wk, Expr.subst_subst, Expr.subst_subst, Expr.wkN_eq_subst _ (2 * t.holds case)]
    congr 1; funext v
    change Fin.append (fun v => (Expr.var (v.castAdd (2 * t.holds case)) : Expr ζ ℓ _)) (fun j : Fin (2 * own.val + 1) => Expr.var (Fin.natAdd (n + t.fields case) (j.castLE (by omega)))) (v.castAdd (2 * own.val + 1)) = _
    exact Fin.append_left _ _ v
theorem asked_wkN {k : Nat} : (asked text η levels ps motive case).wkN k = asked text η levels (fun p => (ps p).wkN k) (motive.wkN k) case := by
  rw [Expr.wkN_eq_subst, asked_subst, ← Expr.wkN_eq_subst]; congr 1; funext p; exact (Expr.wkN_eq_subst _ _).symm
theorem goal_wkN {k : Nat} : (Expr.forallE (kind η levels ps) (.sort into)).wkN k = .forallE (kind η levels fun p => (ps p).wkN k) (.sort into) := by
  rw [Expr.wkN_eq_subst, Expr.subst, kind_subst]; refine congrArg (Expr.forallE · _) (congrArg _ (funext fun p => (Expr.wkN_eq_subst _ _).symm))
variable {shown : Fin t.cases → Expr ζ ℓ n}
/-- So turned a premise is what MetaLean asks for. -/
theorem turned_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (case : Fin t.cases) :
    E[Γ] ⊢ turned text η levels ps motive case (shown case) : (elimination η levels ps into motive minors).caseFnType E 0 case ∧
      E[Γ ++ text.gives η levels ps motive case] ⊢ ((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case) : (elimination η levels ps into motive minors).caseType E 0 case := by
  obtain ⟨good_, params_, fits, hopes⟩ := gives_fit (η := η) at_ sane good takes.params takes.what case
  have shows := ((takes.shows case).wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele fun _ : Fin (t.holds case) => (⟨kind η levels fun p => (ps p).wkN (t.fields case), .zero, .app (motive.wkN (t.fields case)).wk (.var (Fin.last _)), .prop⟩ : Lifting ζ ℓ (n + t.fields case)))
  have what := (takes.what.wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele fun _ : Fin (t.holds case) => (⟨kind η levels fun p => (ps p).wkN (t.fields case), .zero, .app (motive.wkN (t.fields case)).wk (.var (Fin.last _)), .prop⟩ : Lifting ζ ℓ (n + t.fields case)))
  rw [Tele.append_assoc, asked_wkN, asked_wkN] at shows
  rw [Tele.append_assoc, goal_wkN, goal_wkN] at what
  have is := called_is (η := η) at_ right params_
  have given_ := asked_given shows (fits.retyped (.ofDefEq is.symm)) hopes
  have body := Defeq.defeqDF (what.app (cased_is at_ sane right params_ fits)) given_
  rw [Eliminator.caseFnType, gives_is at_, goal_is]
  exact ⟨Ctx.lam_congr (gives_right at_ sane good takes.params takes.what case) body, body⟩
/-- A value taken apart, with premises that take what a case holds in its order. -/
def taken (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (shown : Fin t.cases → Expr ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).apply 0 nofun of
theorem taken_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) {of' : Expr ζ ℓ n} (of_ : E[Γ] ⊢ of ≡ of' : kind η levels ps) : E[Γ] ⊢ taken text η levels ps into motive shown of ≡ taken text η levels ps into motive shown of' : .app motive of := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  have same := fun of => show taken text η levels ps into motive shown of = F.apply 0 (fun i => i.elim0) of from congrArg (fun is => Eliminator.apply _ _ is _) none_is
  rw [same, same]
  exact Defeq.recr (F₁ := F) (F₂ := F) (s := 0) (is₁ := fun i => i.elim0) (is₂ := fun i => i.elim0) (args_same at_ takes.params) rfl (fun i => i.elim0) (fun i => i.elim0) rfl (by rw [show F.args.head = η from rfl, at_]; exact takes.allowed)
    (fun _ => by rw [motive_is at_]; exact takes.what) (fun s c => by obtain rfl := Fin.eq_zero s; exact (turned_typed at_ sane right good takes c).1) (choices_same at_) (fun i => i.elim0) (by convert of_ using 1; exact congrArg _ none_is)
/-- It computes at each case to what shows it there, given all the case holds and each of its own values taken apart. -/
theorem taken_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (fits : Fits E Γ text (kind η levels ps) levels ps case held held) :
    E[Γ] ⊢ taken text η levels ps into motive shown (made η levels ps case held) ≡ ((shown case).apps held).apps (fun own => taken text η levels ps into motive shown (held (at_own own))) : .app motive (made η levels ps case held) := by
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
  have type_is : F.iotaType E 0 case (others held) (owns held) = .app motive (made η levels ps case held) := rfl
  have left_is : F.iotaLhs E 0 case (others held) (owns held) = taken text η levels ps into motive shown (made η levels ps case held) := congrArg (fun is => Eliminator.apply _ _ is _) none_is
  have hopes_ : F.iotaIH E 0 case (others held) (owns held) = fun own => taken text η levels ps into motive shown (held (at_own own)) := by
    funext own
    rw [Eliminator.iotaIH, field_is at_]
    change ((Lifting.ofEliminator _ _ _).subst _).value.inst (held (at_own own)) = _
    rw [Lifting.ofEliminator_subst, Eliminator.subst_subst, Subst.wkN_comp_append, Eliminator.subst_id]
    simp only [Lifting.ofEliminator, Expr.inst]
    rw [Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_extend, Eliminator.subst_id]
    exact congrArg₂ (fun is x => Eliminator.apply F 0 is x) none_is (Subst.extend_last _ _)
  have opened := Eliminator.iotaRhs_lam_of_fields (F := F) (s := 0) (c := case) (fs := others held) (xs := owns held) sane (.id good) (by
      have := (turned_typed (minors := fun case => turned text η levels ps motive case (shown case)) at_ sane right good takes case).2
      rwa [← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_] at this) (by
      change turned text η levels ps motive case (shown case) = _
      rw [turned, ← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_]) params
    (fun j => (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good 0 case j rfl rfl params (fun i => i.elim0) rfl a (choices_same at_ 0 case j)).2 (fun i => i.elim0) allowed b (choices_same at_)) fields c
  have opened_is : (((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case)).subst (CtorSig.caseSubst ⟨t.fields case, t.holds case⟩ (others held) (owns held) (F.iotaIH E 0 case (others held) (owns held))) = ((shown case).apps held).apps (fun own => taken text η levels ps into motive shown (held (at_own own))) := by
    rw [Expr.subst_apps, Expr.subst_apps, CtorSig.caseSubst, wkN_append, wkN_append, Expr.subst_id, hopes_]
    refine congrArg₂ (fun held hopes => ((shown case).apps held).apps hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field]; exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
    · rw [given_own]; exact (Fin.append_right _ _ _).trans (Fin.interleave_left _ _ own)
    · exact (Fin.append_right _ _ _).trans (Fin.interleave_right _ _ own)
  rw [opened_is] at opened
  rw [type_is] at left right_ opened
  rw [left_is] at left
  rcases takes.allowed with large | rfl
  · have := Defeq.iota (F := F) (s := 0) (c := case) (by rw [head, at_]; exact large) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) a b (choices_same at_) fields c (by rw [type_is]; exact takes.what.app (made_same at_ sane good takes.params fits)) (by rw [type_is, left_is]; exact left) (by rw [type_is]; exact right_)
    rw [type_is, left_is] at this
    exact this.trans opened
  · exact .proofIrrel (takes.what.app (made_same at_ sane good takes.params fits)) left opened.right

/-! ### Its recursor, a function of its parameters, of what is to be shown, of what shows it at each case, and of a value -/

theorem hoped_types {k : Nat} {Δ : Ctx ζ ℓ 0 k} {one : Expr ζ ℓ k} {held : Fin (t.size case) → Expr ζ ℓ k} {ks : Subst ζ ℓ t.params k} (what : E[Δ] ⊢ one : .forallE (kind η levels ks) (.sort into)) (owns : ∀ own : Fin (t.holds case), E[Δ] ⊢ held (at_own own) : kind η levels ks) (own : Fin (t.holds case)) : E[Δ] ⊢ hoped one case held own : .sort into := what.app (owns own)
/-- What shows it at a case is a proposition or a type. -/
theorem asked_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : .forallE (kind η levels ps) (.sort into)) (case : Fin t.cases) : ∃ u, E[Γ] ⊢ asked text η levels ps motive case : .sort u := by
  have good_ := held_at_right (levels := levels) (case := case) at_ right good params
  have fit := var_fits good_
  rw [show (Expr.var : Subst ζ ℓ (n + t.size case) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit
  obtain ⟨_, fits⟩ := entries_fit.mp fit
  have lead : ps.comp (fun p => (.var (p.castAdd (t.size case)) : Expr ζ ℓ (n + t.size case))) = fun p => (ps p).wkN _ := funext fun p => (Expr.wkN_eq_subst _ _).symm
  rw [lead] at fits
  have params_ := fits_wkN (Ξ := text.held_at η levels case ps) params
  have is := called_is (η := η) at_ right params_
  have fits_ := fits.retyped (.ofDefEq is)
  have what_ := what.wkN (Δ := text.held_at η levels case ps)
  rw [goal_wkN] at what_
  have hopes := hoped_types (case := case) (held := fun place => .var (place.natAdd n)) what_ fits_.owns
  have good__ := TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun own => ⟨_, trivial, hopes own⟩) good_
  have body := (what_.app (cased_is at_ sane right params_ fits_)).left.wkN (Δ := Ctx.ofTypes (hoped (motive.wkN _) case fun place => .var (place.natAdd n)))
  rw [show (Expr.sort into).inst (cased text η levels (fun p => (ps p).wkN (t.size case)) case fun place => .var (place.natAdd n)) = .sort into from rfl, Expr.wkN_sort] at body
  obtain ⟨_, inner⟩ := Ctx.pi_isType good__ body
  exact Ctx.pi_isType good_ inner
/-- What a type's recursor and its rules share, as one: the parameters, what is to be shown, and what shows it at each case. -/
abbrev Shares (t : Branching) (ζ : Sigs) (ℓ n : Nat) := Subst ζ ℓ (t.params + 1 + t.cases) n
namespace Shares
def leads (xs : Shares t ζ ℓ n) : Subst ζ ℓ t.params n := fun p => xs (p.castSucc.castAdd t.cases)
def goal (xs : Shares t ζ ℓ n) : Expr ζ ℓ n := xs ((Fin.last t.params).castAdd t.cases)
def shows (xs : Shares t ζ ℓ n) : Fin t.cases → Expr ζ ℓ n := fun case => xs (case.natAdd (t.params + 1))
/-- The same, seen from under one more binder. -/
def wk (all : Shares t ζ ℓ n) : Shares t ζ ℓ (n + 1) := fun p => (all p).wk
end Shares
/-- What they are, as binders. -/
def shared (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + 1 + t.cases) :=
  (text.params{levels}.snoc (.forallE (called text η levels .var) (.sort into))) ++ Ctx.ofTypes fun case => asked text η levels (fun p : Fin t.params => .var p.castSucc) (.var (Fin.last t.params)) case
variable {all : Shares t ζ ℓ n}
theorem shared_fits : E[Γ] ⊢ all ⊣ shared text η levels into ↔ E[Γ] ⊢ all.leads ⊣ text.params{levels} ∧ E[Γ] ⊢ all.goal : .forallE (called text η levels all.leads) (.sort into) ∧ ∀ case, E[Γ] ⊢ all.shows case : asked text η levels all.leads all.goal case := by
  have early : ∀ {e : Expr ζ ℓ (t.params + 1)}, (e.wkN t.cases).subst all = e.subst fun p => all (p.castAdd t.cases) := fun {e} => by rw [Expr.wkN_eq_subst, Expr.subst_subst]; rfl
  have asks_ : ∀ case, (asked text η levels (fun p : Fin t.params => (.var p.castSucc : Expr ζ ℓ (t.params + 1))) (.var (Fin.last t.params)) case).subst (fun p => all (p.castAdd t.cases)) = asked text η levels all.leads all.goal case := fun case => by rw [asked_subst]; rfl
  have what_ : (Expr.forallE (called text η levels .var) (.sort into)).subst (Fin.init fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) = .forallE (called text η levels all.leads) (.sort into) := by rw [Expr.subst, called_subst]; rfl
  constructor
  · intro fit
    have first : E[Γ] ⊢ (fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) ⊣ (text.params{levels}.snoc (.forallE (called text η levels .var) (.sort into))) := fun p => by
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
      have first := (fits_more (xs := fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) (t := .forallE (called text η levels .var) (.sort into))).mpr ⟨params, by rw [what_]; exact what⟩ p
      rw [shared, Ctx.get_append, early]; exact first
    | right case => rw [shared, Ctx.get_append_ofTypes, early, asks_]; exact minors case
theorem shared_takes (at_ : (E.get η).block = text.block) (right : text.Right E) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : Takes E Γ text η levels all.leads into all.goal all.shows := by
  obtain ⟨params, what, minors⟩ := shared_fits.mp fit
  exact ⟨allowed, params, .defeqDF (.forallEDF (called_is (η := η) at_ right params) .sortDF .sortDF) what, minors⟩
theorem shared_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[shared text η levels into] ⊢ ok := by
  have params := params_right (levels := levels) right
  have k_ := called_is (η := η) at_ right (var_fits params)
  have good := params.snoc ⟨_, .forallEDF k_.left (.sortDF (l := into)) .sortDF⟩
  have both := fits_more.mp (var_fits good)
  refine TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun case => ?_) good
  have first := both.1
  have what := both.2
  rw [Expr.subst, called_subst] at what
  obtain ⟨u, lies⟩ := asked_right (motive := .var (Fin.last t.params)) at_ sane right good first (into := into) (.defeqDF (.forallEDF (called_is (η := η) at_ right first) .sortDF .sortDF) what) case
  exact ⟨u, trivial, lies⟩
theorem shared_wk {type : Expr ζ ℓ n} (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : E[Γ.snoc type] ⊢ all.wk ⊣ shared text η levels into := fun v => by
  have := (fit v).wk type
  rwa [← Expr.subst_wk ((Ctx.get _ _).subst _), Expr.subst_subst, comp_wk] at this
theorem turned_subst {one : Expr ζ ℓ n} : (turned text η levels ps motive case one).subst σ = turned text η levels (ps.comp σ) (motive.subst σ) case (one.subst σ) := by
  have split : ∀ {n : Nat} {ps : Subst ζ ℓ t.params n} {motive : Expr ζ ℓ n} {body : Expr ζ ℓ (n + t.fields case + 2 * t.holds case)}, (text.gives η levels ps motive case).lam body = (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)).lam ((Lifting.tele fun _ : Fin (t.holds case) => (⟨kind η levels fun p => (ps p).wkN (t.fields case), .zero, .app (motive.wkN (t.fields case)).wk (.var (Fin.last _)), .prop⟩ : Lifting ζ ℓ (n + t.fields case))).lam body) := by
    intros; rw [Text.gives, Ctx.lam, Tele.foldr_append]
  have away : ∀ {n m k : Nat} {σ : Subst ζ ℓ n m} {e : Expr ζ ℓ n}, (e.wkN k).subst (σ.liftN k) = (e.subst σ).wkN k := fun {_ _ _ _ _} => (Expr.wkN_subst ..)
  rw [turned, turned, split, split, Ctx.lam_subst, Ctx.lam_subst, Lifting.tele_subst, Ctx.substN_substN]
  refine congrArg (fun body => Ctx.lam body _) (congrArg₂ Ctx.lam ?_ (congrArg Lifting.tele (funext fun _ => ?_)))
  · rw [Expr.subst_apps, Expr.subst_apps, away, away]
    refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field, given_field]
      exact (Subst.liftN_castAdd _ _ _).trans ((congrArg (Expr.wkN · _) (Subst.liftN_var σ field)).trans (Expr.var_wkN _ _))
    · rw [given_own, given_own]; exact Subst.liftN_var _ _
    · exact Subst.liftN_var _ _
  · simp only [Lifting.subst, kind_subst, Expr.subst, Expr.wk_subst_lift, Subst.lift_last, away]
    refine congrArg (fun ps => (⟨kind η levels ps, .zero, _, _⟩ : Lifting ζ ℓ _)) (funext fun p => away)
@[simp] theorem taken_subst : (taken text η levels ps into motive shown of).subst σ = taken text η levels (ps.comp σ) into (motive.subst σ) (fun case => (shown case).subst σ) (of.subst σ) := by
  rw [taken, Eliminator.apply_subst, taken]
  refine congrArg₂ (fun F is => Eliminator.apply F 0 is _) ?_ none_is
  simp only [elimination, Eliminator.subst, args_subst, turned_subst]; congr 1 <;> exact none_is
/-- The recursor: a value taken apart. -/
def recursor (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Expr.var
  (shared text η levels into).lam (.lam (called text η levels all.leads) (taken text η levels all.wk.leads into all.wk.goal all.wk.shows (.var (Fin.last _))))
def recursor_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Expr.var
  (shared text η levels into).pi (.forallE (called text η levels all.leads) (.app all.wk.goal (.var (Fin.last _))))
theorem recursor_body (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) :
    E[shared text η levels into] ⊢ .lam (called text η levels (Shares.leads (t := t) .var)) (taken text η levels (Shares.wk (t := t) .var).leads into (Shares.wk (t := t) .var).goal (Shares.wk (t := t) .var).shows (.var (Fin.last _))) :
      .forallE (called text η levels (Shares.leads (t := t) .var)) (.app (Shares.wk (t := t) .var).goal (.var (Fin.last _))) := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  have fit := var_fits good
  have k_ := called_is (η := η) at_ right (shared_fits.mp fit).1
  have good_ := good.snoc ⟨_, k_.left⟩
  have last := Defeq.defeqDF (k_.wk _) k_.left.varLast
  rw [kind_wk] at last
  have inner := taken_same at_ sane right good_ (shared_takes at_ right allowed (shared_wk fit)) last
  obtain ⟨_, t_⟩ := inner.regular
  exact .lamDF k_.left t_ t_ inner inner
theorem recursor_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) : E[.nil] ⊢ recursor text η levels into : recursor_type text η levels into :=
  closed_typed (shared_right at_ sane right) (recursor_body at_ sane right allowed)
/-- Whatever of such a type is given to the recursor is taken apart. -/
theorem recursor_applied (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (of_ : E[Γ] ⊢ of : kind η levels all.leads) :
    E[Γ] ⊢ ((recursor text η levels into).wkClosed.apps all).app of ≡ taken text η levels all.leads into all.goal all.shows of : .app all.goal of := by
  have first := closed_applied (shared_right at_ sane right) (recursor_body (levels := levels) at_ sane right allowed) fit
  have k_ := called_is (η := η) at_ right (shared_fits.mp fit).1
  simp only [Expr.subst] at first
  rw [called_subst] at first
  have whole := first.app (.defeqDF k_.symm of_)
  have last := whole.trans (Chain.lambda_applied sane good whole.right)
  simp only [Expr.inst, taken_subst, Expr.subst, Subst.lift_last, Subst.extend_last] at last
  have still : ∀ p, (((Expr.var p : Expr ζ ℓ (t.params + 1 + t.cases)).wk).subst (Subst.lift all)).subst (Subst.id.extend of) = all p := fun p => by rw [Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.subst_id]; rfl
  rw [show ((Shares.wk (t := t) (.var : Shares t ζ ℓ _)).leads.comp (Subst.lift all)).comp (Subst.id.extend of) = all.leads from funext fun p => still _] at last
  simp only [Shares.goal, Shares.shows, Shares.wk, still] at last ⊢
  exact last

/-! ### What the recursor computes to, as a function of the same and of what the case holds -/

/-- The recursor given the shared and a value. -/
def again (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := ((recursor text η levels into).wkClosed.apps all).app of
theorem again_subst : (again text η levels into all of).subst σ = again text η levels into (all.comp σ) (of.subst σ) := by rw [again, Expr.subst, Expr.subst_apps, Expr.wkClosed_subst]; rfl
/-- What shows it at the case, given all the case holds and the recursor at each of its own values. -/
def fed (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (case : Fin t.cases) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  ((all.shows case).apps held).apps fun own => again text η levels into all (held (at_own own))
theorem fed_subst : (fed text η levels into all case held).subst σ = fed text η levels into (all.comp σ) case fun place => (held place).subst σ := by
  rw [fed, Expr.subst_apps, Expr.subst_apps, fed]; congr 1; funext own; exact again_subst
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
    E[Γ] ⊢ taken text η levels all.leads into all.goal all.shows (made η levels all.leads case held) ≡ fed text η levels into all case held : .app all.goal (made η levels all.leads case held) := by
  have takes := shared_takes at_ right allowed fit
  have first := taken_computes at_ sane right good takes fits
  have next := asked_given (takes.shows case) (fits.retyped (.ofDefEq (called_is at_ right takes.params).symm)) fun own => (recursor_applied at_ sane right good allowed fit (fits.owns own)).symm
  exact first.trans ((next.left.uniqTy sane good first.right).conv next)
/-- A rule given these is that. -/
theorem rule_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kind η levels all.leads) levels all.leads case held held) :
    ∃ A, E[Γ] ⊢ (rule text η levels into case).wkClosed.apps (Fin.append all held) ≡ fed text η levels into all case held : A := by
  have good_ := beside_right (levels := levels) (into := into) (case := case) at_ sane right
  have fit_ := var_fits good_
  rw [show (Expr.var : Subst ζ ℓ (t.params + 1 + t.cases + t.size case) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit_
  obtain ⟨early, late⟩ := beside_fits.mp fit_
  have inner := (fed_again at_ sane right good_ allowed early (late.retyped (.ofDefEq (called_is at_ right (shared_fits.mp early).1)))).right
  have := closed_applied good_ inner (beside_fits.mpr ⟨fit, fits.retyped (.ofDefEq (called_is at_ right (shared_fits.mp fit).1).symm)⟩)
  rw [fed_subst] at this
  have lead : Subst.comp (fun p : Fin (t.params + 1 + t.cases) => (.var (p.castAdd (t.size case)) : Expr ζ ℓ _)) (Fin.append all held) = all := funext fun p => Fin.append_left _ _ p
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd (t.params + 1 + t.cases)) : Expr ζ ℓ _).subst (Fin.append all held)) = held := funext fun p => Fin.append_right _ _ p
  rw [lead, rest] at this
  exact ⟨_, this⟩
/-- The recursor computes at each case as its rule does, both given the shared and all the case holds. -/
theorem recursor_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kind η levels all.leads) levels all.leads case held held) :
    ∃ A, E[Γ] ⊢ again text η levels into all (cased text η levels all.leads case held) ≡ (rule text η levels into case).wkClosed.apps (Fin.append all held) : A := by
  have takes := shared_takes at_ right allowed fit
  have major := cased_is at_ sane right takes.params fits
  have one := recursor_applied at_ sane right good allowed fit major.left
  have two := taken_same at_ sane right good takes major
  have three := fed_again at_ sane right good allowed fit fits
  obtain ⟨_, four⟩ := rule_is at_ sane right allowed fit fits
  have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
  exact ⟨_, join one (join two (join three four.symm))⟩

/-! ### Its words given lists, as terms are -/

theorem kind_never (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ kind η levels ps ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, kind, IndArgs.ind, eval_eq E Γ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e
theorem called_never (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) (domain body) : ¬ E[Γ] ⊢ called text η levels ps ≡ .forallE domain body typ := fun same =>
  kind_never sane good ((TypeEq.ofDefEq (called_is at_ right fit).symm).trans same)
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
    rw [split xs] at fit
    rw [called_subst]; exact called_never at_ sane right good (whole_fits.mp fit).1) typed
  rw [split (listed arguments)] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  exact ⟨all, is.trans (congrArg _ (split _)), params, fits.retyped (.ofDefEq (called_is at_ right params))⟩
/-- The recursor given a case computes as its rule does, given the shared and what the case holds. The levels and parameters the case is given are those the recursor is. -/
theorem recursor_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) {others : Fin t.levels → Metalean.Level ℓ} {before parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = t.params + 1 + t.cases) (count : fields.length = t.size case)
    (typed : E[Γ] ⊢ (recursor text η levels into).wkClosed.appList (before ++ [(case_word text η others case).wkClosed.appList (parameters ++ fields)]) : A) :
    E[Γ] ⊢ (recursor text η levels into).wkClosed.appList (before ++ [(case_word text η others case).wkClosed.appList (parameters ++ fields)]) ≡ (rule text η levels into case).wkClosed.appList (before ++ fields) : A := by
  rw [appList_snoc, listed_fits long] at typed ⊢
  obtain ⟨_, _, f_, major_, _⟩ := Defeq.app_inv typed
  have function_ := closed_anywhere (Γ := Γ) (recursor_typed (η := η) (levels := levels) at_ sane right allowed)
  obtain ⟨fit, f_'⟩ := closed_inverted sane good function_ f_
  rw [Expr.subst, called_subst] at f_'
  have major := (((f_.uniqTy sane good f_').forallE_inj sane good).1).conv major_
  let all : Shares t ζ ℓ n := listed before
  change E[Γ] ⊢ _ : called text η levels all.leads at major
  have leads := (shared_fits.mp fit).1
  obtain ⟨all_long, major_is, params, fits⟩ := case_given (levels := others) at_ sane right good (called_never at_ sane right good leads) major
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
  obtain ⟨levels_, same, _⟩ := ((cased_.left.uniqTy sane good major).trans (.ofDefEq (called_is (η := η) at_ right leads))).ind_inj sane good
  have levels_ : others = levels := levels_
  subst levels_
  have params_ := (params_are at_).mp same
  have both := made_same at_ sane good params_ fits
  have fits' : Fits E Γ text (kind η others all.leads) others all.leads case held held := (made_inverted at_ sane good both.right).2
  have moved := cased_.trans (both.trans (.defeqDF (kind_same at_ params_).symm (cased_is at_ sane right leads fits').symm))
  have ruled : (rule text η others into case).wkClosed.appList (before ++ fields) = (rule text η others into case).wkClosed.apps (Fin.append all held) := by
    rw [listed_fits (count := t.params + 1 + t.cases + t.size case) (by rw [List.length_append]; omega)]
    refine congrArg _ (funext fun p => ?_)
    induction p using Fin.addCases with
    | left p =>
      rw [Fin.append_left]
      change (before ++ fields)[p.val]?.getD .prop = before[p.val]?.getD .prop
      rw [List.getElem?_append_left (by omega)]
    | right place => rw [Fin.append_right, held_is]; rfl
  obtain ⟨_, computes⟩ := recursor_computes at_ sane right good allowed fit fits'
  rw [ruled]
  have first := f_'.app (.defeqDF (called_is at_ right leads).symm (.defeqDF (kind_same at_ params_) moved))
  exact (first.left.uniqTy sane good typed).conv (first.trans ((computes.left.uniqTy sane good first.right).conv computes))
#print axioms recursor_given

/-! ### A type of one case is no more than its fields -/

theorem projectible (lone : t.lone = true) (case : Fin t.cases) : IsStructure t.sig 0 case where
  ctor_unique := fun d => Fin.ext (by have := (of_decide_eq_true lone).1; have := d.isLt; have := case.isLt; simp only at *; omega)
  no_indices := Fin.isEmpty
  enabled := lone
  no_recursive := fun j => (Text.lone_empty lone case).elim j
  eta := lone
theorem kind_at (lone : t.lone = true) (case : Fin t.cases) : (args η levels ps).ind 0 (projectible lone case).indices = kind η levels ps := congrArg _ none_is
theorem field_congruent (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (lone : t.lone = true) (field : Fin (t.fields case)) {of of' : Expr ζ ℓ n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (same : E[Γ] ⊢ of ≡ of' : kind η levels ps) :
    E[Γ] ⊢ .proj field of ≡ .proj field of' : text.lies levels ps (fun before : Fin (t.fields case) => .proj before of) field := by
  have := (projectible lone case).projTerm_congr sane field (args_same (η := η) at_ params) (maj₁ := of) (maj₂ := of') (by rw [kind_at lone]; exact same)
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
theorem eta_cased (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (right : text.Right E) (lone : t.lone = true) (case : Fin t.cases) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind η levels ps) :
    E[Γ] ⊢ of ≡ cased text η levels ps case (parts case of) : kind η levels ps := by
  have h := projectible lone case
  have others_ : others (parts case of) = fun before : Fin (t.fields case) => .proj before of := funext parts_field
  have fits : Fits E Γ text (kind η levels ps) levels ps case (parts case of) (parts case of) := ⟨fun field => by rw [parts_field, others_]; exact field_congruent at_ sane lone field params of_, fun own => (Text.lone_empty lone case).elim own⟩
  have made_ := made_same at_ sane good params fits
  have is : h.rebuildTerm (args η levels ps) of = made η levels ps case (parts case of) := by
    rw [made, others_]; exact congrArg (IndArgs.ctor (args η levels ps) 0 case _) (funext fun i => (Text.lone_empty lone case).elim i)
  have type_is := kind_at (η := η) (levels := levels) (ps := ps) lone case
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels ps) (is := h.indices) h ((args_same (η := η) at_ params).params) (fun i => i.elim0) (type_is.symm ▸ of_) (by rw [is, type_is]; exact made_)
  rw [is, type_is] at this; exact this.symm.trans (cased_is at_ sane right params fits).symm
end Branching
end Language.Kernel
