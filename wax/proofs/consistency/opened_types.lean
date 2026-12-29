/- Types with parameters that may hold values of the type they are given to, such as a list in a field of a tree: what MetaLean calls nestable parameters. Such a parameter is a type and stands only as the type of a field, or as what a function or an earlier container in the type of a field gives or holds, as in a list of lists; no index, no other parameter and no other field names it. MetaLean is given the other parameters and these apart, and each field that is of one of these so is a positive one, of which nothing is shown. -/
import branches
import dropped
import Mathlib.Logic.Equiv.Fin.Basic
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain
open Chain (none_is)
/-! ### A field that holds no value of the types themselves -/

section
variable {ζ ζ' : Sigs} {ℓ ℓ' n m : Nat} {α : IndArity} {d : FieldSig α}
/-- The type of a field that holds no value of the types themselves, where these stand for the opened parameters: one of such a parameter, a function to one, or a container of such. -/
def given_over : {n : Nat} → {d : FieldSig α} → PosField ζ ℓ n d → ((i : Fin α.nnestables) → Expr ζ ℓ (n + α.arity i)) → Expr ζ ℓ n
  | _, _, .const type _, _ => type
  | _, _, .pi type _ body, frees => .forallE type (given_over body fun i => (frees i).subst (Subst.wk.liftN _))
  | _, _, .leaf _, _ => .prop
  | _, _, .input (i := i) spots, frees => (frees i).subst (Fin.append Subst.id spots)
  | _, _, .nested (t := t) η levels ps args is, frees => .ind η t levels ps (fun i => given_over (args i) fun j => (frees j).subst ((Subst.wkN _).liftN _)) is
theorem given_over_type {ι : IndSig} {d : FieldSig ι.toIndArity} (apart : d.Nonrecursive) {field : PosField ζ ℓ n d} {a : IndArgs ζ ℓ n ι} : field.type a = given_over field a.inputs := by
  induction field with
  | const => rfl
  | pi _ _ _ ih => cases apart with | pi apart => exact congrArg (Expr.forallE _) (ih apart)
  | leaf => cases apart
  | input => rfl
  | nested _ _ _ _ _ ih => cases apart with | nested apart => exact congrArg (Expr.ind _ _ _ _ · _) (funext fun i => ih i (apart i))
theorem given_over_input {i : Fin α.nnestables} {spots : Subst ζ ℓ (α.arity i) m} {frees : (i : Fin α.nnestables) → Expr ζ ℓ (n + α.arity i)} {σ : Subst ζ ℓ m n} : given_over ((PosField.input spots).subst σ) frees = (frees i).subst (Fin.append Subst.id (spots.comp σ)) := rfl
theorem given_over_subst {field : PosField ζ ℓ n d} {frees : (i : Fin α.nnestables) → Expr ζ ℓ (n + α.arity i)} {σ : Subst ζ ℓ n m} : (given_over field frees).subst σ = given_over (field.subst σ) fun i => (frees i).subst (σ.liftN _) := by
  induction field generalizing m <;> simp [given_over, PosField.subst, *]
theorem given_over_instL {field : PosField ζ ℓ n d} {frees : (i : Fin α.nnestables) → Expr ζ ℓ (n + α.arity i)} {put_ : Param ℓ → Metalean.Level ℓ'} : (given_over field frees){put_} = given_over (field{put_}) fun i => (frees i){put_} := by
  change _ = given_over (field.instL put_) _
  induction field <;> simp [given_over, PosField.instL, *]
theorem given_over_map {field : PosField ζ ℓ n d} {frees : (i : Fin α.nnestables) → Expr ζ ℓ (n + α.arity i)} {within : ζ ≤ ζ'} : (given_over field frees).map within = given_over (field.map within) fun i => (frees i).map within := by
  induction field <;> simp [given_over, PosField.map, *]
end
namespace Branching
variable {t : Branching} {ζ : Sigs}

/-- What MetaLean counts of such types: the parameters kept and those opened, and of each case the fields kept and those that are of an opened one. -/
@[reducible] def opened_arity (t : Branching) (kept opened : Nat) (keeps gives : t.Case → Nat) : IndArity where
  nlevels := t.levels
  nparams := kept
  nnestables := opened
  arity _ := 0
  nsorts := t.sorts
  nindices := t.indices
  nctors := t.cases
  ctors s case := ⟨keeps ⟨s, case⟩, gives ⟨s, case⟩ + t.holds ⟨s, case⟩⟩
  isImpredicative := t.above
  isK := t.bare
  hasProjections := .ofFn t.single
  hasEta := .ofFn fun _ => t.lone
  hasLargeElim := !t.above && (decide (Metalean.Level.one ≤ t.level) || decide (t.sorts = 1 ∧ ∀ s, t.cases s = 0) || t.lone || t.bare)
/-- Which parameters are so opened, which fields are of one of these and in what shape, both apart from the others, which stand in their own order; and the level each such parameter lies in. -/
structure Opening (t : Branching) where
  kept : Nat
  opened : Nat
  params : Fin t.params ≃ Fin kept ⊕ Fin opened
  keeps : t.Case → Nat
  gives : t.Case → Nat
  fields (case : t.Case) : Fin (t.fields case) ≃ Fin (keeps case) ⊕ Fin (gives case)
  early : ∀ case (one other : Fin (keeps case)), one < other → (fields case).symm (.inl one) < (fields case).symm (.inl other)
  shapes (case : t.Case) : Fin (gives case) → FieldSig (t.opened_arity kept opened keeps gives)
  /-- such a field holds no value of the types themselves -/
  apart : ∀ case (j : Fin (gives case)), (shapes case j).Nonrecursive
  low : Fin opened → Metalean.Level t.levels
namespace Opening
variable (o : t.Opening) {case : t.Case}
def param (p : Fin o.kept) : Fin t.params := o.params.symm (.inl p)
def free (i : Fin o.opened) : Fin t.params := o.params.symm (.inr i)
def field (f : Fin (o.keeps case)) : Fin (t.fields case) := (o.fields case).symm (.inl f)
def value (j : Fin (o.gives case)) : Fin (t.fields case) := (o.fields case).symm (.inr j)
theorem param_apart : Function.Injective o.param := fun _ _ same => Sum.inl.inj (o.params.symm.injective same)
/-- The kept fields before one of them. -/
def before (f : Fin (o.keeps case)) (w : Fin f) : Fin (o.field f) := ⟨o.field (w.castLE f.isLt.le), o.early case _ f w.isLt⟩
/-- The parameters and fields kept, among all. -/
abbrev held (case : t.Case) : Fin (o.kept + o.keeps case) → Fin (t.params + t.fields case) := abreast o.param o.field
/-- What MetaLean numbers as one of the positive fields: one of an opened parameter, or a value of the type itself. -/
abbrev Positive (case : t.Case) := Fin (o.gives case) ⊕ Fin (t.holds case)
def positive (j : Fin (o.gives case + t.holds case)) : o.Positive case := finSumFinEquiv.symm j
@[reducible] def arity : IndArity := t.opened_arity o.kept o.opened o.keeps o.gives
/-- Its shape. -/
@[reducible] def shape : o.Positive case → FieldSig o.arity
  | .inl given => o.shapes case given
  | .inr own => shape_after (t.arms case own) (.leaf (t.of case own))
@[reducible] def sig : IndSig where
  toIndArity := o.arity
  fields s case j := o.shape (case := ⟨s, case⟩) (o.positive j)
/-- What the type says without its opened parameters: its other parameters each over those, and that nothing else names one. -/
structure Said (text : t.Text ζ) where
  params : Ctx ζ t.levels 0 o.kept
  param_is : ∀ p, text.params.get (o.param p) = (params.get p).subst (into o.param)
  free_is : ∀ i, text.params.get (o.free i) = .sort (o.low i)
  indices : ∀ s i, Only (abreast o.param id) ((text.indices s).proj i)
  field : ∀ case (f : Fin (o.keeps case)), Only (abreast o.param (o.before f)) (text.field case (o.field f))
  given (case : t.Case) (j : Fin (o.gives case)) : PosField ζ t.levels (o.kept + o.keeps case) (o.shapes case j)
  value : ∀ case (j : Fin (o.gives case)), (text.field case (o.value j)).subst (Branching.given (fun p => .var (p.castAdd (t.fields case))) (fun f => .var (f.natAdd t.params)) (o.value j).isLt.le) = given_over ((given case j).subst (into (o.held case))) fun i => .var ((o.free i).castAdd (t.fields case))
  arm : ∀ case own place, Only (abreast (o.held case) id) (Text.seen_arm text case own _ (t.ahead_low case own) place)
  aim : ∀ case own (i : Fin (t.indices (t.of case own))), Only (abreast (o.held case) id) (Text.seen_aim text case own _ (t.ahead_low case own) (i.natAdd _))
  target : ∀ case i, Only (o.held case) (text.target case i)
variable {o} {text : t.Text ζ} (said : o.Said text)
namespace Said
/-- The same, so left out. -/
noncomputable def seen_indices (_ : o.Said text) (s : Fin t.sorts) : Ctx ζ t.levels o.kept (o.kept + t.indices s) := .ofEntries fun i => ((text.indices s).proj i).subst (out (abreast o.param id))
noncomputable def seen_fields (_ : o.Said text) (case : t.Case) (count : Nat) (low : count ≤ o.keeps case) : Ctx ζ t.levels o.kept (o.kept + count) := .ofEntries fun f : Fin count => (text.field case (o.field (f.castLE low))).subst (out (abreast o.param (o.before (f.castLE low))))
noncomputable def positive (said : o.Said text) {case : t.Case} : (one : o.Positive case) → PosField ζ t.levels (o.kept + o.keeps case) (o.shape one)
  | .inl j => said.given case j
  | .inr own => field_after _ (fun place => (Text.seen_arm text case own _ (t.ahead_low case own) place).subst (out (abreast (o.held case) id))) (text.arm_rank case own) (.leaf fun i => (Text.seen_aim text case own _ (t.ahead_low case own) (i.natAdd _)).subst (out (abreast (o.held case) id)))
noncomputable def block : Inductive ζ o.sig where
  params := said.params
  inputs _ := .nil
  inputLevels := o.low
  indices := said.seen_indices
  level := t.level
  ctors s case := {
    ordinary := fun f => ⟨(text.field ⟨s, case⟩ (o.field f)).subst (out (abreast o.param (o.before f))), text.rank ⟨s, case⟩ (o.field f)⟩
    positive := fun j => said.positive (case := ⟨s, case⟩) (o.positive j)
    targetIndices := fun i => (text.target ⟨s, case⟩ i).subst (out (o.held ⟨s, case⟩)) }
variable {E : Env ζ}
theorem params_among : Among o.param said.params text.params := ⟨o.param_apart, said.param_is⟩
theorem fields_among (case : t.Case) (count : Nat) (low : count ≤ o.keeps case) {all : Nat} (more : all ≤ t.fields case) (inside : ∀ f : Fin count, (o.field (f.castLE low)).val < all) :
    Among (abreast o.param fun f : Fin count => (⟨o.field (f.castLE low), inside f⟩ : Fin all)) (said.params ++ said.seen_fields case count low) (text.params ++ text.fields case all more) :=
  said.params_among.more (fun _ _ less => o.early case _ _ less) fun v => (said.field case (v.castLE low)).symm
theorem indices_among (s : Fin t.sorts) : Among (abreast o.param id) (said.params ++ said.seen_indices s) (text.all s) := by
  have := said.params_among.more (k := t.indices s) (g := id) (B := (text.indices s).proj) (fun _ _ less => less) fun v => (said.indices s v).symm
  rwa [show (Ctx.ofEntries (text.indices s).proj : Ctx ζ t.levels t.params _) = text.indices s from Ctx.ext _ _ fun i => Ctx.proj_ofEntries _ _] at this
/-- All that is kept of what a case holds, and so many values more. -/
theorem held_among (case : t.Case) : Among (o.held case) (said.params ++ said.seen_fields case _ (Nat.le_refl _)) (text.params ++ text.fields case _ (Nat.le_refl _)) :=
  said.fields_among case _ (Nat.le_refl _) (Nat.le_refl _) fun f => (o.field f).isLt
theorem reach_among (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : count ≤ t.arms case own) :
    Among (abreast (o.held case) id) (said.params ++ said.seen_fields case _ (Nat.le_refl _) ++ Ctx.ofEntries fun place : Fin count => (Text.seen_arm text case own _ (t.ahead_low case own) (place.castLE low)).subst (out (abreast (o.held case) id))) (text.params ++ text.fields case _ (Nat.le_refl _) ++ Text.seen_reach text case own _ (t.ahead_low case own) count low) :=
  (said.held_among case).more (g := id) (fun _ _ less => less) fun place => (said.arm case own (place.castLE low)).symm
theorem _root_.Language.Kernel.Only.sort {n m ℓ : Nat} {f : Fin n → Fin m} {level : Metalean.Level ℓ} : Only f (.sort level : Expr ζ ℓ m) := rfl
/-- Whatever fits parameters and indices of the whole fits those kept, where these name only what is kept. -/
theorem fit_kept {n m : Nat} {f : Fin n → Fin m} {Γ : Ctx ζ t.levels 0 n} {Δ : Ctx ζ t.levels 0 m} (among : Among f Γ Δ) (sane : E ⊢ ok) (good : E[Δ] ⊢ ok) {lead : Subst ζ t.levels t.params m} {is : Subst ζ t.levels (t.indices s) m} {lead' : Subst ζ t.levels o.kept n} {is' : Subst ζ t.levels (t.indices s) n}
    (leads : ∀ p, lead (o.param p) = (lead' p).subst (into f)) (spots : ∀ i, is i = (is' i).subst (into f)) (fit : E[Δ] ⊢ Fin.append lead is ⊣ text.all s) : E[Γ] ⊢ Fin.append lead' is' ⊣ said.params ++ said.seen_indices s := by
  have each : ∀ v, Fin.append lead is (abreast o.param id v) = (Fin.append lead' is' v).subst (into f) := fun v => by
    induction v using Fin.addCases with
    | left p => rw [abreast_left, Fin.append_left, Fin.append_left, leads]
    | right i => rw [abreast_right, Fin.append_right, Fin.append_right]; exact spots i
  intro v
  have there := fit (abreast o.param id v)
  rw [each, (said.indices_among s).get, Expr.subst_subst] at there
  refine among.typed sane good ?_
  rw [Expr.subst_subst]
  exact (congrArg (fun σ => Defeq E Δ _ _ (Expr.subst σ _)) (funext fun w => each w)).mp there
/-- Each field of an opened parameter is well said where the containers it names are, and lies no higher than it may. -/
structure Placed (E : Env ζ) (said : o.Said text) : Prop where
  right : ∀ case (j : Fin (o.gives case)), PosFieldWF E said.block (said.params ++ said.seen_fields case _ (Nat.le_refl _)) (Subst.wkN _) (said.given case j)
  below : ∀ case (j : Fin (o.gives case)), (said.given case j).level E said.block Metalean.Level.param ≤ t.level ∨ t.above = true
/-- So said it is well said for MetaLean, where the whole is. -/
theorem block_right (sane : E ⊢ ok) (right : text.Right E) (placed : said.Placed E) : InductiveWF E said.block := by
  have params := said.params_among.right sane right.params
  have all : ∀ s, E[text.all s] ⊢ ok := fun s => (right.indices s).appendCtxWF right.params
  have good : ∀ case count (low : count ≤ t.fields case), E[text.params ++ text.fields case count low] ⊢ ok := fun case => Text.fields_right right.params (right.field case)
  have fits : ∀ {s : Fin t.sorts} {n : Nat} {Γ : Ctx ζ t.levels 0 n} {lead : Subst ζ t.levels o.kept n} {is : Subst ζ t.levels (t.indices s) n}, E[Γ] ⊢ Fin.append lead is ⊣ said.params ++ said.seen_indices s → said.block.IdxWF E Γ s Metalean.Level.param lead is := fun fit =>
    ((@Inductive.forall_argSubst ζ _ _ o.sig _ said.block Metalean.Level.param _ _ _ _ (Defeq E _)).mp (by rw [Ctx.instL_param]; exact fit)).2
  exact {
    flags := {
      impredicative := right.above
      k := fun is => have alone := of_decide_eq_true is; ⟨alone.1, alone.2.2.2, fun s => ⟨alone.2.1 s, fun c => by
        obtain ⟨fields_, holds_⟩ := alone.2.2.1 ⟨s, c⟩
        have all_ : t.fields ⟨s, c⟩ = o.keeps ⟨s, c⟩ + o.gives ⟨s, c⟩ := by simpa using Fintype.card_congr (o.fields ⟨s, c⟩)
        exact ⟨by change o.keeps _ = 0; omega, by change o.gives _ + t.holds _ = 0; omega⟩⟩⟩
      projections := fun s is => by
        have single := of_decide_eq_true (show t.single s = true by simpa using is)
        exact ⟨by simp [single.2.1], single.1, single.2.2⟩
      eta := fun s is => by
        have lone : t.lone = true := by simpa using is
        exact ⟨by simpa using Text.lone_single lone s, fun s c j => by
          change (o.shape (o.positive (case := ⟨s, c⟩) j)).Nonrecursive
          generalize o.positive (case := ⟨s, c⟩) j = one
          cases one with
          | inl j => exact o.apart ⟨s, c⟩ j
          | inr own => exact (Text.lone_empty lone ⟨s, c⟩).elim own⟩
      largeElim := fun is => by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at is
        refine ⟨by simp [is.1], ?_⟩
        rcases is.2 with ((is | is) | is) | is
        · exact .inl is
        · exact .inr ⟨is.1, fun s => .inl (is.2 s)⟩
        · exact .inr ⟨(of_decide_eq_true is).1, fun s => .inr (.inl (by simpa using is))⟩
        · exact .inr ⟨(of_decide_eq_true is).1, fun s => .inr (.inr is)⟩ }
    params := params.teleWF
    inputs := fun _ => .nil
    indices := fun s => by
      have := (TeleWF.of_append ((said.indices_among s).right sane (all s)).teleWF).2
      rwa [Tele.nil_append] at this
    ctors := fun s case => {
      ordinary := fun f => ⟨by
        exact (said.fields_among ⟨s, case⟩ f f.isLt.le (Nat.le_of_lt (o.field f).isLt) fun w => o.early _ _ f w.isLt).kept sane (good _ _ _) (said.field _ f) (said.field _ f) .sort (right.field _ (o.field f)), (right.below ⟨s, case⟩ (o.field f)).symm.imp_left fun is => ⟨right.above is, is⟩⟩
      positive := fun j => by
        change PosFieldWF E said.block _ _ (said.positive (case := ⟨s, case⟩) (o.positive j))
        generalize o.positive (case := ⟨s, case⟩) j = one
        cases one with
        | inl j => exact placed.right ⟨s, case⟩ j
        | inr own =>
          obtain ⟨arms, aims⟩ := right.placed_all ⟨s, case⟩ own
          have whole : ∀ count low, E[text.params ++ text.fields ⟨s, case⟩ _ (Nat.le_refl _) ++ Text.seen_reach text ⟨s, case⟩ own _ (t.ahead_low ⟨s, case⟩ own) count low] ⊢ ok := fun count low =>
            TeleWF.appendCtxWF (P := fun _ => True) (.ofEntries fun place => ⟨_, trivial, arms (place.castLE low)⟩) (good _ _ (Nat.le_refl _))
          refine field_after_right.mpr ⟨fun place => (said.reach_among ⟨s, case⟩ own place (Nat.le_of_lt place.isLt)).kept sane (whole _ _) (said.arm _ own place) (said.arm _ own place) .sort (arms place), .leaf (fits ?_)⟩
          refine said.fit_kept (lead := fun p => .var ((p.castAdd _).castAdd _)) (is := fun i => Text.seen_aim text ⟨s, case⟩ own _ (t.ahead_low ⟨s, case⟩ own) (i.natAdd _)) (said.reach_among ⟨s, case⟩ own _ (Nat.le_refl _)) sane (whole _ _) (fun p => ?_) (fun i => (said.aim ⟨s, case⟩ own i).symm) ?_
          · change _ = Expr.var (abreast (o.held _) id (((p.castAdd _).castAdd _)))
            rw [abreast_left]; exact congrArg (fun v => Expr.var (Fin.castAdd _ v)) (abreast_left (f := o.param) (g := o.field) p).symm
          · refine (congrArg (fun σ : Subst ζ t.levels _ _ => E[_] ⊢ σ ⊣ text.all (t.of ⟨s, case⟩ own)) (funext fun v => ?_)).mp aims
            induction v using Fin.addCases with
            | left p => rw [Text.seen_aim, Fin.append_left, Fin.append_left]
            | right i => rw [Fin.append_right]
      levelOK := fun j => by
        change said.block.LevelOK ((said.positive (case := ⟨s, case⟩) (o.positive j)).level E said.block Metalean.Level.param)
        generalize o.positive (case := ⟨s, case⟩) j = one
        cases one with
        | inl j => exact (placed.below ⟨s, case⟩ j).symm.imp_left fun is => ⟨right.above is, is⟩
        | inr own => exact .inr (by simp only [Said.positive, field_after_level]; exact rank_after_low (right.arms_below ⟨s, case⟩ own) (by simp [PosField.level, block]))
      targetIndices := fits (said.fit_kept (lead := fun p => .var (p.castAdd _)) (said.held_among ⟨s, case⟩) sane (good _ _ _) (fun p => congrArg Expr.var (abreast_left _).symm) (fun i => (said.target ⟨s, case⟩ i).symm) (right.targets ⟨s, case⟩)) } }
#print axioms block_right
end Said
end Opening
end Branching
end Language.Kernel
