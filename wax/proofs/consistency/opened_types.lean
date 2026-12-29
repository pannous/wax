/- Types with parameters that may hold values of the type they are given to, such as a list in a field of a tree: what MetaLean calls nestable parameters. Such a parameter is a type, stands only as the type of a field, and no index, no other parameter and no other field names it. MetaLean is given the other parameters and these apart, and each field that is of one of these is a positive one, of which nothing is shown. -/
import branches
import dropped
import Mathlib.Logic.Equiv.Fin.Basic
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain
open Chain (none_is)
namespace Branching
variable {t : Branching} {ζ : Sigs}

/-- Which parameters are so opened, which fields are of one of these and of which, both apart from the others, which stand in their own order; and the level each such parameter lies in. -/
structure Opening (t : Branching) where
  kept : Nat
  opened : Nat
  params : Fin t.params ≃ Fin kept ⊕ Fin opened
  keeps : t.Case → Nat
  gives : t.Case → Nat
  fields (case : t.Case) : Fin (t.fields case) ≃ Fin (keeps case) ⊕ Fin (gives case)
  early : ∀ case (one other : Fin (keeps case)), one < other → (fields case).symm (.inl one) < (fields case).symm (.inl other)
  of (case : t.Case) : Fin (gives case) → Fin opened
  low : Fin opened → Metalean.Level t.levels
namespace Opening
variable (o : t.Opening) {case : t.Case}
def param (p : Fin o.kept) : Fin t.params := o.params.symm (.inl p)
def free (i : Fin o.opened) : Fin t.params := o.params.symm (.inr i)
def field (f : Fin (o.keeps case)) : Fin (t.fields case) := (o.fields case).symm (.inl f)
def value (j : Fin (o.gives case)) : Fin (t.fields case) := (o.fields case).symm (.inr j)
theorem param_apart : Function.Injective o.param := fun _ _ same => Sum.inl.inj (o.params.symm.injective same)
theorem field_apart : Function.Injective (o.field (case := case)) := fun _ _ same => Sum.inl.inj ((o.fields case).symm.injective same)
/-- The kept fields before one of them. -/
def before (f : Fin (o.keeps case)) (w : Fin f) : Fin (o.field f) := ⟨o.field (w.castLE f.isLt.le), o.early case _ f w.isLt⟩
theorem before_apart (f : Fin (o.keeps case)) : Function.Injective (o.before f) := fun v w same => by
  have := o.field_apart (Fin.ext (Fin.mk.inj same) : o.field (v.castLE f.isLt.le) = o.field (w.castLE f.isLt.le))
  exact Fin.castLE_injective _ this
/-- The parameters and fields kept, among all. -/
abbrev held (case : t.Case) : Fin (o.kept + o.keeps case) → Fin (t.params + t.fields case) := beside o.param o.field
theorem held_apart : Function.Injective (o.held case) := beside_apart o.param_apart o.field_apart
/-- What MetaLean numbers as one of the positive fields: one of an opened parameter, or a value of the type itself. -/
abbrev Positive (case : t.Case) := Fin (o.gives case) ⊕ Fin (t.holds case)
def positive (j : Fin (o.gives case + t.holds case)) : o.Positive case := finSumFinEquiv.symm j
@[reducible] def arity : IndArity where
  nlevels := t.levels
  nparams := o.kept
  nnestables := o.opened
  arity _ := 0
  nsorts := t.sorts
  nindices := t.indices
  nctors := t.cases
  ctors s case := ⟨o.keeps ⟨s, case⟩, o.gives ⟨s, case⟩ + t.holds ⟨s, case⟩⟩
  isImpredicative := t.above
  isK := t.bare
  hasProjections := .ofFn t.single
  hasEta := .ofFn fun _ => t.lone
  hasLargeElim := !t.above && (decide (Metalean.Level.one ≤ t.level) || decide (t.sorts = 1 ∧ ∀ s, t.cases s = 0) || t.lone || t.bare)
/-- Its shape. -/
@[reducible] def shape : o.Positive case → FieldSig o.arity
  | .inl given => .input (o.of case given)
  | .inr own => shape_after (t.arms case own) (.leaf (t.of case own))
@[reducible] def sig : IndSig where
  toIndArity := o.arity
  fields s case j := o.shape (case := ⟨s, case⟩) (o.positive j)
/-- What the type says without its opened parameters: its other parameters each over those, and that nothing else names one. -/
structure Said (text : t.Text ζ) where
  params : Ctx ζ t.levels 0 o.kept
  param_is : ∀ p, text.params.get (o.param p) = (params.get p).subst (into o.param)
  free_is : ∀ i, text.params.get (o.free i) = .sort (o.low i)
  indices : ∀ s i, Only (beside o.param id) ((text.indices s).proj i)
  field : ∀ case (f : Fin (o.keeps case)), Only (beside o.param (o.before f)) (text.field case (o.field f))
  value : ∀ case (j : Fin (o.gives case)), text.field case (o.value j) = .var ((o.free (o.of case j)).castAdd _)
  value_rank : ∀ case (j : Fin (o.gives case)), text.rank case (o.value j) = o.low (o.of case j)
  arm : ∀ case own place, Only (beside (o.held case) id) (Text.seen_arm text case own _ (t.ahead_low case own) place)
  aim : ∀ case own i, Only (beside (o.held case) id) (Text.seen_aim text case own _ (t.ahead_low case own) i)
  target : ∀ case i, Only (o.held case) (text.target case i)
variable {o} {text : t.Text ζ} (said : o.Said text)
namespace Said
/-- The same, so left out. -/
noncomputable def seen_indices (_ : o.Said text) (s : Fin t.sorts) : Ctx ζ t.levels o.kept (o.kept + t.indices s) := .ofEntries fun i => ((text.indices s).proj i).subst (out (beside o.param id))
noncomputable def seen_fields (_ : o.Said text) (case : t.Case) (count : Nat) (low : count ≤ o.keeps case) : Ctx ζ t.levels o.kept (o.kept + count) := .ofEntries fun f : Fin count => (text.field case (o.field (f.castLE low))).subst (out (beside o.param (o.before (f.castLE low))))
noncomputable def positive (_ : o.Said text) {case : t.Case} : (one : o.Positive case) → PosField ζ t.levels (o.kept + o.keeps case) (o.shape one)
  | .inl _ => .input fun j => j.elim0
  | .inr own => field_after _ (fun place => (Text.seen_arm text case own _ (t.ahead_low case own) place).subst (out (beside (o.held case) id))) (text.arm_rank case own) (.leaf fun i => (Text.seen_aim text case own _ (t.ahead_low case own) (i.natAdd _)).subst (out (beside (o.held case) id)))
noncomputable def block : Inductive ζ o.sig where
  params := said.params
  inputs _ := .nil
  inputLevels := o.low
  indices := said.seen_indices
  level := t.level
  ctors s case := {
    ordinary := fun f => ⟨(text.field ⟨s, case⟩ (o.field f)).subst (out (beside o.param (o.before f))), text.rank ⟨s, case⟩ (o.field f)⟩
    positive := fun j => said.positive (case := ⟨s, case⟩) (o.positive j)
    targetIndices := fun i => (text.target ⟨s, case⟩ i).subst (out (o.held ⟨s, case⟩)) }
variable {E : Env ζ}
theorem params_among : Among o.param said.params text.params := ⟨o.param_apart, said.param_is⟩
theorem fields_among (case : t.Case) (count : Nat) (low : count ≤ o.keeps case) {all : Nat} (more : all ≤ t.fields case) (inside : ∀ f : Fin count, (o.field (f.castLE low)).val < all) :
    Among (beside o.param fun f : Fin count => (⟨o.field (f.castLE low), inside f⟩ : Fin all)) (said.params ++ said.seen_fields case count low) (text.params ++ text.fields case all more) :=
  said.params_among.more (fun _ _ less => o.early case _ _ less) fun v => (said.field case (v.castLE low)).symm
theorem indices_among (s : Fin t.sorts) : Among (beside o.param id) (said.params ++ said.seen_indices s) (text.all s) := by
  have := said.params_among.more (k := t.indices s) (g := id) (B := (text.indices s).proj) (fun _ _ less => less) fun v => (said.indices s v).symm
  rwa [show (Ctx.ofEntries (text.indices s).proj : Ctx ζ t.levels t.params _) = text.indices s from Ctx.ext _ _ fun i => Ctx.proj_ofEntries _ _] at this
/-- All that is kept of what a case holds, and so many values more. -/
theorem held_among (case : t.Case) : Among (o.held case) (said.params ++ said.seen_fields case _ (Nat.le_refl _)) (text.params ++ text.fields case _ (Nat.le_refl _)) :=
  said.fields_among case _ (Nat.le_refl _) (Nat.le_refl _) fun f => (o.field f).isLt
theorem reach_among (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : count ≤ t.arms case own) :
    Among (beside (o.held case) id) (said.params ++ said.seen_fields case _ (Nat.le_refl _) ++ Ctx.ofEntries fun place : Fin count => (Text.seen_arm text case own _ (t.ahead_low case own) (place.castLE low)).subst (out (beside (o.held case) id))) (text.params ++ text.fields case _ (Nat.le_refl _) ++ Text.seen_reach text case own _ (t.ahead_low case own) count low) :=
  (said.held_among case).more (g := id) (fun _ _ less => less) fun place => (said.arm case own (place.castLE low)).symm
theorem _root_.Language.Kernel.Only.sort {n m ℓ : Nat} {f : Fin n → Fin m} {level : Metalean.Level ℓ} : Only f (.sort level : Expr ζ ℓ m) := rfl
/-- Whatever fits parameters and indices of the whole fits those kept, where these name only what is kept. -/
theorem fit_kept {n m : Nat} {f : Fin n → Fin m} {Γ : Ctx ζ t.levels 0 n} {Δ : Ctx ζ t.levels 0 m} (among : Among f Γ Δ) (sane : E ⊢ ok) (good : E[Δ] ⊢ ok) {lead : Subst ζ t.levels t.params m} {is : Subst ζ t.levels (t.indices s) m} {lead' : Subst ζ t.levels o.kept n} {is' : Subst ζ t.levels (t.indices s) n}
    (leads : ∀ p, lead (o.param p) = (lead' p).subst (into f)) (spots : ∀ i, is i = (is' i).subst (into f)) (fit : E[Δ] ⊢ Fin.append lead is ⊣ text.all s) : E[Γ] ⊢ Fin.append lead' is' ⊣ said.params ++ said.seen_indices s := by
  have each : ∀ v, Fin.append lead is (beside o.param id v) = (Fin.append lead' is' v).subst (into f) := fun v => by
    induction v using Fin.addCases with
    | left p => rw [beside_left, Fin.append_left, Fin.append_left, leads]
    | right i => rw [beside_right, Fin.append_right, Fin.append_right]; exact spots i
  intro v
  have there := fit (beside o.param id v)
  rw [each, (said.indices_among s).get, Expr.subst_subst] at there
  refine among.typed sane good ?_
  rw [Expr.subst_subst]
  exact (congrArg (fun σ => Defeq E Δ _ _ (Expr.subst σ _)) (funext fun w => each w)).mp there
/-- So said it is well said for MetaLean, where the whole is. -/
theorem block_right (sane : E ⊢ ok) (right : text.Right E) : InductiveWF E said.block := by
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
          | inl => exact .input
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
        | inl => exact .input fun j => j.elim0
        | inr own =>
          obtain ⟨arms, aims⟩ := right.placed_all ⟨s, case⟩ own
          have whole : ∀ count low, E[text.params ++ text.fields ⟨s, case⟩ _ (Nat.le_refl _) ++ Text.seen_reach text ⟨s, case⟩ own _ (t.ahead_low ⟨s, case⟩ own) count low] ⊢ ok := fun count low =>
            TeleWF.appendCtxWF (P := fun _ => True) (.ofEntries fun place => ⟨_, trivial, arms (place.castLE low)⟩) (good _ _ (Nat.le_refl _))
          refine field_after_right.mpr ⟨fun place => (said.reach_among ⟨s, case⟩ own place (Nat.le_of_lt place.isLt)).kept sane (whole _ _) (said.arm _ own place) (said.arm _ own place) .sort (arms place), .leaf (fits ?_)⟩
          refine said.fit_kept (lead := fun p => .var ((p.castAdd _).castAdd _)) (is := fun i => Text.seen_aim text ⟨s, case⟩ own _ (t.ahead_low ⟨s, case⟩ own) (i.natAdd _)) (said.reach_among ⟨s, case⟩ own _ (Nat.le_refl _)) sane (whole _ _) (fun p => ?_) (fun i => (said.aim ⟨s, case⟩ own (i.natAdd _)).symm) ?_
          · change _ = Expr.var (beside (o.held _) id (((p.castAdd _).castAdd _)))
            rw [beside_left]; exact congrArg (fun v => Expr.var (Fin.castAdd _ v)) (beside_left (f := o.param) (g := o.field) p).symm
          · refine (congrArg (fun σ : Subst ζ t.levels _ _ => E[_] ⊢ σ ⊣ text.all (t.of ⟨s, case⟩ own)) (funext fun v => ?_)).mp aims
            induction v using Fin.addCases with
            | left p => rw [Text.seen_aim, Fin.append_left, Fin.append_left]
            | right i => rw [Fin.append_right]
      levelOK := fun j => by
        change said.block.LevelOK ((said.positive (case := ⟨s, case⟩) (o.positive j)).level E said.block Metalean.Level.param)
        generalize o.positive (case := ⟨s, case⟩) j = one
        cases one with
        | inl given =>
          have := right.below ⟨s, case⟩ (o.value given)
          rw [said.value_rank] at this
          refine this.symm.imp (fun is => ⟨right.above is, is⟩) fun low => ?_
          change (o.low _){Metalean.Level.param} ≤ t.level
          simpa using low
        | inr own => exact .inr (by simp only [Said.positive, field_after_level]; exact rank_after_low (right.arms_below ⟨s, case⟩ own) (by simp [PosField.level, block]))
      targetIndices := fits (said.fit_kept (lead := fun p => .var (p.castAdd _)) (said.held_among ⟨s, case⟩) sane (good _ _ _) (fun p => congrArg Expr.var (beside_left _).symm) (fun i => (said.target ⟨s, case⟩ i).symm) (right.targets ⟨s, case⟩)) } }
#print axioms block_right
end Said
end Opening
end Branching
end Language.Kernel
