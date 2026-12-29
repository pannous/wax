/- Types of MetaLean declared together, with parameters and indices, whose cases hold values of types over these and values of the type itself, as many of each and in whatever order: a tree of branches. One may stand as the result of a function, as in a tree with a branch for each count: then what is shown of it is a function of the same. MetaLean takes the values of the type itself last, each with what is shown of it beside it; the words here take them where they stand, and what is shown of them after all of them. -/
import functions
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- Such types by their counts: their level parameters and parameters; how many types they are, and how many indices and cases each has; how many values of other types each case holds, how many of these types and how many in all, which of these stands at each place, of which type each of the latter is, how many values it is a function of, and how many of the others stand before it; the level they lie in, and whether they are propositions that hold what lies above them; and in which order all their cases come. -/
structure Branching where
  levels : Nat
  params : Nat
  sorts : Nat
  indices : Fin sorts → Nat
  cases : Fin sorts → Nat
  fields : (s : Fin sorts) × Fin (cases s) → Nat
  holds : (s : Fin sorts) × Fin (cases s) → Nat
  size : (s : Fin sorts) × Fin (cases s) → Nat
  turn (case : (s : Fin sorts) × Fin (cases s)) : Fin (size case) ≃ Fin (fields case) ⊕ Fin (holds case)
  /-- the values of other types stand in their own order -/
  early : ∀ case (one other : Fin (fields case)), one < other → (turn case).symm (.inl one) < (turn case).symm (.inl other)
  of (case : (s : Fin sorts) × Fin (cases s)) : Fin (holds case) → Fin sorts
  arms (case : (s : Fin sorts) × Fin (cases s)) : Fin (holds case) → Nat
  ahead (case : (s : Fin sorts) × Fin (cases s)) : Fin (holds case) → Nat
  ahead_low : ∀ case own, ahead case own ≤ fields case
  behind : ∀ case own (field : Fin (fields case)), field.val < ahead case own → (turn case).symm (.inl field) < (turn case).symm (.inr own)
  level : Metalean.Level levels
  above : Bool
  total : Nat
  flat : ((s : Fin sorts) × Fin (cases s)) ≃ Fin total
/-- One of the cases of all these types. -/
abbrev Branching.Case (t : Branching) := (s : Fin t.sorts) × Fin (t.cases s)
namespace Branching
theorem var_fits {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {Δ : Ctx ζ ℓ 0 k} (whole : E[Δ] ⊢ ok) : E[Δ] ⊢ Expr.var ⊣ Δ := .id whole
theorem comp_wk {ζ : Sigs} {ℓ count n : Nat} {ps : Subst ζ ℓ count n} : ps.comp Subst.wk = fun p => (ps p).wk := funext fun _ => Expr.subst_wk _
theorem wkN_twice {ζ : Sigs} {ℓ n : Nat} {e : Expr ζ ℓ n} {one two : Nat} : e.subst ((Subst.wkN one).comp (Subst.wkN two)) = (e.wkN one).wkN two := by rw [← Expr.subst_subst, Expr.wkN_eq_subst _ two, Expr.wkN_eq_subst _ one]; rfl
open Chain (none_is function_wk)
variable (t : Branching)
/-- Where each of these stands. -/
def at_field {t : Branching} {case : t.Case} (field : Fin (t.fields case)) : Fin (t.size case) := (t.turn case).symm (.inl field)
def at_own {t : Branching} {case : t.Case} (own : Fin (t.holds case)) : Fin (t.size case) := (t.turn case).symm (.inr own)
/-- One type without indices, of one case that holds no value of the type. -/
def lone : Bool := decide (t.sorts = 1 ∧ (∀ s, t.cases s = 1) ∧ (∀ case, t.holds case = 0) ∧ t.above = false ∧ ∀ s, t.indices s = 0)
/-- One proposition, of one case that holds nothing: each proof of it may be taken for the case. -/
def bare : Bool := decide (t.sorts = 1 ∧ (∀ s, t.cases s = 1) ∧ (∀ case, t.fields case = 0 ∧ t.holds case = 0) ∧ t.level = .zero)
/-- A type of one case without indices, which holds nothing above it: what a value holds may be taken of it. -/
def single (s : Fin t.sorts) : Bool := decide (t.cases s = 1 ∧ t.above = false ∧ t.indices s = 0)
@[reducible] def sig : IndSig where
  nlevels := t.levels
  nparams := t.params
  nnestables := 0
  arity := nofun
  nsorts := t.sorts
  nindices := t.indices
  nctors := t.cases
  ctors s case := ⟨t.fields ⟨s, case⟩, t.holds ⟨s, case⟩⟩
  isImpredicative := t.above
  isK := t.bare
  hasProjections := .ofFn t.single
  hasEta := .ofFn fun _ => t.lone
  hasLargeElim := !t.above && (decide (Metalean.Level.one ≤ t.level) || decide (t.sorts = 1 ∧ ∀ s, t.cases s = 0) || t.lone || t.bare)
  fields s case own := shape_after (t.arms ⟨s, case⟩ own) (.leaf (t.of ⟨s, case⟩ own))
/-- These parameters, and of so many values the first. -/
def given {ζ : Sigs} {ℓ params k n count : Nat} (ps : Subst ζ ℓ params n) (xs : Subst ζ ℓ k n) (low : count ≤ k) : Subst ζ ℓ (params + count) n := Fin.append ps fun before => xs (before.castLE low)
/-- What it says: the types of its parameters and of its indices, each over those before, and those of its fields over the parameters and the fields before, with their levels; what each value of the type itself is a function of, over the same and one over the other, with their levels, and at which indices it lies, over all these; and those of each case, over all it holds. -/
structure Text (ζ : Sigs) where
  params : Ctx ζ t.levels 0 t.params
  indices (s : Fin t.sorts) : Ctx ζ t.levels t.params (t.params + t.indices s)
  field (case : t.Case) (place : Fin (t.fields case)) : Expr ζ t.levels (t.params + place)
  rank (case : t.Case) (place : Fin (t.fields case)) : Metalean.Level t.levels
  arm (case : t.Case) (own : Fin (t.holds case)) (place : Fin (t.arms case own)) : Expr ζ t.levels (t.params + t.ahead case own + place)
  arm_rank (case : t.Case) (own : Fin (t.holds case)) (place : Fin (t.arms case own)) : Metalean.Level t.levels
  aim (case : t.Case) (own : Fin (t.holds case)) : Subst ζ t.levels (t.indices (t.of case own)) (t.params + t.ahead case own + t.arms case own)
  target (case : t.Case) : Subst ζ t.levels (t.indices case.1) (t.params + t.fields case)
variable {t} {ζ : Sigs}
namespace Text
variable (text : t.Text ζ)
/-- The parameters and the others before a value of the type itself, seen from past so many of the others. -/
def front {ζ : Sigs} {t : Branching} (case : t.Case) (own : Fin (t.holds case)) {count : Nat} (low : t.ahead case own ≤ count) : Subst ζ t.levels (t.params + t.ahead case own) (t.params + count) := given (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) low
/-- All a type is a function of. -/
def all (s : Fin t.sorts) : Ctx ζ t.levels 0 (t.params + t.indices s) := text.params ++ text.indices s
def block : Inductive ζ t.sig where
  params := text.params
  inputs := nofun
  inputLevels := nofun
  indices := text.indices
  level := t.level
  ctors s case := { ordinary := fun place => ⟨text.field ⟨s, case⟩ place, text.rank ⟨s, case⟩ place⟩, positive := fun own => field_after _ (fun place => (text.arm ⟨s, case⟩ own place).subst ((front ⟨s, case⟩ own (t.ahead_low ⟨s, case⟩ own)).liftN place)) (text.arm_rank ⟨s, case⟩ own) (.leaf fun i => (text.aim ⟨s, case⟩ own i).subst ((front ⟨s, case⟩ own (t.ahead_low ⟨s, case⟩ own)).liftN _)), targetIndices := text.target ⟨s, case⟩ }
/-- The fields of a case that hold no value of the type, over the parameters. -/
def fields (case : t.Case) (count : Nat) (low : count ≤ t.fields case) : Ctx ζ t.levels t.params (t.params + count) := .ofEntries fun place : Fin count => text.field case (place.castLE low)
/-- What a value of the type itself is a function of, the first so many. -/
def reach (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : count ≤ t.arms case own) : Ctx ζ t.levels (t.params + t.ahead case own) (t.params + t.ahead case own + count) := .ofEntries fun place : Fin count => text.arm case own (place.castLE low)
/-- It is well said: each type has its level, and none lies above the type's own but where that is allowed; nor does a function to it. -/
structure Right (E : Env ζ) : Prop where
  params : E[text.params] ⊢ ok
  indices : ∀ s, E[text.params] ⊢ (text.indices s) ctx
  field : ∀ case (place : Fin (t.fields case)), E[text.params ++ text.fields case place (Nat.le_of_lt place.isLt)] ⊢ text.field case place : .sort (text.rank case place)
  arms : ∀ case own (place : Fin (t.arms case own)), E[text.params ++ text.fields case _ (t.ahead_low case own) ++ text.reach case own place (Nat.le_of_lt place.isLt)] ⊢ text.arm case own place : .sort (text.arm_rank case own place)
  aims : ∀ case own, E[text.params ++ text.fields case _ (t.ahead_low case own) ++ text.reach case own _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var ((p.castAdd _).castAdd _)) (text.aim case own) ⊣ text.all (t.of case own)
  targets : ∀ case, E[text.params ++ text.fields case _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var (p.castAdd _)) (text.target case) ⊣ text.all case.1
  below : ∀ case (place : Fin (t.fields case)), text.rank case place ≤ t.level ∨ t.above = true
  arms_below : ∀ case own (place : Fin (t.arms case own)), .imax (text.arm_rank case own place) t.level ≤ t.level
  above : t.above = true → t.level = .zero
variable {text}
theorem lone_single (lone : t.lone = true) (s : Fin t.sorts) : t.single s = true :=
  have alone := of_decide_eq_true lone; decide_eq_true ⟨alone.2.1 s, alone.2.2.2.1, alone.2.2.2.2 s⟩
theorem lone_empty (lone : t.lone = true) (case : t.Case) : IsEmpty (Fin (t.holds case)) := by
  rw [(of_decide_eq_true lone).2.2.1 case]; exact Fin.isEmpty
/-- Where the parameters and the first of the fields go in a longer row. -/
theorem fields_early {E : Env ζ} {case : t.Case} {count more : Nat} (low : count ≤ more) (all : more ≤ t.fields case) (good : E[text.params ++ text.fields case more all] ⊢ ok) : E[text.params ++ text.fields case more all] ⊢ given (fun p => .var (p.castAdd _)) (fun field : Fin more => .var (field.natAdd _)) low ⊣ text.params ++ text.fields case count (low.trans all) := by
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
theorem fields_right {E : Env ζ} (params : E[text.params] ⊢ ok) {case : t.Case} (field : ∀ place : Fin (t.fields case), E[text.params ++ text.fields case place (Nat.le_of_lt place.isLt)] ⊢ text.field case place : .sort (text.rank case place)) (count : Nat) (low : count ≤ t.fields case) : E[text.params ++ text.fields case count low] ⊢ ok := by
  induction count with
  | zero => exact params
  | succ count ih => exact (ih (Nat.le_of_succ_le low)).snoc ⟨_, field ⟨count, low⟩⟩
theorem reach_right {E : Env ζ} {case : t.Case} {own : Fin (t.holds case)} (arms : ∀ place : Fin (t.arms case own), E[text.params ++ text.fields case _ (t.ahead_low case own) ++ text.reach case own place (Nat.le_of_lt place.isLt)] ⊢ text.arm case own place : .sort (text.arm_rank case own place)) (count : Nat) (low : count ≤ t.arms case own) : E[text.params ++ text.fields case _ (t.ahead_low case own)] ⊢ (text.reach case own count low) ctx :=
  .ofEntries fun place => ⟨_, trivial, arms (place.castLE low)⟩
/-- What a value of the type itself is a function of, seen from past so many of the fields. -/
def seen_arm (text : t.Text ζ) (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : t.ahead case own ≤ count) (place : Fin (t.arms case own)) : Expr ζ t.levels (t.params + count + place) := (text.arm case own place).subst ((front case own low).liftN place)
def seen_reach (text : t.Text ζ) (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : t.ahead case own ≤ count) (arms : Nat) (few : arms ≤ t.arms case own) : Ctx ζ t.levels (t.params + count) (t.params + count + arms) := .ofEntries fun place : Fin arms => seen_arm text case own count low (place.castLE few)
/-- What it lies at, seen from there and from past all it is a function of. -/
def seen_aim (text : t.Text ζ) (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : t.ahead case own ≤ count) : Subst ζ t.levels (t.params + t.indices (t.of case own)) (t.params + count + t.arms case own) :=
  Fin.append (fun p => .var ((p.castAdd _).castAdd _)) fun i => (text.aim case own i).subst ((front case own low).liftN _)
theorem seen_reach_is {case : t.Case} {own : Fin (t.holds case)} {count : Nat} {low : t.ahead case own ≤ count} {arms : Nat} {few : arms ≤ t.arms case own} : seen_reach text case own count low arms few = Ctx.substN (front case own low) _ (text.reach case own arms few) := (Ctx.ofEntries_substN ..).symm
theorem front_here {case : t.Case} {own : Fin (t.holds case)} : (front case own (Nat.le_refl _) : Subst ζ _ _ _) = Subst.id := Fin.append_castAdd_natAdd (f := Expr.var)
theorem front_next {case : t.Case} {own : Fin (t.holds case)} {count : Nat} {low : t.ahead case own ≤ count} : (front case own (Nat.le_succ_of_le low) : Subst ζ _ _ _) = (front case own low).comp Subst.wk := funext fun v => by
  induction v using Fin.addCases with
  | left p => simp only [front, given, Subst.comp, Fin.append_left]; rfl
  | right f => simp only [front, given, Subst.comp, Fin.append_right]; rfl
/-- Whatever is well said of it where only those before it are is so where more are, and back, as it names none of these. -/
def Placed (E : Env ζ) (text : t.Text ζ) (case : t.Case) (own : Fin (t.holds case)) (count : Nat) (low : t.ahead case own ≤ count) (all : count ≤ t.fields case) : Prop :=
  (∀ place : Fin (t.arms case own), E[text.params ++ text.fields case count all ++ seen_reach text case own count low place (Nat.le_of_lt place.isLt)] ⊢ seen_arm text case own count low place : .sort (text.arm_rank case own place)) ∧
    E[text.params ++ text.fields case count all ++ seen_reach text case own count low _ (Nat.le_refl _)] ⊢ seen_aim text case own count low ⊣ text.all (t.of case own)
theorem Right.placed_all {E : Env ζ} (right : text.Right E) (case : t.Case) (own : Fin (t.holds case)) : Placed E text case own _ (t.ahead_low case own) (Nat.le_refl _) := by
  have early := fields_early (t.ahead_low case own) (Nat.le_refl _) (fields_right right.params (right.field case) _ _)
  have lifted := fun count low => SubstEq.liftN (reach_right (right.arms case own) count low) early
  refine ⟨fun place => ?_, ?_⟩
  · rw [seen_reach_is]; exact (right.arms case own place).substitution (lifted place _)
  · rw [seen_reach_is]
    refine (congrArg (fun σ : Subst ζ t.levels _ _ => E[_] ⊢ σ ⊣ text.all (t.of case own)) (funext fun v => ?_)).mp (SubstWF.comp (right.aims case own) (lifted _ _))
    induction v using Fin.addCases with
    | left p =>
      rw [seen_aim, Fin.append_left]; simp only [Subst.comp, Fin.append_left, Expr.subst]
      exact (Subst.liftN_castAdd _ _ _).trans ((congrArg (Expr.wkN · _) (Fin.append_left _ _ p)).trans (Expr.var_wkN _ _))
    | right i => rw [seen_aim, Fin.append_right]; simp only [Subst.comp, Fin.append_right]; rfl
theorem placed_down {E : Env ζ} (sane : E ⊢ ok) {case : t.Case} {own : Fin (t.holds case)} (fields : ∀ count (low : count ≤ t.fields case), E[text.params ++ text.fields case count low] ⊢ ok) (placed : Placed E text case own _ (t.ahead_low case own) (Nat.le_refl _)) : Placed E text case own _ (Nat.le_refl _) (t.ahead_low case own) := by
  have down : ∀ more count (is : count + more = t.fields case) (low : t.ahead case own ≤ count), Placed E text case own count low (by omega) := by
    intro more
    induction more with
    | zero => intro count is low; obtain rfl : count = t.fields case := is; exact placed
    | succ more ih =>
      intro count is low
      obtain ⟨arms, aims⟩ := ih (count + 1) (by omega) (by omega)
      have next : count < t.fields case := by omega
      have good : E[(text.params ++ text.fields case count next.le).snoc (text.field case ⟨count, next⟩)] ⊢ ok := fields (count + 1) next
      have wk_reach : ∀ k few, seen_reach text case own (count + 1) (by omega) k few = Ctx.substN Subst.wk k (seen_reach text case own count low k few) := fun k few => by
        rw [seen_reach_is, seen_reach_is, Ctx.substN_substN, ← front_next]
      have wk_ : ∀ {k : Nat} (e : Expr ζ t.levels (t.params + t.ahead case own + k)), e.subst ((front case own (Nat.le_succ_of_le low)).liftN k) = (e.subst ((front case own low).liftN k)).subst (Subst.wk.liftN k) := fun e => by rw [front_next, ← Subst.liftN_comp, ← Expr.subst_subst]
      have whole : ∀ k few, E[(text.params ++ text.fields case count next.le).snoc (text.field case ⟨count, next⟩) ++ Ctx.substN Subst.wk k (seen_reach text case own count low k few)] ⊢ ok := fun k few => by
        rw [← wk_reach]; exact TeleWF.appendCtxWF (P := fun _ => True) (.ofEntries fun place => ⟨_, trivial, arms (place.castLE few)⟩) good
      refine ⟨fun place => under_strengthen sane (whole _ (Nat.le_of_lt place.isLt)) good ?_, fun v => under_strengthen sane (whole _ (Nat.le_refl _)) good ?_⟩
      · have := arms place
        rw [wk_reach, seen_arm, wk_] at this; exact this
      · have := aims v
        have is_ : ∀ v, seen_aim text case own (count + 1) (by omega) v = (seen_aim text case own count low v).subst (Subst.wk.liftN _) := fun v => by
          induction v using Fin.addCases with
          | left p => rw [seen_aim, seen_aim, Fin.append_left, Fin.append_left]; exact ((Subst.liftN_castAdd (Subst.wk : Subst ζ t.levels _ _) (p.castAdd count) _).trans (Expr.var_wkN _ _)).symm
          | right i => rw [seen_aim, seen_aim, Fin.append_right, Fin.append_right]; exact wk_ _
        rw [wk_reach, is_, show seen_aim text case own (count + 1) (by omega) = (seen_aim text case own count low).comp (Subst.wk.liftN _) from funext is_, ← Expr.subst_subst] at this; exact this
  exact down _ (t.ahead case own) (Nat.add_sub_cancel' (t.ahead_low case own)) (Nat.le_refl _)
theorem placed_here {E : Env ζ} {case : t.Case} {own : Fin (t.holds case)} (placed : Placed E text case own _ (Nat.le_refl _) (t.ahead_low case own)) : (∀ place : Fin (t.arms case own), E[text.params ++ text.fields case _ (t.ahead_low case own) ++ text.reach case own place (Nat.le_of_lt place.isLt)] ⊢ text.arm case own place : .sort (text.arm_rank case own place)) ∧
    E[text.params ++ text.fields case _ (t.ahead_low case own) ++ text.reach case own _ (Nat.le_refl _)] ⊢ Fin.append (fun p => .var ((p.castAdd _).castAdd _)) (text.aim case own) ⊣ text.all (t.of case own) := by
  have here : ∀ {k : Nat} (e : Expr ζ t.levels (t.params + t.ahead case own + k)), e.subst ((front case own (Nat.le_refl _)).liftN k) = e := fun e => by rw [front_here, Subst.liftN_id, Expr.subst_id]
  have reach_ : ∀ k few, seen_reach text case own _ (Nat.le_refl _) k few = text.reach case own k few := fun k few => congrArg Ctx.ofEntries (funext fun place => here _)
  obtain ⟨arms, aims⟩ := placed
  refine ⟨fun place => ?_, ?_⟩
  · have := arms place; rw [reach_, seen_arm, here] at this; exact this
  · rw [reach_, seen_aim, funext fun i => here (text.aim case own i)] at aims; exact aims
/-- Parameters and indices fit as MetaLean asks where they fit in a row. -/
theorem block_aims {E : Env ζ} {n : Nat} {Γ : Ctx ζ t.levels 0 n} {lead : Subst ζ t.levels t.params n} {s : Fin t.sorts} {is : Subst ζ t.levels (t.indices s) n} (fit : E[Γ] ⊢ Fin.append lead is ⊣ text.all s) : text.block.IdxWF E Γ s Metalean.Level.param lead is :=
  ((@Inductive.forall_argSubst ζ _ _ t.sig s text.block Metalean.Level.param _ _ is is (Defeq E _)).mp (by rw [Ctx.instL_param]; exact fit)).2
theorem aims_block {E : Env ζ} {n : Nat} {Γ : Ctx ζ t.levels 0 n} {lead : Subst ζ t.levels t.params n} {s : Fin t.sorts} {is : Subst ζ t.levels (t.indices s) n} (params : E[Γ] ⊢ lead ⊣ text.params) (fit : text.block.IdxWF E Γ s Metalean.Level.param lead is) : E[Γ] ⊢ Fin.append lead is ⊣ text.all s := by
  have := (@Inductive.forall_argSubst ζ _ _ t.sig s text.block Metalean.Level.param _ _ is is (Defeq E _)).mpr ⟨(Inductive.forall_paramSubst text.block Metalean.Level.param (Defeq E _)).mp (by rw [Ctx.instL_param]; exact params), fit⟩
  rw [Ctx.instL_param] at this; exact this
theorem lead_fits {E : Env ζ} {n : Nat} {Δ : Ctx ζ t.levels t.params (t.params + n)} (good : E[text.params ++ Δ] ⊢ ok) : E[text.params ++ Δ] ⊢ (fun p => .var (p.castAdd n)) ⊣ text.params := fun p => by
  have := good.var (p.castAdd n)
  rw [Ctx.get_append, Expr.wkN_eq_subst] at this; exact this
theorem block_right {E : Env ζ} (right : text.Right E) : InductiveWF E text.block where
  flags := {
    impredicative := right.above
    k := fun is => have alone := of_decide_eq_true is; ⟨alone.1, alone.2.2.2, fun s => ⟨alone.2.1 s, fun c => alone.2.2.1 ⟨s, c⟩⟩⟩
    projections := fun s is => by
      have single := of_decide_eq_true (show t.single s = true by simpa using is)
      exact ⟨by simp [single.2.1], single.1, single.2.2⟩
    eta := fun s is => by
      have lone : t.lone = true := by simpa using is
      exact ⟨by simpa using lone_single lone s, fun s c j => (lone_empty lone ⟨s, c⟩).elim j⟩
    largeElim := fun is => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at is
      refine ⟨by simp [is.1], ?_⟩
      rcases is.2 with ((is | is) | is) | is
      · exact .inl is
      · exact .inr ⟨is.1, fun s => .inl (is.2 s)⟩
      · exact .inr ⟨(of_decide_eq_true is).1, fun s => .inr (.inl (by simpa using is))⟩
      · exact .inr ⟨(of_decide_eq_true is).1, fun s => .inr (.inr is)⟩ }
  params := right.params.teleWF
  inputs := nofun
  indices := right.indices
  ctors s case := {
    ordinary := fun place => ⟨right.field ⟨s, case⟩ place, (right.below ⟨s, case⟩ place).symm.imp_left fun is => ⟨right.above is, is⟩⟩
    positive := fun own => by
      obtain ⟨arms, aims⟩ := right.placed_all ⟨s, case⟩ own
      exact field_after_right.mpr ⟨arms, .leaf (block_aims (lead := fun p => .var ((p.castAdd _).castAdd _)) aims)⟩
    levelOK := fun own => .inr (by simp only [block, field_after_level]; exact rank_after_low (right.arms_below ⟨s, case⟩ own) (by simp [PosField.level]))
    targetIndices := block_aims (right.targets ⟨s, case⟩) }
/-- It is taken apart into every level where it lies in no Prop, or is one type that has no case, or one that holds nothing but proofs, or is a proposition and holds nothing. -/
theorem large (E : Env ζ) (apart : t.above = false) (below : ∀ case place, text.rank case place ≤ t.level) (is : Metalean.Level.one ≤ t.level ∨ (t.sorts = 1 ∧ ∀ s, t.cases s = 0) ∨ t.lone = true ∨ t.bare = true) : text.block.LargeElim E := by
  refine ⟨by simp only [apart, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; tauto, ?_⟩
  rcases is with is | ⟨one, is⟩ | is | is
  · exact .inr is
  · have never : ∀ {s} (c : Fin (t.cases s)) {Any : Prop}, Any := fun {s} c _ => by have := is s; have := c.isLt; omega
    exact .inl ⟨one, fun _ c => never c, fun _ c => never c, fun _ c => never c, fun _ c => never c, fun _ c => never c⟩
  · have alone := of_decide_eq_true is
    exact .inl ⟨alone.1, fun s a b => Fin.ext (by have := alone.2.1 s; have := a.isLt; have := b.isLt; simp only at *; omega), fun s c j => (lone_empty is ⟨s, c⟩).elim j, fun s c => .inl ⟨by simpa [Vector.get] using is, alone.2.2.2.2 s⟩, fun s c => below ⟨s, c⟩, fun s c j => (lone_empty is ⟨s, c⟩).elim j⟩
  · have alone := of_decide_eq_true is
    have never : ∀ {s : Fin t.sorts} (c : Fin (t.cases s)) (j : Fin (t.holds ⟨s, c⟩)) {Any : Prop}, Any := fun {s} c j _ => absurd (Nat.lt_of_lt_of_eq j.isLt (alone.2.2.1 ⟨s, c⟩).2) (Nat.not_lt_zero _)
    exact .inl ⟨alone.1, fun s a b => Fin.ext (by have := alone.2.1 s; have := a.isLt; have := b.isLt; simp only at *; omega), fun s c j => never c j, fun s c => .inr ⟨alone.2.2.2, alone.2.2.1 ⟨s, c⟩⟩, fun s c => below ⟨s, c⟩, fun s c j => never c j⟩
/-- A type an environment declares is well said there. -/
theorem stood {E : Env ζ} {η : Head ζ (.inductive t.sig)} (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) : text.Right E := by
  have well : InductiveWF E text.block := at_ ▸ (sane.entryWF η).block
  have fields : ∀ case count (low : count ≤ t.fields case), E[text.params ++ text.fields case count low] ⊢ ok := fun case => fields_right well.params.ctxWF fun place => ((well.ctors case.1 case.2).ordinary place).typeExact
  have placed : ∀ case own, Placed E text case own _ (Nat.le_refl _) (t.ahead_low case own) := fun case own => by
    obtain ⟨arms, leaf⟩ := field_after_right.mp ((well.ctors case.1 case.2).positive own)
    have good : E[text.params ++ text.fields case _ (Nat.le_refl _) ++ seen_reach text case own _ (t.ahead_low case own) _ (Nat.le_refl _)] ⊢ ok := TeleWF.appendCtxWF (P := fun _ => True) (.ofEntries (ts := seen_arm text case own _ (t.ahead_low case own)) fun place => ⟨_, trivial, arms place⟩) (fields case _ (Nat.le_refl _))
    cases leaf with
    | leaf fit => exact placed_down sane (fields case) ⟨arms, aims_block (fun p => by
        have := (lead_fits (fields case _ (Nat.le_refl _)) p).wkN (Δ := seen_reach text case own _ (t.ahead_low case own) _ (Nat.le_refl _))
        rw [Expr.var_wkN, Expr.wkN_eq_subst ((Ctx.get _ _).subst _), Expr.subst_subst] at this; exact this) fit⟩
  exact {
    params := well.params.ctxWF
    indices := well.indices
    arms := fun case own => (placed_here (placed case own)).1
    aims := fun case own => (placed_here (placed case own)).2
    arms_below := fun case own place => by
      rcases (well.ctors case.1 case.2).levelOK own with ⟨zero, _⟩ | low
      · have zero : t.level = .zero := zero
        rw [zero]; exact fun ν => by simp [Nat.imax]
      · exact rank_after_each (by simpa [Text.block, field_after_level, PosField.level] using low) place
    targets := fun case => aims_block (lead_fits (fields case _ _)) (well.ctors case.1 case.2).targetIndices
    field := fun case place => ((well.ctors case.1 case.2).ordinary place).typeExact
    below := fun case place => ((well.ctors case.1 case.2).ordinary place).levelOK.symm.imp_right And.right
    above := well.flags.impredicative }
end Text

/-! ### Its words, given their parameters and indices -/

variable {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat}
def args (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : IndArgs ζ ℓ n t.sig := ⟨η, levels, ps, nofun⟩
/-- The type at these parameters and indices. -/
def kind (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) : Expr ζ ℓ n := (args η levels ps).ind s is
/-- What a case is given: values of other types, and of the type itself, each from its place. -/
def others {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) : Subst ζ ℓ (t.fields case) n := fun field => held (at_field field)
def owns {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own => held (at_own own)
/-- A case, given its parameters and what it holds. -/
def made (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (args η levels ps).ctor case.1 case.2 (others held) (owns held)
variable {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : t.Case} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n}
theorem args_subst : (args η levels ps).subst σ = args η levels (ps.comp σ) := by simp only [args, IndArgs.subst]; congr 1; exact none_is
@[simp] theorem kind_subst : (kind η levels ps s is).subst σ = kind η levels (ps.comp σ) s (is.comp σ) := by rw [kind, IndArgs.ind_subst, args_subst]; rfl
@[simp] theorem made_subst : (made η levels ps case held).subst σ = made η levels (ps.comp σ) case fun place => (held place).subst σ := by rw [made, IndArgs.ctor_subst, args_subst]; rfl
theorem params_are (at_ : (E.get η).block = text.block) : (∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType levels ps p) ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} := by
  rw [at_]; exact (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm
/-- Parameters and indices fit where each of both does. -/
theorem all_are : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels} ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ ∀ i, E[Γ] ⊢ is i ≡ is' i : text.block.indexType levels s ps is i :=
  (@Inductive.forall_argSubst ζ _ _ t.sig s text.block levels ps ps' is is' (Defeq E Γ)).trans (and_congr (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm Iff.rfl)
theorem args_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ (args η levels ps) ≡ (args η levels ps') args := ⟨rfl, rfl, (params_are at_).mpr same, fun i => i.elim0⟩
theorem kind_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels}) : E[Γ] ⊢ kind η levels ps s is ≡ kind η levels ps' s is' : .sort t.level{levels} := by
  obtain ⟨params, spots⟩ := all_are.mp same
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels ps) (a₂ := args η levels ps') (s := s) (is₁ := is) (is₂ := is') rfl rfl ((params_are at_).mpr params) (fun i => i.elim0) (by rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_]; exact spots)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
/-- The type a field has, given the parameters and the values of other types before it. -/
def Text.lies (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : Expr ζ ℓ n :=
  ((text.field case field){levels}).subst (given ps xs field.isLt.le)
/-- What a value of the type itself is a function of, given these, and the indices it lies at, over all that; and those the case lies at, given all it holds of other types. -/
def Text.arms (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Ctx ζ ℓ n (n + t.arms case own) := Ctx.substN (given ps xs (t.ahead_low case own)) _ (text.reach case own _ (Nat.le_refl _)){levels}
def Text.aims (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Subst ζ ℓ (t.indices (t.of case own)) (n + t.arms case own) := fun i => ((text.aim case own i){levels}).subst ((given ps xs (t.ahead_low case own)).liftN _)
def Text.targets (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (xs : Subst ζ ℓ (t.fields case) n) : Subst ζ ℓ (t.indices case.1) n := fun i => ((text.target case i){levels}).subst (Fin.append ps xs)
/-- These types at parameters and indices, wherever those are. -/
abbrev Kinds (t : Branching) (ζ : Sigs) (ℓ : Nat) := (n : Nat) → Subst ζ ℓ t.params n → (s : Fin t.sorts) → Subst ζ ℓ (t.indices s) n → Expr ζ ℓ n
def kinds (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) : t.Kinds ζ ℓ := fun _ => kind η levels
/-- The type of a value of the type itself: a function of what it takes, to that type at the indices of each. -/
def Text.branch (text : t.Text ζ) (type : t.Kinds ζ ℓ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Expr ζ ℓ n :=
  (text.arms levels ps xs own).pi (type _ (fun p => (ps p).wkN _) (t.of case own) (text.aims levels ps xs own))
/-- Two that a case may be given are the same, place by place, those of the type itself at this type and the indices of each. -/
structure Fits (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (type : t.Kinds ζ ℓ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held held' : Fin (t.size case) → Expr ζ ℓ n) : Prop where
  others : ∀ field : Fin (t.fields case), E[Γ] ⊢ held (at_field field) ≡ held' (at_field field) : text.lies levels ps (Branching.others held) field
  owns : ∀ own : Fin (t.holds case), E[Γ] ⊢ held (at_own own) ≡ held' (at_own own) : text.branch type levels ps (Branching.others held) own
theorem lies_is (at_ : (E.get η).block = text.block) (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : ((E.get η).block.ctors case.1 case.2).ordinaryFieldExpr levels ps xs field = text.lies levels ps xs field := by rw [at_]; rfl
theorem front_given {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : Subst.comp (fun v => (Text.front case own (t.ahead_low case own) v : Expr ζ t.levels _){levels}) (Fin.append ps xs) = given ps xs (t.ahead_low case own) := funext fun v => by
  induction v using Fin.addCases with
  | left p => simp only [Subst.comp, Text.front, given, Fin.append_left]; exact Fin.append_left ps xs p
  | right f => simp only [Subst.comp, Text.front, given, Fin.append_right]; exact Fin.append_right ps xs _
/-- What is said past the fields and so many values more, given all of these. -/
theorem front_seen {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} {k : Nat} {e : Expr ζ t.levels (t.params + t.ahead case own + k)} : ((e.subst ((Text.front case own (t.ahead_low case own)).liftN k)){levels}).subst (Subst.liftN (Fin.append ps xs) k) = (e{levels}).subst ((given ps xs (t.ahead_low case own)).liftN k) := by
  rw [Expr.instL_subst, Expr.subst_subst, ← front_given (levels := levels)]
  refine congrArg (Expr.subst · _) ?_
  rw [← Subst.liftN_comp]; exact congrArg (Subst.comp · _) (Subst.instL_liftN levels _ k)
/-- What it is a function of, place by place. -/
theorem arms_are {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : text.arms levels ps xs own = .ofEntries fun place : Fin (t.arms case own) => ((text.arm case own place){levels}).subst ((given ps xs (t.ahead_low case own)).liftN place) := by
  rw [Text.arms, Text.reach, Ctx.ofEntries_instL, Ctx.ofEntries_substN]; rfl
theorem owned_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : ((E.get η).block.ctors case.1 case.2).positiveFieldExpr (args η levels ps) fds own = text.branch (kinds η levels) levels ps fds own := by
  rw [at_]
  change (PosField.subst (Fin.append ps fds) ((field_after _ _ _ (.leaf _)){levels})).type (args η levels ps) = _
  rw [field_after_instL, field_after_subst, field_after_type, Text.branch, arms_are]
  refine congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofEntries (funext fun place => front_seen))
  change ((args η levels ps).subst (Subst.wkN _)).ind _ _ = _
  rw [args_subst]
  exact congrArg₂ (kind η levels · _ ·) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun i => front_seen)
theorem target_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} : ((E.get η).block.ctors case.1 case.2).targetIndex levels ps fds = text.targets levels ps case fds := by rw [at_]; rfl
theorem made_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (each : Fits E Γ text (kinds η levels) levels ps case held held') :
    E[Γ] ⊢ made η levels ps case held ≡ made η levels ps' case held' : kind η levels ps case.1 (text.targets levels ps case (others held)) := by
  have := Defeq.ctor_congr (s := case.1) (c := case.2) (posFds₁ := owns held) (posFds₂ := owns held') sane (.id good) (args_same (η := η) at_ same) (fds₁ := others held) (fds₂ := others held') (fun f => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl]; exact (lies_is at_ _ f).symm ▸ each.others f) (fun i => by
    rw [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, owned_is at_]; exact each.owns i)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, target_is at_] at this
/-- What a case is given, where the whole has a type, is what it holds. -/
theorem made_inverted (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ made η levels ps case held : A) : E[Γ] ⊢ ps ⊣ text.params{levels} ∧ Fits E Γ text (kinds η levels) levels ps case held held := by
  obtain ⟨params, _, fields, positive⟩ := Defeq.ctor_typed sane good typed
  exact ⟨(params_are at_).mp params, fun f => lies_is at_ _ f ▸ fields f, fun i => owned_is at_ ▸ positive i⟩

/-! ### As closed functions of all they take, in the order they stand -/

/-- What stands at a place is one of the two. -/
theorem places {motive : Fin (t.size case) → Prop} (field : ∀ field, motive (at_field field)) (own : ∀ own, motive (at_own own)) (place : Fin (t.size case)) : motive place := by
  rw [← (t.turn case).symm_apply_apply place]
  cases (t.turn case) place with
  | inl one => exact field one
  | inr one => exact own one
theorem Fits.retyped {type type' : t.Kinds ζ ℓ} (fits : Fits E Γ text type levels ps case held held') (same : ∀ own, E[Γ] ⊢ text.branch type levels ps (Branching.others held) own ≡ text.branch type' levels ps (Branching.others held) own typ) : Fits E Γ text type' levels ps case held held' := ⟨fits.others, fun own => (same own).conv (fits.owns own)⟩
theorem params_right (right : text.Right E) : E[text.params{levels}] ⊢ ok := right.params.instLevel levels
theorem all_right (right : text.Right E) : E[(text.all s){levels}] ⊢ ok := ((right.indices s).appendCtxWF right.params).instLevel levels
/-- The type given parameters and indices, where both are its own. -/
def Text.own (_ : t.Text ζ) {ℓ : Nat} (s : Fin t.sorts) : Subst ζ ℓ t.params (t.params + t.indices s) × Subst ζ ℓ (t.indices s) (t.params + t.indices s) := ⟨fun p => .var (p.castAdd _), fun i => .var (i.natAdd _)⟩
variable (text η levels) in
/-- Each type, a function of its parameters and indices. -/
def type_word (s : Fin t.sorts) : Expr ζ ℓ 0 := (text.all s){levels}.lam (kind η levels (text.own s).1 s (text.own s).2)
/-- The type given parameters and indices. -/
def called (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) : Expr ζ ℓ n := (type_word text η levels s).wkClosed.apps (Fin.append ps is)
def calls (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) : t.Kinds ζ ℓ := fun _ => called text η levels
@[simp] theorem called_subst : (called text η levels ps s is).subst σ = called text η levels (ps.comp σ) s (is.comp σ) := by rw [called, Expr.subst_apps, Expr.wkClosed_subst, called]; congr 1; exact Subst.append_comp ..
theorem kind_own (at_ : (E.get η).block = text.block) (right : text.Right E) : E[(text.all s){levels}] ⊢ kind η levels (text.own s).1 s (text.own s).2 : .sort t.level{levels} := kind_same at_ (by
  rw [show Fin.append (text.own s).1 (text.own s).2 = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var)]; exact var_fits (all_right right))
theorem type_typed (at_ : (E.get η).block = text.block) (right : text.Right E) : E[.nil] ⊢ type_word text η levels s : (text.all s){levels}.pi (.sort t.level{levels}) := closed_typed (all_right right) (kind_own at_ right)
theorem called_is (at_ : (E.get η).block = text.block) (right : text.Right E) (fit : E[Γ] ⊢ Fin.append ps is ⊣ (text.all s){levels}) : E[Γ] ⊢ called text η levels ps s is ≡ kind η levels ps s is : .sort t.level{levels} := by
  have := closed_applied (all_right right) (kind_own (η := η) at_ right) fit
  rwa [kind_subst, show Subst.comp (text.own s).1 (Fin.append ps is) = ps from funext fun p => Fin.append_left _ _ p, show Subst.comp (text.own s).2 (Fin.append ps is) = is from funext fun i => Fin.append_right _ _ i] at this
/-- The values of other types that stand before a place, seen from there. -/
def seen (n : Nat) (case : t.Case) (place : Nat) : Subst ζ ℓ (t.fields case) (n + place) := fun before => if low : (at_field before).val < place then .var ⟨n + (at_field before).val, by omega⟩ else .prop
/-- The type of what stands at a place, given the parameters and the values of other types before it. -/
def Text.lying (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (place : Fin (t.size case)) : Expr ζ ℓ n :=
  match t.turn case place with
  | .inl field => text.lies levels ps xs field
  | .inr own => text.branch (calls text η levels) levels ps xs own
theorem lying_field {xs : Subst ζ ℓ (t.fields case) n} (field : Fin (t.fields case)) : text.lying η levels ps xs (at_field field) = text.lies levels ps xs field := by
  unfold Text.lying; rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem lying_own {xs : Subst ζ ℓ (t.fields case) n} (own : Fin (t.holds case)) : text.lying η levels ps xs (at_own own) = text.branch (calls text η levels) levels ps xs own := by
  unfold Text.lying; rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
/-- The type of what stands at a place, over the parameters and all before it. -/
def Text.entry (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) (place : Fin (t.size case)) : Expr ζ ℓ (t.params + place) := text.lying η levels (fun p => .var (p.castAdd _)) (seen _ case place) place
theorem given_subst {k count : Nat} {xs : Subst ζ ℓ k n} {low : count ≤ k} : (given ps xs low).comp σ = given (ps.comp σ) (xs.comp σ) low := Subst.append_comp ..
theorem lies_subst {xs : Subst ζ ℓ (t.fields case) n} {field : Fin (t.fields case)} : (text.lies levels ps xs field).subst σ = text.lies levels (ps.comp σ) (xs.comp σ) field := by
  rw [Text.lies, Text.lies, Expr.subst_subst, given_subst]
theorem aims_subst {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : (text.aims levels ps xs own).comp (σ.liftN _) = text.aims levels (ps.comp σ) (xs.comp σ) own := funext fun i => by
  rw [Text.aims, ← given_subst, ← Subst.liftN_comp, ← Expr.subst_subst]; rfl
theorem arms_subst {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} : Ctx.substN σ _ (text.arms levels ps xs own) = text.arms levels (ps.comp σ) (xs.comp σ) own := by
  rw [Text.arms, Ctx.substN_substN, given_subst]; rfl
theorem wkN_append {k m : Nat} {e : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {xs : Subst ζ ℓ k m} : (e.wkN k).subst (Fin.append σ xs) = e.subst σ := by rw [Expr.wkN_eq_subst, Expr.subst_subst]; congr 1; funext v; exact Fin.append_left _ _ v
theorem wkN_out {k : Nat} {e : Expr ζ ℓ n} : e.subst (Subst.wkN k) = e.wkN k := (Expr.wkN_eq_subst _ _).symm
theorem away {k : Nat} {e : Expr ζ ℓ n} : (e.wkN k).subst (σ.liftN k) = (e.subst σ).wkN k := Expr.wkN_subst ..
theorem branch_subst {type : t.Kinds ζ ℓ} (natural : ∀ {n m : Nat} {ps : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is : Subst ζ ℓ (t.indices s) n} {σ : Subst ζ ℓ n m}, (type n ps s is).subst σ = type m (ps.comp σ) s (is.comp σ)) {xs : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} :
    (text.branch type levels ps xs own).subst σ = text.branch type levels (ps.comp σ) (xs.comp σ) own := by
  rw [Text.branch, Ctx.pi_subst, arms_subst, natural, aims_subst]
  exact congrArg (fun ps => Ctx.pi (type _ ps _ _) _) (funext fun p => away)
theorem targets_subst {xs : Subst ζ ℓ (t.fields case) n} : (text.targets levels ps case xs).comp σ = text.targets levels (ps.comp σ) case (xs.comp σ) := funext fun i => by
  rw [Text.targets, ← Subst.append_comp, ← Expr.subst_subst]; rfl
theorem lying_subst {xs : Subst ζ ℓ (t.fields case) n} {place : Fin (t.size case)} : (text.lying η levels ps xs place).subst σ = text.lying η levels (ps.comp σ) (xs.comp σ) place := by
  unfold Text.lying
  split
  · exact lies_subst
  · exact branch_subst called_subst
/-- What rests on the values of other types before it rests on these alone. -/
theorem given_before {k count : Nat} {xs ys : Subst ζ ℓ k n} {low : count ≤ k} (same : ∀ before : Fin k, before.val < count → xs before = ys before) : given ps xs low = given ps ys low := congrArg (Fin.append ps) (funext fun f => same _ f.isLt)
theorem branch_before {type : t.Kinds ζ ℓ} {xs ys : Subst ζ ℓ (t.fields case) n} {own : Fin (t.holds case)} (same : ∀ before : Fin (t.fields case), before.val < t.ahead case own → xs before = ys before) : text.branch type levels ps xs own = text.branch type levels ps ys own := by
  simp only [Text.branch, Text.arms]
  rw [given_before same]; exact congrArg (fun is => Ctx.pi (type _ _ _ is) _) (funext fun i => by simp only [Text.aims]; rw [given_before same])
theorem entry_at_field (field : Fin (t.fields case)) : text.entry η levels case (at_field field) = text.lies levels (fun p => .var (p.castAdd _)) (seen _ case (at_field field)) field := lying_field field
theorem entry_at_own (own : Fin (t.holds case)) : text.entry η levels case (at_own own) = text.branch (calls text η levels) levels (fun p => .var (p.castAdd _)) (seen _ case (at_own own)) own := lying_own own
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
theorem entry_own (own : Fin (t.holds case)) : (text.entry η levels case (at_own own)).subst (Fin.append ps fun before => held (before.castLE (at_own own).isLt.le)) = text.branch (calls text η levels) levels ps (others held) own := by
  rw [entry_at_own, branch_subst (type := calls text η levels) called_subst, lead_given]
  exact branch_before fun before low => seen_given (t.behind case own before low)
/-- All a case holds, over the parameters. -/
def Text.entries (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Ctx ζ ℓ t.params (t.params + t.size case) := .ofEntries (text.entry η levels case)
/-- What a case holds fits its places where it fits as MetaLean asks, whatever stands before. -/
theorem entries_fit {k : Nat} {Δ : Ctx ζ ℓ 0 k} {lead : Subst ζ ℓ t.params k} {before before' : Subst ζ ℓ k n} :
    E[Γ] ⊢ Fin.append before held ≡ Fin.append before' held' ⊣ Δ ++ Ctx.substN lead _ (text.entries η levels case) ↔ E[Γ] ⊢ before ≡ before' ⊣ Δ ∧ Fits E Γ text (calls text η levels) levels (lead.comp before) case held held' := by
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
  Ctor.forall_ordinarySubst (I := text.block) (ctor := text.block.ctors case.1 case.2) low (motive := Defeq E Γ) (ps₁ := ps) (ps₂ := ps) (fds₁ := fun f => xs (f.castLE low)) (fds₂ := fun f => xs (f.castLE low)) ((Inductive.forall_paramSubst text.block levels (Defeq E Γ)).mp fit) fun f => early (f.castLE low) f.isLt
/-- A field's type is a type once the values before it are of theirs. -/
theorem lies_typed (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (field : Fin (t.fields case)) (early : ∀ before, before < field → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ text.lies levels ps xs field : .sort (text.rank case field){levels} :=
  ((right.field case field).instLevel levels).substitution (fields_fit fit field.isLt.le early)
/-- So do the indices a value of the type itself lies at, wherever all it is a function of is, and those of the case. -/
theorem spots_fit {k : Nat} {Δ : Ctx ζ t.levels 0 k} {lead : Subst ζ t.levels t.params k} {spots : Subst ζ t.levels (t.indices s) k} {σ : Subst ζ ℓ k n} (there : E[Δ] ⊢ Fin.append lead spots ⊣ text.all s) (fit : E[Γ] ⊢ σ ⊣ Δ{levels}) : E[Γ] ⊢ Fin.append (fun p => ((lead p){levels}).subst σ) (fun i => ((spots i){levels}).subst σ) ⊣ (text.all s){levels} := fun v => by
  have := ((there v).instLevel levels).substitution fit
  rw [Expr.instL_subst, Expr.subst_subst, Ctx.get_instL] at this
  have is : (fun v => ((Fin.append lead spots v){levels}).subst σ) = Fin.append (fun p => ((lead p){levels}).subst σ) fun i => ((spots i){levels}).subst σ := funext fun v => by
    induction v using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left]
    | right i => rw [Fin.append_right, Fin.append_right]
  rw [← is]; exact this
theorem aims_fit (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (own : Fin (t.holds case)) (early : ∀ before : Fin (t.fields case), before.val < t.ahead case own → E[Γ] ⊢ xs before : text.lies levels ps xs before) :
    E[Γ ++ text.arms levels ps xs own] ⊢ ok ∧ E[Γ ++ text.arms levels ps xs own] ⊢ Fin.append (fun p => (ps p).wkN _) (text.aims levels ps xs own) ⊣ (text.all (t.of case own)){levels} := by
  have early := fields_fit fit (t.ahead_low case own) early
  have reach := (Text.reach_right (right.arms case own) _ (Nat.le_refl _)).instLevel (Q := fun _ => True) levels fun _ => trivial
  refine ⟨(reach.substitution early).appendCtxWF good, ?_⟩
  have := spots_fit (right.aims case own) (by rw [Ctx.instL_append]; exact SubstEq.liftN reach early)
  refine (congrArg (fun ps => SubstWF E _ _ (Fin.append ps _)) (funext fun p => ?_)).mp this
  exact (Subst.liftN_castAdd _ _ _).trans (congrArg (Expr.wkN · _) (Fin.append_left _ _ p))
theorem targets_fit (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (each : ∀ field, E[Γ] ⊢ xs field : text.lies levels ps xs field) : E[Γ] ⊢ Fin.append ps (text.targets levels ps case xs) ⊣ (text.all case.1){levels} :=
  (congrArg (fun ps => SubstWF E _ _ (Fin.append ps _)) (funext fun p => Fin.append_left ps xs p)).mp (spots_fit (right.targets case) (fields_fit fit (Nat.le_refl _) fun before _ => each before))
/-- A value of the type itself has the same type by its word. -/
theorem branch_same (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (own : Fin (t.holds case)) (early : ∀ before : Fin (t.fields case), before.val < t.ahead case own → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ text.branch (calls text η levels) levels ps xs own ≡ text.branch (kinds η levels) levels ps xs own typ :=
  have ⟨good_, fit⟩ := aims_fit right good params own early
  .ofDefEq (pi_same good_ (called_is at_ right fit)).choose_spec
/-- What is given at the type as a word is given at the type, and back. -/
theorem Fits.kind (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (calls text η levels) levels ps case held held) : Fits E Γ text (Branching.kinds η levels) levels ps case held held := fits.retyped fun own => branch_same at_ right good params own fun before _ => fits.others before
theorem Fits.called (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (Branching.kinds η levels) levels ps case held held) : Fits E Γ text (Branching.calls text η levels) levels ps case held held := fits.retyped fun own => (branch_same at_ right good params own fun before _ => fits.others before).symm
/-- Each of them has the type of its place. -/
theorem Fits.lying (fits : Fits E Γ text (Branching.calls text η levels) levels ps case held held') (place : Fin (t.size case)) : E[Γ] ⊢ held place ≡ held' place : text.lying η levels ps (Branching.others held) place :=
  places (motive := fun place => E[Γ] ⊢ held place ≡ held' place : text.lying η levels ps (Branching.others held) place) (fun field => lying_field (η := η) field ▸ fits.others field) (fun own => lying_own (η := η) own ▸ fits.owns own) place
/-- All a case holds, wherever its parameters are. -/
def Text.held_at (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) {k : Nat} (lead : Subst ζ ℓ t.params k) : Ctx ζ ℓ k (k + t.size case) := Ctx.substN lead _ (text.entries η levels case)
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
      · rw [entry_own]; exact have ⟨good_, fit⟩ := aims_fit right before fit_ own fun earlier less => fields_ earlier (is ▸ t.behind case own earlier less); Ctx.pi_isType good_ (called_is at_ right fit).left
    obtain ⟨u, last⟩ := last ⟨count, low⟩ rfl
    rw [← entry_is] at last
    refine ⟨u, ?_⟩
    have still : Fin.append (fun v : Fin k => (.var (v.castAdd count) : Expr ζ ℓ (k + count))) (fun earlier : Fin count => vars (earlier.castLE (Nat.le_of_succ_le low))) = Expr.var := by
      refine Eq.trans (congrArg _ (funext fun j => dite_eq_left j.isLt)) (Fin.append_castAdd_natAdd (f := Expr.var))
    rw [show (fun earlier : Fin (⟨count, low⟩ : Fin (t.size case)) => vars (earlier.castLE (Fin.isLt ⟨count, low⟩).le)) = fun earlier : Fin count => vars (earlier.castLE (Nat.le_of_succ_le low)) from rfl, still] at last
    exact (congrArg (fun e => Defeq E _ e e _) (Expr.subst_id _)).mp last
theorem fits_places (fits : Fits E Γ text (calls text η levels) levels ps case held held') (place : Fin (t.size case)) :
    E[Γ] ⊢ held place ≡ held' place : ((text.held_at η levels case ps).proj place).subst (Fin.append Subst.id fun earlier => held (earlier.castLE place.isLt.le)) := by
  rw [Text.held_at, Ctx.proj_substN, Expr.subst_subst, Subst.liftN_comp_append, Text.entries, Ctx.proj_ofEntries, show ps.comp Subst.id = ps from funext fun p => Expr.subst_id _]
  refine places (motive := fun place => E[Γ] ⊢ held place ≡ held' place : (text.entry η levels case place).subst (Fin.append ps fun earlier => held (earlier.castLE place.isLt.le))) (fun field => ?_) (fun own => ?_) place
  · rw [entry_field]; exact fits.others field
  · rw [entry_own]; exact fits.owns own
/-- A case, a function of its parameters and of all it holds. -/
def Text.whole (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Ctx ζ ℓ 0 (t.params + t.size case) := text.params{levels} ++ text.held_at η levels case .var
def case_word (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Expr ζ ℓ 0 :=
  (text.whole η levels case).lam (made η levels (fun p => .var (p.castAdd _)) case fun place => .var (place.natAdd _))
def case_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Expr ζ ℓ 0 := (text.whole η levels case).pi (called text η levels (fun p => .var (p.castAdd _)) case.1 (text.targets levels (fun p => .var (p.castAdd _)) case (others fun place => .var (place.natAdd _))))
/-- A case given these. -/
def cased (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n := (case_word text η levels case).wkClosed.apps (Fin.append ps held)
@[simp] theorem cased_subst : (cased text η levels ps case held).subst σ = cased text η levels (ps.comp σ) case fun place => (held place).subst σ := by
  rw [cased, Expr.subst_apps, Expr.wkClosed_subst, cased]; congr 1; exact Subst.append_comp ..
theorem cased_wkN {k : Nat} : (cased text η levels ps case held).wkN k = cased text η levels (fun p => (ps p).wkN k) case fun place => (held place).wkN k := by
  rw [Expr.wkN_eq_subst, cased_subst]; exact congrArg₂ (fun ps held => cased text η levels ps case held) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
theorem whole_right (at_ : (E.get η).block = text.block) (right : text.Right E) (case : t.Case) : E[text.whole η levels case] ⊢ ok := held_at_right at_ right (params_right right) (var_fits (params_right right))
theorem whole_fits : E[Γ] ⊢ Fin.append ps held ≡ Fin.append ps' held' ⊣ text.whole η levels case ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ Fits E Γ text (calls text η levels) levels ps case held held' := entries_fit (lead := .var)
theorem case_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : t.Case) : E[text.whole η levels case] ⊢ made η levels (fun p => .var (p.castAdd _)) case (fun place => .var (place.natAdd _)) : called text η levels (fun p => .var (p.castAdd _)) case.1 (text.targets levels (fun p => .var (p.castAdd _)) case (others fun place => .var (place.natAdd _))) := by
  have good := whole_right (levels := levels) at_ right case
  have fit := var_fits good
  rw [show (Expr.var : Subst ζ ℓ (t.params + t.size case) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  exact .defeqDF (called_is at_ right (targets_fit right params fits.others)).symm (made_same at_ sane good params (fits.kind at_ right good params))
theorem case_word_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : t.Case) : E[.nil] ⊢ case_word text η levels case : case_type text η levels case := closed_typed (whole_right at_ right case) (case_typed at_ sane right case)
theorem cased_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kinds η levels) levels ps case held held) : E[Γ] ⊢ cased text η levels ps case held ≡ made η levels ps case held : kind η levels ps case.1 (text.targets levels ps case (others held)) := by
  have := closed_applied (whole_right at_ right case) (case_typed (η := η) at_ sane right case) (whole_fits.mpr ⟨params, fits.called at_ right good params⟩)
  rw [made_subst, called_subst, targets_subst, lead_given] at this
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _).subst (Fin.append ps held)) = held := funext fun p => Fin.append_right _ _ p
  rw [show Subst.comp (others fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _)) (Fin.append ps held) = others held from funext fun f => congrFun rest (at_field f), rest] at this
  exact .defeqDF (called_is at_ right (targets_fit right params fits.others)) this
/-! ### A value taken apart -/

/-- The indices, over parameters that stand elsewhere. -/
def Text.spots (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) : Ctx ζ ℓ n (n + t.indices s) := Ctx.substN ps _ (text.indices s){levels}
/-- What says something of each value of a type at each of its indices is of this type. -/
def Text.claims (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (s : Fin t.sorts) (type : Subst ζ ℓ t.params (n + t.indices s) → (other : Fin t.sorts) → Subst ζ ℓ (t.indices other) (n + t.indices s) → Expr ζ ℓ (n + t.indices s)) : Expr ζ ℓ n :=
  (text.spots levels ps s).pi (.forallE (type (fun p => (ps p).wkN _) s fun i => .var (i.natAdd n)) (.sort into))
theorem claims_subst {type : {k : Nat} → Subst ζ ℓ t.params k → (s : Fin t.sorts) → Subst ζ ℓ (t.indices s) k → Expr ζ ℓ k} (natural : ∀ {n m : Nat} {ps : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is : Subst ζ ℓ (t.indices s) n} {σ : Subst ζ ℓ n m}, (type ps s is).subst σ = type (ps.comp σ) s (is.comp σ)) : (text.claims levels ps into s type).subst σ = text.claims levels (ps.comp σ) into s type := by
  rw [Text.claims, Ctx.pi_subst, Text.claims, Text.spots, Ctx.substN_substN, Expr.subst, natural]
  exact congrArg (Ctx.pi · _) (congrArg (Expr.forallE · _) (congrArg₂ (type · s ·) (funext fun p => away) (funext fun i => Subst.liftN_var σ i)))
/-- What is said of a value at its indices. -/
theorem claims_given {type : {k : Nat} → Subst ζ ℓ t.params k → (s : Fin t.sorts) → Subst ζ ℓ (t.indices s) k → Expr ζ ℓ k} (natural : ∀ {n m : Nat} {ps : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is : Subst ζ ℓ (t.indices s) n} {σ : Subst ζ ℓ n m}, (type ps s is).subst σ = type (ps.comp σ) s (is.comp σ)) {motive' of' : Expr ζ ℓ n}
    (what : E[Γ] ⊢ motive ≡ motive' : text.claims levels ps into s type) (spots : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ (text.all s){levels}) (same : E[Γ] ⊢ of ≡ of' : type ps s is) : E[Γ] ⊢ .app (motive.apps is) of ≡ .app (motive'.apps is') of' : .sort into := by
  have first := Ctx.pi_applyFamily (Δ := text.spots levels ps s) (σ := Subst.id) (by rw [Expr.subst_id]; exact what) (xs₁ := is) (xs₂ := is') fun i => by
    have := (all_are.mp spots).2 i
    have type := Inductive.indexTele_proj_subst (I := text.block) (ls := levels) s ps Subst.id is i
    simp only [Expr.subst_id] at type
    exact (congrArg (Defeq E Γ _ _) type).mpr this
  rw [Expr.subst, natural, show Subst.comp (fun p => (ps p).wkN (t.indices s)) (Fin.append Subst.id is) = ps from funext fun p => wkN_append.trans (Expr.subst_id _), show Subst.comp (fun i : Fin (t.indices s) => (.var (i.natAdd n) : Expr ζ ℓ _)) (Fin.append Subst.id is) = is from funext fun i => Fin.append_right _ _ i] at first
  exact first.app same
variable {motive : Fin t.sorts → Expr ζ ℓ n}
/-- What is to be shown of each value of the type itself that a case holds, for all that is a function of, and of the case. -/
def Text.hoped (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own =>
  (text.arms levels ps (others held) own).pi (.app (((motive (t.of case own)).wkN _).apps (text.aims levels ps (others held) own)) (reached (held (at_own own)) _))
def Text.due (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) (whole : Expr ζ ℓ n) : Expr ζ ℓ n := .app ((motive case.1).apps (text.targets levels ps case (others held))) whole
theorem hoped_subst {own : Fin (t.holds case)} : (text.hoped levels ps motive case held own).subst σ = text.hoped levels (ps.comp σ) (fun s => (motive s).subst σ) case (fun place => (held place).subst σ) own := by
  rw [Text.hoped, Ctx.pi_subst, arms_subst, Expr.subst, Expr.subst_apps, reached_subst, away]; exact congrArg (fun is => Ctx.pi (Expr.app (Expr.apps _ is) _) _) aims_subst
theorem due_subst {whole : Expr ζ ℓ n} : (text.due levels ps motive case held whole).subst σ = text.due levels (ps.comp σ) (fun s => (motive s).subst σ) case (fun place => (held place).subst σ) (whole.subst σ) := by
  rw [Text.due, Expr.subst, Expr.subst_apps]; exact congrArg (fun is => Expr.app (Expr.apps _ is) _) targets_subst
theorem apps_wkN {k count : Nat} {f : Expr ζ ℓ n} {xs : Subst ζ ℓ count n} : (f.apps xs).wkN k = (f.wkN k).apps fun i => (xs i).wkN k := by
  rw [Expr.wkN_eq_subst, Expr.subst_apps, ← Expr.wkN_eq_subst]; exact congrArg _ (funext fun _ => (Expr.wkN_eq_subst _ _).symm)
theorem hoped_wkN {k : Nat} {own : Fin (t.holds case)} : (text.hoped levels ps motive case held own).wkN k = text.hoped levels (fun p => (ps p).wkN k) (fun s => (motive s).wkN k) case (fun place => (held place).wkN k) own := by
  simp only [Expr.wkN_eq_subst]; exact hoped_subst
theorem due_wkN {k : Nat} {whole : Expr ζ ℓ n} : (text.due levels ps motive case held whole).wkN k = text.due levels (fun p => (ps p).wkN k) (fun s => (motive s).wkN k) case (fun place => (held place).wkN k) (whole.wkN k) := by
  simp only [Expr.wkN_eq_subst]; exact due_subst
/-- What shows it at a case: for all the case holds and what is shown of each value of the type itself, what is to be shown of the case. -/
def asked (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) : Expr ζ ℓ n :=
  let held : Fin (t.size case) → Expr ζ ℓ (n + t.size case) := fun place => .var (place.natAdd n)
  (text.held_at η levels case ps).pi ((Ctx.ofTypes (text.hoped levels (fun p => (ps p).wkN _) (fun s => (motive s).wkN _) case held)).pi ((text.due levels (fun p => (ps p).wkN _) (fun s => (motive s).wkN _) case held (cased text η levels (fun p => (ps p).wkN _) case held)).wkN _))
/-- The parameters and what a case holds, once these are given. -/
theorem lead_once {k : Nat} {xs : Subst ζ ℓ k n} : Subst.comp (fun p => (ps p).wkN k) (Fin.append Subst.id xs) = ps := funext fun _ => wkN_append.trans (Expr.subst_id _)
/-- What is shown at a case given all it asks for. -/
theorem asked_given {one other : Expr ζ ℓ n} {hopes hopes' : Fin (t.holds case) → Expr ζ ℓ n} (shows : E[Γ] ⊢ one ≡ other : asked text η levels ps motive case) (fits : Fits E Γ text (calls text η levels) levels ps case held held') (each : ∀ own, E[Γ] ⊢ hopes own ≡ hopes' own : text.hoped levels ps motive case held own) :
    E[Γ] ⊢ (one.apps held).apps hopes ≡ (other.apps held').apps hopes' : text.due levels ps motive case held (cased text η levels ps case held) := by
  have vars : (fun place : Fin (t.size case) => (Expr.var (place.natAdd n) : Expr ζ ℓ _).subst (Fin.append Subst.id held)) = held := funext fun p => Fin.append_right _ _ p
  have motive_ : (fun s => ((motive s).wkN (t.size case)).subst (Fin.append Subst.id held)) = motive := funext fun _ => wkN_append.trans (Expr.subst_id _)
  have first := Ctx.pi_applyFamily (Δ := text.held_at η levels case ps) (σ := Subst.id) (by rw [Expr.subst_id]; exact shows) (fits_places fits)
  rw [Ctx.pi_subst] at first
  have next := Ctx.pi_applyFamily (σ := Subst.id) (xs₁ := hopes) (xs₂ := hopes') (by rw [Expr.subst_id]; exact first) fun own => by
    rw [Ctx.proj_substN, Expr.subst_subst, Ctx.proj_ofEntries, Subst.liftN_comp_append, wkN_append, Subst.comp_id, hoped_subst, lead_once, motive_, vars]
    exact each own
  rw [Expr.subst_subst, Subst.liftN_comp_append, wkN_append, Subst.comp_id, due_subst, cased_subst, lead_once, motive_, vars] at next
  exact next
def elimination (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (minors : t.Case → Expr ζ ℓ n) : Eliminator ζ ℓ n t.sig :=
  ⟨args η levels ps, nofun, nofun, nofun, into, motive, fun s case => minors ⟨s, case⟩, fun s case own => choice_after (t.arms ⟨s, case⟩ own) .leaf⟩
/-- A value of the type itself among what MetaLean gives a premise, with what is shown of it. -/
def Text.lifted (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (own : Fin (t.holds case)) : Lifting ζ ℓ (n + t.fields case) :=
  let lead : Subst ζ ℓ t.params (n + t.fields case) := fun p => (ps p).wkN _
  let vars : Subst ζ ℓ (t.fields case) (n + t.fields case) := fun field => .var (field.natAdd n)
  lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given lead vars (t.ahead_low case own)).liftN place)) (fun _ => .zero)
    ⟨kind η levels (fun p => (lead p).wkN _) (t.of case own) (text.aims levels lead vars own), .zero, .app ((((motive (t.of case own)).wkN _).wkN _).wk.apps fun i => (text.aims levels lead vars own i).wk) (.var (Fin.last _)), .prop⟩
/-- What MetaLean gives a premise: the values of other types, and then each of the type itself with what is shown of it. -/
def Text.gives (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) : Ctx ζ ℓ n (n + t.fields case + 2 * t.holds case) :=
  (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)) ++ Lifting.tele (text.lifted η levels ps motive case)
/-- All the case holds, in the order it stands, among what MetaLean gives. -/
def given_held (n : Nat) (case : t.Case) : Fin (t.size case) → Expr ζ ℓ (n + t.fields case + 2 * t.holds case) := fun place => match t.turn case place with
  | .inl field => .var ((field.natAdd n).castAdd _)
  | .inr own => .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val, by omega⟩ : Fin (2 * t.holds case)))
def given_hopes (n : Nat) (case : t.Case) : Fin (t.holds case) → Expr ζ ℓ (n + t.fields case + 2 * t.holds case) := fun own => .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val + 1, by omega⟩ : Fin (2 * t.holds case)))
theorem given_field (field : Fin (t.fields case)) : (given_held n case (at_field field) : Expr ζ ℓ _) = .var ((field.natAdd n).castAdd _) := by
  unfold given_held; rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem given_own (own : Fin (t.holds case)) : (given_held n case (at_own own) : Expr ζ ℓ _) = .var (Fin.natAdd (n + t.fields case) (⟨2 * own.val, by omega⟩ : Fin (2 * t.holds case))) := by
  unfold given_held; rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
/-- A premise that takes what the case holds in its order and what is shown of it last, as MetaLean asks for it. -/
def turned (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) (shown : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (text.gives η levels ps motive case).lam ((((shown.wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case))
variable {minors : t.Case → Expr ζ ℓ n}
theorem tele_alike {k : Nat} {one other : Fin k → Lifting ζ ℓ n} (same : ∀ j, (one j).type = (other j).type ∧ (one j).predicate = (other j).predicate) : Lifting.tele one = Lifting.tele other := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Lifting.tele]; rw [ih fun j => same j.castSucc]; simp only [Lifting.subst, same]
theorem liftN_append {k : Nat} : ps.liftN k = Fin.append (fun p => (ps p).wkN k) fun place => .var (place.natAdd n) := funext fun v => by
  induction v using Fin.addCases with
  | left p => rw [Fin.append_left]; exact Subst.liftN_castAdd ..
  | right i => rw [Fin.append_right]; exact Subst.liftN_var ..
theorem field_is (at_ : (E.get η).block = text.block) : Eliminator.field E (elimination η levels ps into motive minors) case.1 case.2 = fun own =>
    let lead : Subst ζ ℓ t.params (n + t.fields case) := fun p => (ps p).wkN _
    let vars : Subst ζ ℓ (t.fields case) (n + t.fields case) := fun field => .var (field.natAdd n)
    lifting_after (t.arms case own) (fun place => ((text.arm case own place){levels}).subst ((given lead vars (t.ahead_low case own)).liftN place)) (fun place => (text.arm_rank case own place){levels})
      (.ofEliminator (((elimination η levels ps into motive minors).subst (Subst.wkN _)).subst (Subst.wkN _)) (t.of case own) (text.aims levels lead vars own)) := by
  funext own
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change PosField.interpret E _ (PosField.subst (ps.liftN (t.fields case)) ((field_after (t.arms case own) _ _ (.leaf _)){levels})) (choice_after (t.arms case own) .leaf) = _
  rw [field_after_instL, field_after_subst, interpret_after, liftN_append]
  refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => front_seen) ?_
  exact congrArg (Lifting.ofEliminator _ _) (funext fun i => front_seen)
theorem gives_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseTele E case.1 case.2 = text.gives η levels ps motive case := by
  rw [Eliminator.caseTele, field_is at_, Text.gives]
  refine congrArg₂ (fun Δ Ξ => Tele.append Δ Ξ) ?_ (tele_alike fun own => lifting_after_alike ⟨?_, ?_⟩)
  · rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_]; rfl
  · change (((args η levels ps).subst (Subst.wkN _)).subst (Subst.wkN _)).ind _ _ = _
    rw [args_subst, args_subst]; exact congrArg (kind η levels · _ _) (funext fun p => ((Expr.wkN_eq_subst _ _).trans (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _))).symm)
  · simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult]; exact congrArg (fun motive : Expr ζ ℓ _ => Expr.app (motive.wk.apps _) _) ((Expr.wkN_eq_subst _ _).trans (congrArg (Expr.subst _) (Expr.wkN_eq_subst _ _))).symm
/-- What is to be shown of the case, there. -/
theorem goal_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseType E case.1 case.2 = text.due levels (fun p => ((ps p).wkN _).wkN _) (fun s => ((motive s).wkN _).wkN _) case (given_held n case) (made η levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case)) := by
  have ps_ : ps.comp ((Subst.wkN (t.fields case)).comp (Subst.wkN (2 * t.holds case))) = fun p => ((ps p).wkN _).wkN _ := funext fun p => wkN_twice
  have others_ : (CtorSig.caseOrdinary (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.fields case) → Expr ζ ℓ _) = others (given_held n case) := (funext given_field).symm
  have owns_ : (CtorSig.casePositive (n := n) ⟨t.fields case, t.holds case⟩ : Fin (t.holds case) → Expr ζ ℓ _) = owns (given_held n case) := (funext given_own).symm
  simp only [Eliminator.caseType, Eliminator.iotaType, Inductive.motiveResult, elimination, Eliminator.targetIndices]
  rw [args_subst, wkN_twice, Text.due, made]
  change Expr.app (Expr.apps _ (((E.get η).block.ctors case.1 case.2).targetIndex levels (ps.comp _) (CtorSig.caseOrdinary ⟨t.fields case, t.holds case⟩))) ((args η levels _).ctor case.1 case.2 (CtorSig.caseOrdinary ⟨t.fields case, t.holds case⟩) (CtorSig.casePositive ⟨t.fields case, t.holds case⟩)) = _
  rw [target_is at_, ps_, others_, owns_]
theorem asked_subst : (asked text η levels ps motive case).subst σ = asked text η levels (ps.comp σ) (fun s => (motive s).subst σ) case := by
  have vars : ∀ place : Fin (t.size case), (Expr.var (place.natAdd n) : Expr ζ ℓ (n + t.size case)).subst (σ.liftN _) = .var (place.natAdd m) := fun place => Subst.liftN_var σ place
  have lead : Subst.comp (fun p => (ps p).wkN (t.size case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ := funext fun p => away
  have motive_ : (fun s => ((motive s).wkN (t.size case)).subst (σ.liftN _)) = fun s => ((motive s).subst σ).wkN _ := funext fun _ => away
  rw [asked, Ctx.pi_subst, Ctx.pi_subst, Ctx.ofTypes_substN, asked]
  refine congrArg₂ Ctx.pi (congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofTypes (funext fun own => ?_))) (Ctx.substN_substN ..)
  · rw [away, due_subst, cased_subst, lead, motive_, funext vars]
  · rw [hoped_subst, lead, motive_, funext vars]
theorem motive_is (at_ : (E.get η).block = text.block) {s} : (elimination η levels ps into motive minors).motiveType s E = text.claims levels ps into s (kind η levels) := by
  rw [Eliminator.motiveType, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change Ctx.pi (Expr.forallE (((args η levels ps).subst (Subst.wkN _)).ind s _) _) _ = _
  rw [args_subst]
  exact congrArg (Ctx.pi · _) (congrArg (fun ps => Expr.forallE (kind η levels ps s _) _) (funext fun p => (Expr.wkN_eq_subst _ _).symm))
theorem choices_same (at_ : (E.get η).block = text.block) (s c j) :
    E[Γ ++ ((E.get (elimination η levels ps into motive minors).args.head).block.ctors s c).ordinaryFieldTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params] ⊢
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j ≡
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j := by
  rw [IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change ChoiceEq E _ _ _ (PosField.subst (ps.liftN (t.fields ⟨s, c⟩)) ((field_after (t.arms ⟨s, c⟩ j) _ _ (.leaf _)){levels})) (PosField.subst (ps.liftN (t.fields ⟨s, c⟩)) ((field_after (t.arms ⟨s, c⟩ j) _ _ (.leaf _)){levels})) (choice_after (t.arms ⟨s, c⟩ j) .leaf) (choice_after (t.arms ⟨s, c⟩ j) .leaf)
  rw [field_after_instL, field_after_subst]
  exact choice_after_same .leaf
/-- What a value is taken apart with: what is to be shown, and what shows it at each case. -/
structure Takes (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) : Prop where
  allowed : text.block.RecAllowed E into
  params : E[Γ] ⊢ ps ⊣ text.params{levels}
  what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)
  shows : ∀ case, E[Γ] ⊢ shown case : asked text η levels ps motive case
theorem gives_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)) (case : t.Case) : E[Γ] ⊢ (text.gives η levels ps motive case) ctx := by
  let F := elimination η levels ps into motive fun _ => .prop
  have hp := (args_same (η := η) at_ params).params
  have := InductiveWF.caseTele_congr (F₁ := F) (F₂ := F) (s := case.1) (c := case.2) (Γ := Γ) (sane.entryWF F.args.head).block rfl rfl hp fun j =>
    (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good case.1 case.2 j rfl rfl hp (fun i => i.elim0) rfl (fun s => (motive_is (minors := fun _ => .prop) at_).symm ▸ what s) (choices_same at_ case.1 case.2 j)).1
  rw [gives_is at_] at this
  exact this.left
theorem fits_wkN {k m : Nat} {Δ : Ctx ζ ℓ 0 m} {xs : Subst ζ ℓ m n} {Ξ : Ctx ζ ℓ n (n + k)} (fit : E[Γ] ⊢ xs ⊣ Δ) : E[Γ ++ Ξ] ⊢ (fun p => (xs p).wkN k) ⊣ Δ := fun p => by
  have := (fit p).wkN (Δ := Ξ)
  rw [Expr.wkN_eq_subst ((Ctx.get _ _).subst _), Expr.subst_subst, show (xs.comp fun v => Expr.var (Ren.wkN k v)) = fun p => (xs p).wkN k from funext fun p => (Expr.wkN_eq_subst _ _).symm] at this
  exact this
/-- What MetaLean gives a premise is what the case holds, and what is shown of its own values. -/
theorem gives_fit (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)) (case : t.Case) :
    E[Γ ++ text.gives η levels ps motive case] ⊢ ok ∧ E[Γ ++ text.gives η levels ps motive case] ⊢ (fun p => ((ps p).wkN _).wkN _) ⊣ text.params{levels} ∧
      Fits E (Γ ++ text.gives η levels ps motive case) text (kinds η levels) levels (fun p => ((ps p).wkN _).wkN _) case (given_held n case) (given_held n case) ∧
      ∀ own, E[Γ ++ text.gives η levels ps motive case] ⊢ given_hopes n case own : text.hoped levels (fun p => ((ps p).wkN _).wkN _) (fun s => ((motive s).wkN _).wkN _) case (given_held n case) own := by
  let F := elimination η levels ps into motive fun _ => .prop
  have good_ := (gives_right at_ sane good params what case).appendCtxWF good
  have places := Eliminator.caseFields (Γ := Γ) (F := F) (E := E) (s := case.1) (c := case.2) (motive := fun e T => E[Γ ++ F.caseTele E case.1 case.2] ⊢ e : T) (by rw [gives_is at_]; exact good_.var)
  rw [gives_is at_] at places
  obtain ⟨fields, owned⟩ := places
  have lead : (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case)) : IndArgs ζ ℓ _ t.sig) = args η levels fun p => ((ps p).wkN _).wkN _ := by
    rw [args_subst, args_subst]; congr 1; funext p; exact (Expr.subst_subst ..).trans wkN_twice
  change ∀ f, E[_] ⊢ _ : ((E.get η).block.ctors case.1 case.2).ordinaryFieldExpr (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))).levels (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))).params _ f at fields
  change ∀ j, E[_] ⊢ _ : ((E.get η).block.ctors case.1 case.2).positiveFieldExpr (((args η levels ps).subst (Subst.wkN (t.fields case))).subst (Subst.wkN (2 * t.holds case))) _ j at owned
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
    have past_ : past = Subst.extend (Fin.init past) (given_held n case (at_own own)) := (Fin.snoc_init_self past).symm.trans (congrArg (Subst.extend (Fin.init past)) (by rw [given_own]; exact Fin.append_right _ _ (Fin.last (2 * own.val))))
    have moved : (Subst.wkN (2 * own.val)).comp (Fin.init past) = (Subst.wkN (2 * t.holds case) : Subst ζ ℓ _ _) := funext fun v => by
      change past (v.castAdd (2 * own.val + 1)) = _; exact Fin.append_left _ _ v
    change Expr.subst past ((text.lifted η levels ps motive case own).predicate.subst (Subst.wkN (2 * own.val)).lift) = _
    rw [past_, Expr.subst_subst, Subst.lift_comp_extend, moved, Text.lifted, lifting_after_at.1, Text.hoped, arms_are]
    have lead_ : Subst.comp (fun p => (ps p).wkN (t.fields case)) (Subst.wkN (2 * t.holds case)) = fun p => ((ps p).wkN _).wkN _ := funext fun p => (Expr.wkN_eq_subst _ _).symm
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own) (σ := Subst.wkN (2 * t.holds case))
    rw [lead_, show Subst.comp (fun field : Fin (t.fields case) => (.var (field.natAdd n) : Expr ζ ℓ _)) (Subst.wkN (2 * t.holds case)) = others (given_held n case) from others_.symm] at aims_
    refine congrArg₂ Ctx.pi (congrArg₂ Expr.app ?_ (Subst.extend_last _ _)) (congrArg Ctx.ofEntries (funext fun place => ?_))
    · rw [Expr.subst_apps, Expr.wk_subst_extend, away]
      exact congrArg₂ Expr.apps (congrArg (Expr.wkN · _) (Expr.wkN_eq_subst _ _).symm) (funext fun i => (Expr.wk_subst_extend ..).trans (congrFun aims_ i))
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, others_]; rfl
theorem asked_wkN {k : Nat} : (asked text η levels ps motive case).wkN k = asked text η levels (fun p => (ps p).wkN k) (fun s => (motive s).wkN k) case := by
  rw [Expr.wkN_eq_subst, asked_subst]; exact congrArg₂ (asked text η levels · · case) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun s => (Expr.wkN_eq_subst _ _).symm)
theorem goal_wkN {k : Nat} : (text.claims levels ps into s (kind η levels)).wkN k = text.claims levels (fun p => (ps p).wkN k) into s (kind η levels) := by
  rw [Expr.wkN_eq_subst, claims_subst (type := fun {_} => kind η levels) kind_subst]; exact congrArg (text.claims levels · into s _) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
variable {shown : t.Case → Expr ζ ℓ n}
/-- So turned a premise is what MetaLean asks for. -/
theorem turned_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (case : t.Case) :
    E[Γ] ⊢ turned text η levels ps motive case (shown case) : (elimination η levels ps into motive minors).caseFnType E case.1 case.2 ∧
      E[Γ ++ text.gives η levels ps motive case] ⊢ ((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case) : (elimination η levels ps into motive minors).caseType E case.1 case.2 := by
  obtain ⟨good_, params_, fits, hopes⟩ := gives_fit (η := η) at_ sane good takes.params takes.what case
  have shows := ((takes.shows case).wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele (text.lifted η levels ps motive case))
  have what := ((takes.what case.1).wkN (Δ := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels})).wkN (Δ := Lifting.tele (text.lifted η levels ps motive case))
  rw [Tele.append_assoc, asked_wkN, asked_wkN] at shows
  rw [Tele.append_assoc, goal_wkN, goal_wkN] at what
  have given_ := asked_given shows (fits.called at_ right good_ params_) hopes
  have body := Defeq.defeqDF (claims_given (type := fun {_} => kind η levels) kind_subst what (targets_fit right params_ fits.others) (cased_is at_ sane right good_ params_ fits)) given_
  rw [Eliminator.caseFnType, gives_is at_, goal_is at_]
  exact ⟨Ctx.lam_congr (gives_right at_ sane good takes.params takes.what case) body, body⟩
/-- A value taken apart, with premises that take what a case holds in its order. -/
def taken (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).apply s is of
theorem lifted_subst {own : Fin (t.holds case)} : (text.lifted η levels ps motive case own).subst (σ.liftN _) = text.lifted η levels (ps.comp σ) (fun s => (motive s).subst σ) case own := by
  have lead_ : Subst.comp (fun p => (ps p).wkN (t.fields case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ := funext fun p => away
  have vars_ : Subst.comp (fun field : Fin (t.fields case) => (.var (field.natAdd n) : Expr ζ ℓ _)) (σ.liftN _) = fun field => .var (field.natAdd m) := funext fun field => Subst.liftN_var σ field
  have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own) (σ := σ.liftN _)
  rw [lead_, vars_] at aims_
  rw [Text.lifted, lifting_after_subst, Text.lifted]
  refine congrArg₂ (fun types lifting => lifting_after (t.arms case own) types _ lifting) (funext fun place => ?_) ?_
  · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, vars_]
  · simp only [Lifting.subst, kind_subst, Expr.subst, Expr.subst_apps, Expr.wk_subst_lift, Subst.lift_last, away]
    rw [aims_, show Subst.comp (fun p => ((ps p).wkN (t.fields case)).wkN (t.arms case own)) ((σ.liftN _).liftN _) = fun p => (((ps.comp σ) p).wkN _).wkN _ from funext fun p => away.trans (congrArg (Expr.wkN · _) away)]
    exact congrArg (fun is => (⟨_, .zero, .app (Expr.apps _ is) _, .prop⟩ : Lifting ζ ℓ _)) (funext fun i => congrArg Expr.wk (congrFun aims_ i))
theorem turned_subst {one : Expr ζ ℓ n} : (turned text η levels ps motive case one).subst σ = turned text η levels (ps.comp σ) (fun s => (motive s).subst σ) case (one.subst σ) := by
  have split : ∀ {n : Nat} {ps : Subst ζ ℓ t.params n} {motive : Fin t.sorts → Expr ζ ℓ n} {body : Expr ζ ℓ (n + t.fields case + 2 * t.holds case)}, (text.gives η levels ps motive case).lam body = (Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels} : Ctx ζ ℓ n (n + t.fields case)).lam ((Lifting.tele (text.lifted η levels ps motive case)).lam body) := by
    intros; rw [Text.gives, Ctx.lam, Tele.foldr_append]
  rw [turned, turned, split, split, Ctx.lam_subst, Ctx.lam_subst, Lifting.tele_subst, Ctx.substN_substN]
  refine congrArg (fun body => Ctx.lam body _) (congrArg₂ Ctx.lam ?_ (congrArg Lifting.tele (funext fun own => lifted_subst)))
  rw [Expr.subst_apps, Expr.subst_apps, away, away]
  refine congrArg₂ (fun held hopes => Expr.apps (Expr.apps _ held) hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
  · rw [given_field, given_field]
    exact (Subst.liftN_castAdd _ _ _).trans ((congrArg (Expr.wkN · _) (Subst.liftN_var σ field)).trans (Expr.var_wkN _ _))
  · rw [given_own, given_own]; exact Subst.liftN_var _ _
  · exact Subst.liftN_var _ _
/-- What a value is taken apart with, elsewhere. -/
theorem elimination_subst {shown : t.Case → Expr ζ ℓ n} : (elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)).subst σ = elimination η levels (ps.comp σ) into (fun s => (motive s).subst σ) fun case => turned text η levels (ps.comp σ) (fun s => (motive s).subst σ) case ((shown case).subst σ) := by
  simp only [elimination, Eliminator.subst, args_subst, turned_subst]; congr 1
  any_goals exact none_is
  funext s c own
  have : ∀ {count n m : Nat} {σ : Subst ζ ℓ n m} {q : FieldElim ζ ℓ (n + count) (.leaf (t.of ⟨s, c⟩ own) : FieldSig t.sig.toIndArity)}, (choice_after count q).subst σ = choice_after count (q.subst (σ.liftN count)) := choice_after_subst
  exact this
@[simp] theorem taken_subst : (taken text η levels ps into motive shown s is of).subst σ = taken text η levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s (is.comp σ) (of.subst σ) := by
  rw [taken, Eliminator.apply_subst, taken, elimination_subst]
/-- A value of the type itself that a case holds, taken apart for all it is a function of. -/
def onward (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) (own : Fin (t.holds case)) : Expr ζ ℓ n :=
  (text.arms levels ps (others held) own).lam (taken text η levels (fun p => (ps p).wkN _) into (fun s => (motive s).wkN _) (fun case => (shown case).wkN _) (t.of case own) (text.aims levels ps (others held) own) (reached (held (at_own own)) _))
theorem taken_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (spots : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ (text.all s){levels}) {of' : Expr ζ ℓ n} (of_ : E[Γ] ⊢ of ≡ of' : kind η levels ps s is) : E[Γ] ⊢ taken text η levels ps into motive shown s is of ≡ taken text η levels ps into motive shown s is' of' : .app ((motive s).apps is) of := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  exact Defeq.recr (F₁ := F) (F₂ := F) (s := s) (is₁ := is) (is₂ := is') (args_same at_ takes.params) rfl (fun i => i.elim0) (fun i => i.elim0) rfl (by rw [show F.args.head = η from rfl, at_]; exact takes.allowed)
    (fun s => by rw [motive_is at_]; exact takes.what s) (fun s c => (turned_typed at_ sane right good takes ⟨s, c⟩).1) (choices_same at_) (by rw [show F.args.head = η from rfl, at_]; exact (all_are.mp spots).2) of_
/-- It computes at each case to what shows it there, given all the case holds and each of its own values taken apart. -/
theorem taken_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels ps into motive shown) (fits : Fits E Γ text (kinds η levels) levels ps case held held) :
    E[Γ] ⊢ taken text η levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made η levels ps case held) ≡ ((shown case).apps held).apps (onward text η levels ps into motive shown held) : text.due levels ps motive case held (made η levels ps case held) := by
  let F := elimination η levels ps into motive fun case => turned text η levels ps motive case (shown case)
  have head : F.args.head = η := rfl
  have params := (args_same (η := η) at_ takes.params).params
  have fields : ∀ f, E[Γ] ⊢ others held f : ((E.get F.args.head).block.ctors case.1 case.2).ordinaryFieldExpr F.args.levels F.args.params (others held) f := fun f => (lies_is (η := η) at_ _ f).symm ▸ fits.others f
  have a := fun s => (motive_is at_ (s := s) (into := into) (motive := motive) (minors := fun case => turned text η levels ps motive case (shown case))) ▸ takes.what s
  have b : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c := fun s c => (turned_typed at_ sane right good takes ⟨s, c⟩).1
  have c : ∀ i, E[Γ] ⊢ owns held i : ((E.get F.args.head).block.ctors case.1 case.2).positiveFieldExpr F.args (others held) i := fun i => (owned_is (ps := ps) (fds := others held) (own := i) at_).symm ▸ fits.owns i
  have allowed : (E.get F.args.head).block.RecAllowed E into := by rw [head, at_]; exact takes.allowed
  have left := Eliminator.iotaLhs_hasType (F := F) (s := case.1) (c := case.2) sane (.id good) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have right_ := Eliminator.iotaRhs_hasType (F := F) (s := case.1) (c := case.2) sane good params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have targets_ : F.targetIndices E case.1 case.2 (others held) = text.targets levels ps case (others held) := target_is (η := η) at_
  have type_is : F.iotaType E case.1 case.2 (others held) (owns held) = text.due levels ps motive case held (made η levels ps case held) := by rw [Eliminator.iotaType, targets_]; rfl
  have left_is : F.iotaLhs E case.1 case.2 (others held) (owns held) = taken text η levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made η levels ps case held) := by rw [Eliminator.iotaLhs, targets_]; rfl
  have hopes_ : F.iotaIH E case.1 case.2 (others held) (owns held) = onward text η levels ps into motive shown held := by
    funext own
    have lead_ : Subst.comp (fun p => (ps p).wkN (t.fields case)) (Fin.append Subst.id (others held)) = ps := lead_once
    have vars_ : Subst.comp (fun field : Fin (t.fields case) => (.var (field.natAdd n) : Expr ζ ℓ _)) (Fin.append Subst.id (others held)) = others held := funext fun field => Fin.append_right _ _ field
    have aims_ := aims_subst (text := text) (levels := levels) (ps := fun p => (ps p).wkN (t.fields case)) (xs := fun field => .var (field.natAdd n)) (own := own) (σ := Fin.append Subst.id (others held))
    rw [lead_, vars_] at aims_
    rw [Eliminator.iotaIH, field_is at_]
    change Expr.subst (Subst.id.extend (held (at_own own))) (Expr.subst (Subst.lift (Fin.append Subst.id (others held))) (lifting_after _ _ _ _).value) = _
    rw [Expr.subst_subst, Subst.lift_comp_extend, Subst.comp_id, lifting_after_at.2, onward, arms_are]
    refine congrArg₂ Ctx.lam ?_ (congrArg Ctx.ofEntries (funext fun place => ?_))
    · simp only [Lifting.ofEliminator]
      rw [Eliminator.apply_subst, Eliminator.subst_subst, Eliminator.subst_subst, Eliminator.subst_subst, Subst.wk_comp_extend, taken]
      have all_ : (Subst.wkN (t.fields case)).comp ((Subst.wkN (t.arms case own)).comp (Subst.liftN (Fin.append Subst.id (others held)) (t.arms case own))) = (Subst.wkN (t.arms case own) : Subst ζ ℓ n _) := by
        rw [Subst.wkN_comp_liftN, ← Subst.comp_assoc, Subst.wkN_comp_append, Subst.id_comp]
      rw [all_, elimination_subst, show ps.comp (Subst.wkN (t.arms case own)) = fun p => (ps p).wkN _ from funext fun p => (Expr.wkN_eq_subst _ _).symm]
      simp only [wkN_out]
      refine congrArg₂ (Eliminator.apply _ _) (funext fun i => ?_) (Subst.extend_last _ _)
      exact (Expr.wk_subst_extend ..).trans (congrFun aims_ i)
    · rw [Expr.subst_subst, Subst.liftN_comp, given_subst, lead_, vars_]
  have opened := Eliminator.iotaRhs_lam_of_fields (F := F) (s := case.1) (c := case.2) (fs := others held) (xs := owns held) sane (.id good) (by
      have := (turned_typed (minors := fun case => turned text η levels ps motive case (shown case)) at_ sane right good takes case).2
      rwa [← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_] at this) (by
      change turned text η levels ps motive case (shown case) = _
      rw [turned, ← gives_is (into := into) (minors := fun case => turned text η levels ps motive case (shown case)) at_]) params
    (fun j => (Eliminator.field_congr (F₁ := F) (F₂ := F) sane good case.1 case.2 j rfl rfl params (fun i => i.elim0) rfl a (choices_same at_ case.1 case.2 j)).2 (fun i => i.elim0) allowed b (choices_same at_)) fields c
  have opened_is : (((((shown case).wkN _).wkN _).apps (given_held n case)).apps (given_hopes n case)).subst (CtorSig.caseSubst ⟨t.fields case, t.holds case⟩ (others held) (owns held) (F.iotaIH E case.1 case.2 (others held) (owns held))) = ((shown case).apps held).apps (onward text η levels ps into motive shown held) := by
    rw [Expr.subst_apps, Expr.subst_apps, CtorSig.caseSubst, wkN_append, wkN_append, Expr.subst_id, hopes_]
    refine congrArg₂ (fun held hopes => ((shown case).apps held).apps hopes) (funext (places (fun field => ?_) fun own => ?_)) (funext fun own => ?_)
    · rw [given_field]; exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
    · rw [given_own]; exact (Fin.append_right _ _ _).trans (Fin.interleave_left _ _ own)
    · exact (Fin.append_right _ _ _).trans (Fin.interleave_right _ _ own)
  rw [opened_is] at opened
  rw [type_is] at left right_ opened
  rw [left_is] at left
  have whole_ := claims_given (type := fun {_} => kind η levels) kind_subst (takes.what case.1) (targets_fit right takes.params fits.others) (made_same at_ sane good takes.params fits)
  rcases takes.allowed with large | rfl
  · have := Defeq.iota (F := F) (s := case.1) (c := case.2) (by rw [head, at_]; exact large) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) a b (choices_same at_) fields c (by rw [type_is]; exact whole_) (by rw [type_is, left_is]; exact left) (by rw [type_is]; exact right_)
    rw [type_is, left_is] at this
    exact this.trans opened
  · exact .proofIrrel whole_ left opened.right

/-! ### Its recursor, a function of its parameters, of what is to be shown, of what shows it at each case, of the indices and of a value -/

theorem fits_vars {k : Nat} {Δ : Ctx ζ ℓ 0 (n + k)} (good : E[Δ] ⊢ ok) : E[Δ] ⊢ Fin.append (fun p => .var (p.castAdd k)) (fun place => .var (place.natAdd n)) ⊣ Δ := by
  rw [show Fin.append (fun p => .var (p.castAdd k)) (fun place => .var (place.natAdd n)) = (Expr.var : Subst ζ ℓ (n + k) _) from Fin.append_castAdd_natAdd (f := Expr.var)]; exact var_fits good
theorem comp_wkN {k : Nat} : ps.comp (fun p => (.var (p.castAdd k) : Expr ζ ℓ (n + k))) = fun p => (ps p).wkN _ := funext fun _ => (Expr.wkN_eq_subst _ _).symm
/-- What shows it at a case is a proposition or a type. -/
theorem asked_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)) (case : t.Case) : ∃ u, E[Γ] ⊢ asked text η levels ps motive case : .sort u := by
  have good_ := held_at_right (levels := levels) (case := case) at_ right good params
  obtain ⟨_, fits⟩ := entries_fit.mp (fits_vars good_)
  rw [comp_wkN] at fits
  have params_ := fits_wkN (Ξ := text.held_at η levels case ps) params
  have fits_ := fits.kind at_ right good_ params_
  have what_ : ∀ s, E[Γ ++ text.held_at η levels case ps] ⊢ (motive s).wkN _ : text.claims levels (fun p => (ps p).wkN _) into s (kind η levels) := fun s => goal_wkN ▸ (what s).wkN (Δ := text.held_at η levels case ps)
  have hopes : ∀ own, ∃ u, E[Γ ++ text.held_at η levels case ps] ⊢ text.hoped levels (fun p => (ps p).wkN _) (fun s => (motive s).wkN _) case (fun place => .var (place.natAdd n)) own : .sort u := fun own => by
    obtain ⟨far, spots⟩ := aims_fit right good_ params_ own fun before _ => fits_.others before
    have what_ := (what_ (t.of case own)).wkN (Δ := text.arms levels (fun p => (ps p).wkN _) (others fun place => .var (place.natAdd n)) own)
    rw [goal_wkN] at what_
    exact Ctx.pi_isType far (claims_given (type := fun {_} => kind η levels) kind_subst what_ spots (reached_same far (fits_.owns own)))
  have good__ := TeleWF.appendCtxWF (TeleWF.ofTypes (P := fun _ => True) fun own => ⟨_, trivial, (hopes own).choose_spec⟩) good_
  have body := (claims_given (type := fun {_} => kind η levels) kind_subst (what_ _) (targets_fit right params_ fits_.others) (cased_is at_ sane right good_ params_ fits_)).left.wkN (Δ := Ctx.ofTypes (text.hoped levels (fun p => (ps p).wkN _) (fun s => (motive s).wkN _) case fun place => .var (place.natAdd n)))
  rw [Expr.wkN_sort] at body
  obtain ⟨_, inner⟩ := Ctx.pi_isType good__ body
  exact Ctx.pi_isType good_ inner
/-- The indices stand where the parameters fit. -/
theorem spots_right (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) : E[Γ ++ text.spots levels ps s] ⊢ ok ∧ E[Γ ++ text.spots levels ps s] ⊢ Fin.append (fun p => (ps p).wkN _) (fun i => .var (i.natAdd n)) ⊣ (text.all s){levels} := by
  have indices := (right.indices s).instLevel (Q := fun _ => True) levels fun _ => trivial
  refine ⟨(indices.substitution params).appendCtxWF good, ?_⟩
  have := SubstEq.liftN indices params
  rw [liftN_append] at this
  rw [Text.all, Ctx.instL_append]; exact this
/-- What is said of the type as a word is said of the type. -/
theorem claims_same (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) : ∃ l, E[Γ] ⊢ text.claims levels ps into s (called text η levels) ≡ text.claims levels ps into s (kind η levels) : .sort l := by
  obtain ⟨good_, fit⟩ := spots_right (s := s) right good params
  exact pi_same good_ (.forallEDF (called_is at_ right fit) .sortDF .sortDF)
/-- What holds in a context and at indices holds in the context with the indices behind. -/
theorem spots_behind {k : Nat} {Δ : Ctx ζ ℓ 0 k} {lead : Subst ζ ℓ t.params k} {xs : Subst ζ ℓ k n} (params : E[Γ] ⊢ lead.comp xs ⊣ text.params{levels}) : E[Γ] ⊢ Fin.append xs is ⊣ Δ ++ text.spots levels lead s ↔ E[Γ] ⊢ xs ⊣ Δ ∧ E[Γ] ⊢ Fin.append (lead.comp xs) is ⊣ (text.all s){levels} := by
  have first : ∀ p, (Ctx.get (p.castAdd (t.indices s)) (Δ ++ text.spots levels lead s)).subst (Fin.append xs is) = (Ctx.get p Δ).subst xs := fun p => by rw [Ctx.get_append, wkN_append]
  have next : ∀ i : Fin (t.indices s), (Ctx.get (i.natAdd k) (Δ ++ text.spots levels lead s)).subst (Fin.append xs is) = text.block.indexType levels s (lead.comp xs) is i := fun i => by
    rw [Ctx.get_subst_append_right]; exact Inductive.indexTele_proj_subst (I := text.block) (ls := levels) s lead xs is i
  constructor
  · intro fit
    refine ⟨fun p => ?_, all_are.mpr ⟨params, fun i => ?_⟩⟩
    · have := fit (p.castAdd _); rwa [first, Fin.append_left] at this
    · have := fit (i.natAdd _); rwa [next, Fin.append_right] at this
  · rintro ⟨early, late⟩ v
    induction v using Fin.addCases with
    | left p => rw [first, Fin.append_left]; exact early p
    | right i => rw [next, Fin.append_right]; exact (all_are.mp late).2 i
/-- What the recursors of these types and their rules share, as one: the parameters, what is to be shown of each type, and what shows it at each case. -/
abbrev Shares (t : Branching) (ζ : Sigs) (ℓ n : Nat) := Subst ζ ℓ (t.params + t.sorts + t.total) n
namespace Shares
def leads (xs : Shares t ζ ℓ n) : Subst ζ ℓ t.params n := fun p => xs ((p.castAdd t.sorts).castAdd t.total)
def goal (xs : Shares t ζ ℓ n) : Fin t.sorts → Expr ζ ℓ n := fun s => xs ((s.natAdd t.params).castAdd t.total)
def shows (xs : Shares t ζ ℓ n) : t.Case → Expr ζ ℓ n := fun case => xs ((t.flat case).natAdd (t.params + t.sorts))
/-- The same, seen from past so many indices and a value. -/
def within (all : Shares t ζ ℓ n) (count : Nat) : Shares t ζ ℓ (n + count + 1) := fun p => ((all p).wkN _).wk
end Shares
/-- The shared, indices and a value, in a row. -/
def row (all : Shares t ζ ℓ n) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Subst ζ ℓ (t.params + t.sorts + t.total + t.indices s + 1) n := Subst.extend (Fin.append all is) of
theorem row_last {all : Shares t ζ ℓ n} : row all is of (Fin.last _) = of := Subst.extend_last _ _
theorem row_early {all : Shares t ζ ℓ n} (v : Fin (t.params + t.sorts + t.total + t.indices s)) : row all is of v.castSucc = Fin.append all is v := Fin.snoc_castSucc (α := fun _ => Expr ζ ℓ n) ..
/-- What is to be shown of each type, over the parameters. -/
def Text.goals (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + t.sorts) :=
  text.params{levels} ++ Ctx.ofTypes fun s => text.claims levels .var into s (called text η levels)
/-- What they are, as binders. -/
def shared (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + t.sorts + t.total) :=
  text.goals η levels into ++ Ctx.ofTypes fun at_ => asked text η levels (fun p : Fin t.params => .var (p.castAdd _)) (fun s => .var (s.natAdd _)) (t.flat.symm at_)
variable {all : Shares t ζ ℓ n}
/-- What fits a context and types over it fits both. -/
theorem fits_types {k m : Nat} {Δ : Ctx ζ ℓ 0 k} {types : Fin m → Expr ζ ℓ k} {xs : Subst ζ ℓ (k + m) n} : E[Γ] ⊢ xs ⊣ Δ ++ Ctx.ofTypes types ↔ E[Γ] ⊢ (fun p => xs (p.castAdd m)) ⊣ Δ ∧ ∀ one, E[Γ] ⊢ xs (one.natAdd k) : (types one).subst fun p => xs (p.castAdd m) := by
  have early : ∀ {e : Expr ζ ℓ k}, (e.wkN m).subst xs = e.subst fun p => xs (p.castAdd m) := fun {e} => by rw [Expr.wkN_eq_subst, Expr.subst_subst]; rfl
  constructor
  · intro fit
    refine ⟨fun p => ?_, fun one => ?_⟩
    · have := fit (p.castAdd m); rwa [Ctx.get_append, early] at this
    · have := fit (one.natAdd k); rwa [Ctx.get_append_ofTypes, early] at this
  · rintro ⟨first, next⟩ v
    induction v using Fin.addCases with
    | left p => rw [Ctx.get_append, early]; exact first p
    | right one => rw [Ctx.get_append_ofTypes, early]; exact next one
theorem goals_fit {xs : Subst ζ ℓ (t.params + t.sorts) n} : E[Γ] ⊢ xs ⊣ text.goals η levels into ↔ E[Γ] ⊢ (fun p => xs (p.castAdd _)) ⊣ text.params{levels} ∧ ∀ s, E[Γ] ⊢ xs (s.natAdd _) : text.claims levels (fun p => xs (p.castAdd _)) into s (called text η levels) := by
  rw [Text.goals, fits_types]
  refine and_congr Iff.rfl (forall_congr' fun s => ?_)
  rw [claims_subst (type := fun {_} => called text η levels) called_subst]; rfl
theorem shared_fits : E[Γ] ⊢ all ⊣ shared text η levels into ↔ E[Γ] ⊢ all.leads ⊣ text.params{levels} ∧ (∀ s, E[Γ] ⊢ all.goal s : text.claims levels all.leads into s (called text η levels)) ∧ ∀ case, E[Γ] ⊢ all.shows case : asked text η levels all.leads all.goal case := by
  rw [shared, fits_types, goals_fit, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun each case => ?_, fun each at_ => ?_⟩)
  · have := each (t.flat case); rw [asked_subst, Equiv.symm_apply_apply] at this; exact this
  · rw [asked_subst]; have := each (t.flat.symm at_); rw [Shares.shows, Equiv.apply_symm_apply] at this; exact this
theorem shared_takes (at_ : (E.get η).block = text.block) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : Takes E Γ text η levels all.leads into all.goal all.shows := by
  obtain ⟨params, what, minors⟩ := shared_fits.mp fit
  exact ⟨allowed, params, fun s => .defeqDF (claims_same at_ right good params).choose_spec (what s), minors⟩
theorem shared_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[shared text η levels into] ⊢ ok := by
  have params := params_right (levels := levels) right
  have good : E[text.goals η levels into] ⊢ ok := TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun s => ⟨_, trivial, (claims_same (η := η) (into := into) at_ right params (var_fits params)).choose_spec.left⟩) params
  obtain ⟨first, what⟩ := goals_fit.mp (var_fits good)
  refine TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun at_' => ?_) good
  obtain ⟨u, lies⟩ := asked_right (motive := fun s => .var (s.natAdd _)) at_ sane right good first (into := into) (fun s => .defeqDF (claims_same at_ right good first).choose_spec (what s)) (t.flat.symm at_')
  exact ⟨u, trivial, lies⟩
/-- What the recursor of a type takes: the shared, its indices and a value there. -/
def taking (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (s : Fin t.sorts) : Ctx ζ ℓ 0 (t.params + t.sorts + t.total + t.indices s + 1) :=
  (shared text η levels into ++ text.spots levels (Shares.leads (t := t) .var) s).snoc (called text η levels (fun p => (Shares.leads (t := t) .var p).wkN _) s fun i => .var (i.natAdd _))
/-- The recursor of a type: a value of it taken apart. -/
def recursor (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (s : Fin t.sorts) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Shares.within (t := t) .var (t.indices s)
  (taking text η levels into s).lam (taken text η levels all.leads into all.goal all.shows s (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)))
def recursor_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (s : Fin t.sorts) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Shares.within (t := t) .var (t.indices s)
  (taking text η levels into s).pi (.app ((all.goal s).apps fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)))
variable {all : Shares t ζ ℓ n}
/-- What it takes fits place by place. -/
theorem taking_fits (at_ : (E.get η).block = text.block) (right : text.Right E) : E[Γ] ⊢ row all is of ⊣ taking text η levels into s ↔ E[Γ] ⊢ all ⊣ shared text η levels into ∧ E[Γ] ⊢ Fin.append all.leads is ⊣ (text.all s){levels} ∧ E[Γ] ⊢ of : kind η levels all.leads s is := by
  have value : (called text η levels (fun p => (Shares.leads (t := t) (.var : Shares t ζ ℓ _) p).wkN _) s fun i => .var (i.natAdd _)).subst (Fin.append all is) = called text η levels all.leads s is := by
    rw [called_subst]; exact congrArg₂ (called text η levels · s ·) (funext fun p => wkN_append) (funext fun i => Fin.append_right _ _ i)
  rw [taking, fits_more, show Fin.init (row all is of) = Fin.append all is from funext row_early, show (row all is of) (Fin.last _) = of from row_last, value]
  constructor
  · rintro ⟨early, last⟩
    have shared_ : E[Γ] ⊢ all ⊣ shared text η levels into := fun p => by
      have := early (p.castAdd _); rwa [Ctx.get_append, wkN_append, Fin.append_left] at this
    obtain ⟨_, spots⟩ := (spots_behind (lead := Shares.leads (t := t) .var) (shared_fits.mp shared_).1).mp early
    exact ⟨shared_, spots, .defeqDF (called_is at_ right spots) last⟩
  · rintro ⟨shared_, spots, last⟩
    exact ⟨(spots_behind (lead := Shares.leads (t := t) .var) (shared_fits.mp shared_).1).mpr ⟨shared_, spots⟩, .defeqDF (called_is at_ right spots).symm last⟩
theorem taking_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[taking text η levels into s] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  obtain ⟨good_, fit⟩ := spots_right (s := s) right good (shared_fits.mp (var_fits good)).1
  exact good_.snoc ⟨_, (called_is at_ right fit).left⟩
theorem recursor_body (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) :
    E[taking text η levels into s] ⊢ taken text η levels (Shares.within (t := t) .var (t.indices s)).leads into (Shares.within (t := t) .var (t.indices s)).goal (Shares.within (t := t) .var (t.indices s)).shows s (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) :
      .app (((Shares.within (t := t) .var (t.indices s)).goal s).apps fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) := by
  have good := taking_right (s := s) (levels := levels) (into := into) at_ sane right
  have fit := var_fits good
  have vars : (Expr.var : Subst ζ ℓ (t.params + t.sorts + t.total + t.indices s + 1) _) = row (Shares.within (t := t) .var (t.indices s)) (s := s) (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) := funext fun v => by
    induction v using Fin.lastCases with
    | last => exact (row_last (all := Shares.within (t := t) .var (t.indices s))).symm
    | cast v =>
      refine Eq.trans ?_ (row_early _).symm
      induction v using Fin.addCases with
      | left p => rw [Fin.append_left]; exact ((congrArg Expr.wk (Expr.var_wkN _ _)).trans Chain.var_wk).symm
      | right i => rw [Fin.append_right]
  rw [vars] at fit
  obtain ⟨shared_, spots, last⟩ := (taking_fits at_ right).mp fit
  exact taken_same at_ sane right good (shared_takes at_ right good allowed shared_) spots last
theorem recursor_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) : E[.nil] ⊢ recursor text η levels into s : recursor_type text η levels into s :=
  closed_typed (taking_right at_ sane right) (recursor_body at_ sane right allowed)
/-- The recursor given the shared, indices and a value there. -/
def again (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := (recursor text η levels into s).wkClosed.apps (row all is of)
theorem again_subst : (again text η levels into all s is of).subst σ = again text η levels into (all.comp σ) s (is.comp σ) (of.subst σ) := by
  rw [again, Expr.subst_apps, Expr.wkClosed_subst, again]
  refine congrArg _ (funext fun v => ?_)
  induction v using Fin.lastCases with
  | last => exact (congrArg (Expr.subst σ) row_last).trans row_last.symm
  | cast v => exact (congrArg (Expr.subst σ) (row_early _)).trans ((congrFun (Subst.append_comp ..) v).trans (row_early _).symm)
/-- The value comes last. -/
theorem again_is : again text η levels into all s is of = ((recursor text η levels into s).wkClosed.apps (Fin.append all is)).app of := by
  rw [again, Expr.apps_last, row_last]; exact congrArg (fun xs => Expr.app (Expr.apps _ xs) _) (funext row_early)
/-- Whatever of such a type is given to the recursor is taken apart. -/
theorem recursor_applied (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (spots : E[Γ] ⊢ Fin.append all.leads is ⊣ (text.all s){levels}) (of_ : E[Γ] ⊢ of : kind η levels all.leads s is) :
    E[Γ] ⊢ again text η levels into all s is of ≡ taken text η levels all.leads into all.goal all.shows s is of : .app ((all.goal s).apps is) of := by
  have first := closed_applied (taking_right at_ sane right) (recursor_body (levels := levels) at_ sane right allowed) ((taking_fits at_ right).mpr ⟨fit, spots, of_⟩)
  have within_ : (Shares.within (t := t) (.var : Shares t ζ ℓ _) (t.indices s)).comp (row all is of) = all := funext fun p => by
    change (((Expr.var p : Expr ζ ℓ _).wkN _).wk).subst _ = _
    rw [row, Expr.wk_subst_extend, wkN_append]; rfl
  have is_ : Subst.comp (fun i : Fin (t.indices s) => (.var (i.natAdd (t.params + t.sorts + t.total)).castSucc : Expr ζ ℓ _)) (row all is of) = is := funext fun i => (row_early _).trans (Fin.append_right _ _ i)
  refine (congrArg₂ (Defeq E Γ _) ?_ ?_).mp first
  · rw [taken_subst]
    congr 1
    · exact funext fun p => congrFun within_ _
    · exact funext fun s => congrFun within_ _
    · exact funext fun case => congrFun within_ _
    · exact row_last
  · rw [Expr.subst, Expr.subst_apps]
    exact congrArg₂ Expr.app (congrArg₂ Expr.apps (congrFun within_ _) is_) row_last

/-! ### What the recursor computes to, as a function of the shared and of what the case holds -/

/-- What shows it at the case, given all the case holds and the recursor at each of its own values, for all that is a function of. -/
def fed (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  ((all.shows case).apps held).apps fun own => (text.arms levels all.leads (others held) own).lam (again text η levels into (fun p => (all p).wkN _) (t.of case own) (text.aims levels all.leads (others held) own) (reached (held (at_own own)) _))
theorem fed_subst : (fed text η levels into all case held).subst σ = fed text η levels into (all.comp σ) case fun place => (held place).subst σ := by
  rw [fed, Expr.subst_apps, Expr.subst_apps, fed]; congr 1; funext own; rw [Ctx.lam_subst, arms_subst, again_subst, aims_subst, reached_subst, show Subst.comp (fun p => (all p).wkN _) (σ.liftN _) = fun p => ((all.comp σ) p).wkN _ from funext fun p => away]; rfl
/-- What the rule at a case is in: the shared, and what the case holds. -/
def beside (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : t.Case) : Ctx ζ ℓ 0 (t.params + t.sorts + t.total + t.size case) := shared text η levels into ++ text.held_at η levels case (Shares.leads (t := t) .var)
/-- What the recursor computes to at a case. -/
def rule (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : t.Case) : Expr ζ ℓ 0 :=
  (beside text η levels into case).lam (fed text η levels into (fun p => .var (p.castAdd _)) case fun place => .var (place.natAdd _))
theorem beside_fits : E[Γ] ⊢ Fin.append all held ⊣ beside text η levels into case ↔ E[Γ] ⊢ all ⊣ shared text η levels into ∧ Fits E Γ text (calls text η levels) levels all.leads case held held := entries_fit (lead := Shares.leads (t := t) .var)
theorem beside_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[beside text η levels into case] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  exact held_at_right at_ right good (shared_fits.mp (var_fits good)).1
/-- A value taken apart at a case is what shows it there, given the recursor at each value of the type itself. -/
theorem fed_again (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kinds η levels) levels all.leads case held held) :
    E[Γ] ⊢ taken text η levels all.leads into all.goal all.shows case.1 (text.targets levels all.leads case (others held)) (made η levels all.leads case held) ≡ fed text η levels into all case held : text.due levels all.leads all.goal case held (made η levels all.leads case held) := by
  have takes := shared_takes at_ right good allowed fit
  have first := taken_computes at_ sane right good takes fits
  have next := asked_given (takes.shows case) (fits.called at_ right good takes.params) fun own => by
    obtain ⟨far, spots⟩ := aims_fit right good takes.params own fun before _ => fits.others before
    have inner := (TeleWF.of_append far.teleWF).2
    rw [Tele.nil_append] at inner
    exact (Ctx.lam_congr inner (recursor_applied (all := fun p => (all p).wkN _) at_ sane right allowed (fits_wkN fit) spots (reached_same far (fits.owns own)))).symm
  exact first.trans ((next.left.uniqTy sane good first.right).conv next)
/-- A rule given these is that. -/
theorem rule_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kinds η levels) levels all.leads case held held) :
    ∃ A, E[Γ] ⊢ (rule text η levels into case).wkClosed.apps (Fin.append all held) ≡ fed text η levels into all case held : A := by
  have good_ := beside_right (levels := levels) (into := into) (case := case) at_ sane right
  have fit_ := fits_vars good_
  obtain ⟨early, late⟩ := beside_fits.mp fit_
  have inner := (fed_again at_ sane right good_ allowed early (late.kind at_ right good_ (shared_fits.mp early).1)).right
  have := closed_applied good_ inner (beside_fits.mpr ⟨fit, fits.called at_ right good (shared_fits.mp fit).1⟩)
  rw [fed_subst] at this
  have lead : Subst.comp (fun p : Fin (t.params + t.sorts + t.total) => (.var (p.castAdd (t.size case)) : Expr ζ ℓ _)) (Fin.append all held) = all := funext fun p => Fin.append_left _ _ p
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd (t.params + t.sorts + t.total)) : Expr ζ ℓ _).subst (Fin.append all held)) = held := funext fun p => Fin.append_right _ _ p
  rw [lead, rest] at this
  exact ⟨_, this⟩
/-- The recursor computes at each case as its rule does, both given the shared and all the case holds. -/
theorem recursor_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) {is : Subst ζ ℓ (t.indices case.1) n} (fits : Fits E Γ text (kinds η levels) levels all.leads case held held)
    (spots : E[Γ] ⊢ Fin.append all.leads is ≡ Fin.append all.leads (text.targets levels all.leads case (others held)) ⊣ (text.all case.1){levels}) (major : E[Γ] ⊢ of ≡ made η levels all.leads case held : kind η levels all.leads case.1 is) :
    ∃ A, E[Γ] ⊢ again text η levels into all case.1 is of ≡ (rule text η levels into case).wkClosed.apps (Fin.append all held) : A := by
  have one := recursor_applied at_ sane right allowed fit (fun v => (spots v).left) major.left
  have two := taken_same at_ sane right good (shared_takes at_ right good allowed fit) spots major
  have three := fed_again at_ sane right good allowed fit fits
  obtain ⟨_, four⟩ := rule_is at_ sane right good allowed fit fits
  have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
  exact ⟨_, join one (join two (join three four.symm))⟩

/-! ### Its words given lists, as terms are -/

theorem kind_never (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ kind η levels ps s is ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, kind, IndArgs.ind, eval_eq E Γ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e
theorem called_never (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ Fin.append ps is ⊣ (text.all s){levels}) (domain body) : ¬ E[Γ] ⊢ called text η levels ps s is ≡ .forallE domain body typ := fun same =>
  kind_never sane good ((TypeEq.ofDefEq (called_is at_ right fit).symm).trans same)
theorem listed_append {one other : List (Expr ζ ℓ n)} {count more : Nat} (long : one.length = count) : (listed (one ++ other) : Subst ζ ℓ (count + more) n) = Fin.append (listed one) (listed other) := funext fun place => by
  subst long
  induction place using Fin.addCases with
  | left place => rw [Fin.append_left]; exact congrArg (·.getD .prop) (List.getElem?_append_left place.isLt)
  | right place => rw [Fin.append_right]; exact congrArg (·.getD .prop) ((List.getElem?_append_right (Nat.le_add_right _ _)).trans (congrArg (other[·]?) (Nat.add_sub_cancel_left _ _)))
/-- The parameters and what a case holds, in a list. -/
def list_leads (case : t.Case) (arguments : List (Expr ζ ℓ n)) : Subst ζ ℓ t.params n := fun p => (listed (count := t.params + t.size case) arguments) (p.castAdd _)
def list_held (case : t.Case) (arguments : List (Expr ζ ℓ n)) : Fin (t.size case) → Expr ζ ℓ n := fun place => (listed (count := t.params + t.size case) arguments) (place.natAdd _)
/-- A case given what makes no function of it is given all its parameters and all it holds, and these fit. -/
theorem case_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (never : ∀ domain body, ¬ E[Γ] ⊢ A ≡ .forallE domain body typ) (typed : E[Γ] ⊢ (case_word text η levels case).wkClosed.appList arguments : A) :
    arguments.length = t.params + t.size case ∧ (case_word text η levels case).wkClosed.appList arguments = cased text η levels (list_leads case arguments) case (list_held case arguments) ∧
      E[Γ] ⊢ list_leads case arguments ⊣ text.params{levels} ∧ Fits E Γ text (kinds η levels) levels (list_leads case arguments) case (list_held case arguments) (list_held case arguments) := by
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
  exact ⟨all, is.trans (congrArg _ (split _)), params, fits.kind at_ right good params⟩
/-- The recursor given a case computes as its rule does, given the shared and what the case holds. The levels and parameters the case is given are those the recursor is, and the indices those of the case. -/
theorem recursor_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) {others_ : Fin t.levels → Metalean.Level ℓ} {before spots parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = t.params + t.sorts + t.total) (indices_ : spots.length = t.indices case.1) (count : fields.length = t.size case)
    (typed : E[Γ] ⊢ (recursor text η levels into case.1).wkClosed.appList (before ++ spots ++ [(case_word text η others_ case).wkClosed.appList (parameters ++ fields)]) : A) :
    E[Γ] ⊢ (recursor text η levels into case.1).wkClosed.appList (before ++ spots ++ [(case_word text η others_ case).wkClosed.appList (parameters ++ fields)]) ≡ (rule text η levels into case).wkClosed.appList (before ++ fields) : A := by
  let all : Shares t ζ ℓ n := listed before
  let is : Subst ζ ℓ (t.indices case.1) n := listed spots
  have in_row : ∀ of, (recursor text η levels into case.1).wkClosed.appList (before ++ spots ++ [of]) = again text η levels into all case.1 is of := fun of => by
    rw [listed_fits (count := t.params + t.sorts + t.total + t.indices case.1 + 1) (by simp; omega), again]
    refine congrArg _ (funext fun v => ?_)
    induction v using Fin.lastCases with
    | last =>
      refine Eq.trans ?_ row_last.symm
      change (before ++ spots ++ [of])[t.params + t.sorts + t.total + t.indices case.1]?.getD .prop = of
      rw [List.getElem?_append_right (by simp; omega), show t.params + t.sorts + t.total + t.indices case.1 - (before ++ spots).length = 0 by simp; omega]; rfl
    | cast v =>
      refine Eq.trans ?_ (row_early v).symm
      change (before ++ spots ++ [of])[v.val]?.getD .prop = _
      rw [List.getElem?_append_left (by simp; omega)]
      exact congrFun (listed_append (more := t.indices case.1) long) v
  rw [in_row] at typed ⊢
  have function_ := closed_anywhere (Γ := Γ) (recursor_typed (s := case.1) (η := η) (levels := levels) at_ sane right allowed)
  obtain ⟨fit, _⟩ := closed_inverted sane good function_ typed
  obtain ⟨shared_, spots_, major⟩ := (taking_fits at_ right).mp fit
  have leads := (shared_fits.mp shared_).1
  obtain ⟨all_long, major_is, params, fits⟩ := case_given (levels := others_) at_ sane right good (fun _ _ => kind_never sane good) major
  have params_long : parameters.length = t.params := by rw [List.length_append] at all_long; omega
  revert major_is params fits
  have held_is : list_held case (parameters ++ fields) = fun place : Fin (t.size case) => (before ++ fields)[t.params + t.sorts + t.total + place.val]?.getD .prop := funext fun place => by
    change (parameters ++ fields)[t.params + place.val]?.getD .prop = _
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), long, params_long, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  generalize list_held case (parameters ++ fields) = held at held_is
  generalize list_leads case (parameters ++ fields) = ps
  intro major_is params fits
  rw [major_is] at major typed ⊢
  have cased_ := cased_is at_ sane right good params fits
  obtain ⟨levels_, same, _⟩ := (cased_.left.uniqTy sane good major).ind_inj sane good
  have levels_ : others_ = levels := levels_
  subst levels_
  have params_ := (params_are at_).mp same
  have both := made_same at_ sane good params_ fits
  have fits' : Fits E Γ text (kinds η others_) others_ all.leads case held held := (made_inverted at_ sane good both.right).2
  have moved := (cased_.left.uniqTy sane good major).conv (cased_.trans both)
  -- so its indices are those the recursor is given
  obtain ⟨_, _, _, spots_same⟩ := (moved.right.uniqTy sane good (made_same at_ sane good leads fits')).ind_inj sane good
  have indices_same : E[Γ] ⊢ Fin.append all.leads is ≡ Fin.append all.leads (text.targets others_ all.leads case (Branching.others held)) ⊣ (text.all case.1){others_} := all_are.mpr ⟨leads, by
    rw [show (args η others_ all.leads : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at spots_same; exact spots_same⟩
  have ruled : (rule text η others_ into case).wkClosed.appList (before ++ fields) = (rule text η others_ into case).wkClosed.apps (Fin.append all held) := by
    rw [listed_fits (count := t.params + t.sorts + t.total + t.size case) (by rw [List.length_append]; omega), listed_append long]
    refine congrArg (fun held => Expr.apps _ (Fin.append all held)) (funext fun place => ?_)
    rw [held_is]; change _ = (before ++ fields)[_]?.getD Expr.prop
    rw [List.getElem?_append_right (by omega), long, Nat.add_sub_cancel_left]; rfl
  obtain ⟨_, computes⟩ := recursor_computes at_ sane right good allowed shared_ fits' indices_same moved
  rw [ruled]
  exact (computes.left.uniqTy sane good typed).conv computes
#print axioms recursor_given

/-! ### A type of one case, and what is taken of a value of it -/

theorem projectible {case : t.Case} (single : t.single case.1 = true) : Projectible t.sig case.1 case.2 :=
  have alone := of_decide_eq_true single
  { ctor_unique := fun d => Fin.ext (by have := alone.1; have := d.isLt; have := case.2.isLt; simp only at *; omega)
    no_indices := by change IsEmpty (Fin (t.indices case.1)); rw [alone.2.2]; exact Fin.isEmpty
    enabled := by simpa using single }
/-- Where a type has no indices, those are what they may. -/
theorem no_spots (single : t.single s = true) : is = is' := funext fun i => absurd i.isLt (by have := (of_decide_eq_true single).2.2; omega)
/-- Which field MetaLean takes for what stands at a place: those of other types come first. -/
def taken_at (case : t.Case) (place : Fin (t.size case)) : Nat := match t.turn case place with
  | .inl field => field
  | .inr own => t.fields case + own
/-- What a value of a type of one case holds, each taken of it. -/
def parts (case : t.Case) (of : Expr ζ ℓ n) : Fin (t.size case) → Expr ζ ℓ n := fun place => .proj (taken_at case place) of
theorem parts_field (field : Fin (t.fields case)) : parts case of (at_field field) = .proj field of := by
  rw [parts, taken_at, show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem parts_own (own : Fin (t.holds case)) : parts case of (at_own own) = .proj (t.fields case + own) of := by
  rw [parts, taken_at, show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
theorem parts_others : others (parts case of) = fun before : Fin (t.fields case) => .proj before of := funext parts_field
/-- What is taken of equal values is equal, and fits the case. -/
theorem parts_fit (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (single : t.single case.1 = true) {is : Subst ζ ℓ (t.indices case.1) n} {of of' : Expr ζ ℓ n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (same : E[Γ] ⊢ of ≡ of' : kind η levels ps case.1 is) :
    Fits E Γ text (kinds η levels) levels ps case (parts case of) (parts case of') := by
  have same : E[Γ] ⊢ of ≡ of' : (args η levels ps).ind case.1 (projectible single).indices := by rw [show (projectible single).indices = is from no_spots single]; exact same
  have args_ := args_same (η := η) at_ params
  refine ⟨fun field => ?_, fun own => ?_⟩ <;> rw [parts_others]
  · rw [parts_field, parts_field, ← lies_is at_]; exact (projectible single).projTerm_congr sane field args_ same
  · rw [parts_own, parts_own, ← owned_is at_]; exact (projectible single).projPositive_congr sane (.id good) own args_ same
/-- What is taken of a case is what it was given there. -/
theorem parts_compute (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (single : t.single case.1 = true) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kinds η levels) levels ps case held held) (place : Fin (t.size case)) :
    ∃ T, E[Γ] ⊢ parts case (made η levels ps case held) place ≡ held place : T := by
  have whole := fun field => (projectible single).projection_ctor sane (.id good) field (a := args η levels ps) (fs := others held) (xs := owns held) (args_same (η := η) at_ params).params (fun i => i.elim0) (fun f => (lies_is (η := η) at_ _ f).symm ▸ fits.others f) fun own => (owned_is (η := η) (own := own) at_).symm ▸ fits.owns own
  refine places (motive := fun place => ∃ T, E[Γ] ⊢ parts case (made η levels ps case held) place ≡ held place : T) (fun field => ?_) (fun own => ?_) place
  · rw [parts_field]; exact ⟨_, whole (.inl field)⟩
  · rw [parts_own]; exact ⟨_, whole (.inr own)⟩
/-- A value of a type of one case that holds none of these types is the case, given what is taken of it. -/
theorem eta_cased (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (right : text.Right E) (lone : t.lone = true) (case : t.Case) {is : Subst ζ ℓ (t.indices case.1) n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind η levels ps case.1 is) :
    E[Γ] ⊢ of ≡ cased text η levels ps case (parts case of) : kind η levels ps case.1 is := by
  have single := Text.lone_single lone case.1
  have h : IsStructure t.sig case.1 case.2 := { projectible single with no_recursive := fun j => (Text.lone_empty lone case).elim j, eta := by simpa using lone }
  have fits := parts_fit at_ sane good single params of_
  have made_ := made_same at_ sane good params fits
  have rebuilt : h.rebuildTerm (args η levels ps) of = made η levels ps case (parts case of) := by
    rw [made, parts_others]; exact congrArg (IndArgs.ctor (args η levels ps) case.1 case.2 _) (funext fun i => (Text.lone_empty lone case).elim i)
  have spots : h.indices = is := no_spots single
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels ps) (is := h.indices) h ((args_same (η := η) at_ params).params) (fun i => i.elim0) (by rw [spots]; exact of_) (by rw [rebuilt, spots, show is = text.targets levels ps case (others (parts case of)) from no_spots single]; exact made_)
  rw [rebuilt, spots] at this
  have cased_ := cased_is at_ sane right good params fits
  rw [show text.targets levels ps case (others (parts case of)) = is from no_spots single] at cased_
  exact this.symm.trans cased_.symm
end Branching
end Language.Kernel
