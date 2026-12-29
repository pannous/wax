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

/-! ### What it says, given parameters and what a case holds -/

variable {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat}
variable {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : t.Case} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n}
/-- What a case is given: values of other types, and of the type itself, each from its place. -/
def others {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) : Subst ζ ℓ (t.fields case) n := fun field => held (at_field field)
def owns {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) : Fin (t.holds case) → Expr ζ ℓ n := fun own => held (at_own own)
/-- Parameters and indices fit where each of both does. -/
theorem all_are : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels} ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ ∀ i, E[Γ] ⊢ is i ≡ is' i : text.block.indexType levels s ps is i :=
  (@Inductive.forall_argSubst ζ _ _ t.sig s text.block levels ps ps' is is' (Defeq E Γ)).trans (and_congr (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm Iff.rfl)
/-- The type a field has, given the parameters and the values of other types before it. -/
def Text.lies (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (field : Fin (t.fields case)) : Expr ζ ℓ n :=
  ((text.field case field){levels}).subst (given ps xs field.isLt.le)
/-- What a value of the type itself is a function of, given these, and the indices it lies at, over all that; and those the case lies at, given all it holds of other types. -/
def Text.arms (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Ctx ζ ℓ n (n + t.arms case own) := Ctx.substN (given ps xs (t.ahead_low case own)) _ (text.reach case own _ (Nat.le_refl _)){levels}
def Text.aims (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Subst ζ ℓ (t.indices (t.of case own)) (n + t.arms case own) := fun i => ((text.aim case own i){levels}).subst ((given ps xs (t.ahead_low case own)).liftN _)
def Text.targets (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (xs : Subst ζ ℓ (t.fields case) n) : Subst ζ ℓ (t.indices case.1) n := fun i => ((text.target case i){levels}).subst (Fin.append ps xs)
/-- These types at parameters and indices, wherever those are. -/
abbrev Kinds (t : Branching) (ζ : Sigs) (ℓ : Nat) := (n : Nat) → Subst ζ ℓ t.params n → (s : Fin t.sorts) → Subst ζ ℓ (t.indices s) n → Expr ζ ℓ n
/-- The type of a value of the type itself: a function of what it takes, to that type at the indices of each. -/
def Text.branch (text : t.Text ζ) (type : t.Kinds ζ ℓ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (own : Fin (t.holds case)) : Expr ζ ℓ n :=
  (text.arms levels ps xs own).pi (type _ (fun p => (ps p).wkN _) (t.of case own) (text.aims levels ps xs own))
/-- Two that a case may be given are the same, place by place, those of the type itself at this type and the indices of each. -/
structure Fits (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (type : t.Kinds ζ ℓ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held held' : Fin (t.size case) → Expr ζ ℓ n) : Prop where
  others : ∀ field : Fin (t.fields case), E[Γ] ⊢ held (at_field field) ≡ held' (at_field field) : text.lies levels ps (Branching.others held) field
  owns : ∀ own : Fin (t.holds case), E[Γ] ⊢ held (at_own own) ≡ held' (at_own own) : text.branch type levels ps (Branching.others held) own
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
end Branching
end Language.Kernel
