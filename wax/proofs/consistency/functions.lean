/- Fields of MetaLean's types with cases that hold a function giving a value of these types: what such a field is, what is shown of it, and what the recursor makes of it, each said of all it takes at once. -/
import applied
import Metalean.Strengthening.Basic
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ ℓ' n m : Nat}
/-- The shape of a function of so many values that gives this. -/
def shape_after {α : IndArity} : Nat → FieldSig α → FieldSig α
  | 0, d => d
  | count + 1, d => shape_after count (.pi d)
/-- A field that is a function of these values, each type over those before, and gives this. -/
def field_after {α : IndArity} {d : FieldSig α} : (count : Nat) → ((place : Fin count) → Expr ζ ℓ (n + place)) → (Fin count → Metalean.Level ℓ) → PosField ζ ℓ (n + count) d → PosField ζ ℓ n (shape_after count d)
  | 0, _, _, field => field
  | count + 1, types, ranks, field => field_after count (fun place => types place.castSucc) (fun place => ranks place.castSucc) (.pi (types (Fin.last _)) (ranks (Fin.last _)) field)
/-- What is chosen for such a field. -/
def choice_after {α : IndArity} {d : FieldSig α} : (count : Nat) → FieldElim ζ ℓ (n + count) d → FieldElim ζ ℓ n (shape_after count d)
  | 0, choice => choice
  | count + 1, choice => choice_after count (.pi choice)
theorem choice_after_subst {α : IndArity} {d : FieldSig α} {count : Nat} {choice : FieldElim ζ ℓ (n + count) d} {σ : Subst ζ ℓ n m} : (choice_after count choice).subst σ = choice_after count (choice.subst (σ.liftN count)) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
theorem choice_after_instL {α : IndArity} {d : FieldSig α} {count : Nat} {choice : FieldElim ζ ℓ (n + count) d} {put_ : Param ℓ → Metalean.Level ℓ'} : (choice_after count choice).instL put_ = choice_after count (choice.instL put_) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
theorem choice_after_map {α : IndArity} {d : FieldSig α} {count : Nat} {choice : FieldElim ζ ℓ (n + count) d} {within : ζ ≤ ζ'} : (choice_after count choice).map within = choice_after count (choice.map within) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
/-- What is shown of such a function: for all it takes, what is shown of what it gives. -/
def lifting_after : (count : Nat) → ((place : Fin count) → Expr ζ ℓ (n + place)) → (Fin count → Metalean.Level ℓ) → Lifting ζ ℓ (n + count) → Lifting ζ ℓ n
  | 0, _, _, lifting => lifting
  | count + 1, types, ranks, lifting => lifting_after count (fun place => types place.castSucc) (fun place => ranks place.castSucc) (.pi (types (Fin.last _)) (ranks (Fin.last _)) lifting)
/-- A level under all these. -/
def rank_after : (count : Nat) → (Fin count → Metalean.Level ℓ) → Metalean.Level ℓ → Metalean.Level ℓ
  | 0, _, level => level
  | count + 1, ranks, level => rank_after count (fun place => ranks place.castSucc) (.imax (ranks (Fin.last _)) level)
/-- A function given all it takes, where these stand last. -/
abbrev reached (f : Expr ζ ℓ n) (count : Nat) : Expr ζ ℓ (n + count) := (f.wkN count).apps fun place : Fin count => .var (place.natAdd n)
section
variable {ι : IndSig} {d : FieldSig ι.toIndArity} {count : Nat} {types : (place : Fin count) → Expr ζ ℓ (n + place)} {ranks : Fin count → Metalean.Level ℓ}
theorem field_after_subst {field : PosField ζ ℓ (n + count) d} {σ : Subst ζ ℓ n m} : (field_after count types ranks field).subst σ = field_after count (fun place => (types place).subst (σ.liftN place)) ranks (field.subst (σ.liftN count)) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
theorem field_after_instL {field : PosField ζ ℓ (n + count) d} {put_ : Param ℓ → Metalean.Level ℓ'} : (field_after count types ranks field){put_} = field_after count (fun place => (types place){put_}) (fun place => (ranks place){put_}) (field{put_}) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
theorem field_after_map {field : PosField ζ ℓ (n + count) d} {within : ζ ≤ ζ'} : (field_after count types ranks field).map within = field_after count (fun place => (types place).map within) ranks (field.map within) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
theorem field_after_type {field : PosField ζ ℓ (n + count) d} {a : IndArgs ζ ℓ n ι} : (field_after count types ranks field).type a = (Ctx.ofEntries types).pi (field.type (a.subst (Subst.wkN count))) := by
  induction count generalizing d with
  | zero => exact congrArg field.type (IndArgs.subst_id a).symm
  | succ count ih =>
    refine ih.trans (congrArg (Ctx.pi · _) (congrArg (Expr.forallE _) (congrArg field.type ?_)))
    exact IndArgs.subst_subst ..
theorem field_after_level {E : Env ζ} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Metalean.Level ℓ} {field : PosField ζ ℓ (n + count) d} : (field_after count types ranks field).level E I ls = rank_after count ranks (field.level E I ls) := by
  induction count generalizing d with
  | zero => rfl
  | succ count ih => exact ih
theorem rank_after_low {level most : Metalean.Level ℓ} (each : ∀ place, .imax (ranks place) most ≤ most) (low : level ≤ most) : rank_after count ranks level ≤ most := by
  induction count generalizing level with
  | zero => exact low
  | succ count ih =>
    refine ih (fun place => each place.castSucc) (le_trans (fun ν => ?_) (each (Fin.last _)))
    have := low ν
    simp only [Metalean.Level.eval_imax] at this ⊢
    unfold Nat.imax; split <;> split <;> first | omega | exact max_le_max le_rfl this
theorem rank_after_high {level : Metalean.Level ℓ} {ν : Param ℓ → Nat} (some_ : level.eval ν ≠ 0) : level.eval ν ≤ (rank_after count ranks level).eval ν ∧ ∀ place, (ranks place).eval ν ≤ (rank_after count ranks level).eval ν := by
  induction count generalizing level with
  | zero => exact ⟨Nat.le_refl _, fun place => place.elim0⟩
  | succ count ih =>
    have is : (Metalean.Level.imax (ranks (Fin.last _)) level).eval ν = max ((ranks (Fin.last _)).eval ν) (level.eval ν) := by
      simp only [Metalean.Level.eval_imax]; unfold Nat.imax; exact ite_eq_right some_
    obtain ⟨low, each⟩ := ih (ranks := fun place => ranks place.castSucc) (level := .imax (ranks (Fin.last _)) level) (by rw [is]; omega)
    rw [is] at low
    exact ⟨le_trans (le_max_right _ _) low, Fin.lastCases (le_trans (le_max_left _ _) low) each⟩
/-- And where the whole lies no higher than what it gives, neither does any part. -/
theorem rank_after_each {level : Metalean.Level ℓ} (low : rank_after count ranks level ≤ level) (place : Fin count) : .imax (ranks place) level ≤ level := fun ν => by
  simp only [Metalean.Level.eval_imax]; unfold Nat.imax
  split
  · exact Nat.zero_le _
  · next some_ => exact max_le (le_trans ((rank_after_high some_).2 place) (low ν)) (Nat.le_refl _)
theorem interpret_after {E : Env ζ} {F : Eliminator ζ ℓ n ι} {field : PosField ζ ℓ (n + count) d} {choice : FieldElim ζ ℓ (n + count) d} : (field_after count types ranks field).interpret E F (choice_after count choice) = lifting_after count types ranks (field.interpret E (F.subst (Subst.wkN count)) choice) := by
  induction count generalizing d with
  | zero => exact congrArg (field.interpret E · choice) (Eliminator.subst_id F).symm
  | succ count ih =>
    refine ih.trans (congrArg (lifting_after count _ _) ?_)
    rw [PosField.interpret, Eliminator.subst_subst]; rfl
/-- Choices that are made alike where all is given that such a function takes are alike for it. -/
theorem choice_after_same {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {F F' : Eliminator ζ ℓ n ι} {field field' : PosField ζ ℓ (n + count) d} {choice choice' : FieldElim ζ ℓ (n + count) d} {types' : (place : Fin count) → Expr ζ ℓ (n + place)}
    (same : E[Γ ++ Ctx.ofEntries types] ⊢ [F.subst (Subst.wkN count); field] choice ≡ [F'.subst (Subst.wkN count); field'] choice') :
    E[Γ] ⊢ [F; field_after count types ranks field] choice_after count choice ≡ [F'; field_after count types' ranks field'] choice_after count choice' := by
  induction count generalizing d with
  | zero => rwa [show F.subst (Subst.wkN 0) = F from Eliminator.subst_id F, show F'.subst (Subst.wkN 0) = F' from Eliminator.subst_id F'] at same
  | succ count ih =>
    refine ih (.pi ?_)
    rw [Eliminator.subst_subst, Eliminator.subst_subst]; exact same
end
variable {count : Nat} {types : (place : Fin count) → Expr ζ ℓ (n + place)} {ranks : Fin count → Metalean.Level ℓ} {lifting : Lifting ζ ℓ (n + count)}
theorem lifting_after_type : (lifting_after count types ranks lifting).type = (Ctx.ofEntries types).pi lifting.type := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih
theorem lifting_after_subst {σ : Subst ζ ℓ n m} : (lifting_after count types ranks lifting).subst σ = lifting_after count (fun place => (types place).subst (σ.liftN place)) ranks (lifting.subst (σ.liftN count)) := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih.trans (congrArg (lifting_after count _ _) (Lifting.pi_subst ..))
theorem lifting_after_instL {put_ : Param ℓ → Metalean.Level ℓ'} : (lifting_after count types ranks lifting){put_} = lifting_after count (fun place => (types place){put_}) (fun place => (ranks place){put_}) (lifting{put_}) := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih.trans (congrArg (lifting_after count _ _) (Lifting.pi_instL ..))
theorem lifting_after_map {within : ζ ≤ ζ'} : (lifting_after count types ranks lifting).map within = lifting_after count (fun place => (types place).map within) ranks (lifting.map within) := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih.trans (congrArg (lifting_after count _ _) (Lifting.pi_map ..))
/-- What is shown of one function is what is shown of what it gives, for all it takes; and what shows it takes the same. -/
theorem lifting_after_at {σ : Subst ζ ℓ n m} {f : Expr ζ ℓ m} :
    (lifting_after count types ranks lifting).predicate.subst (σ.extend f) = (Ctx.ofEntries fun place => (types place).subst (σ.liftN place)).pi (lifting.predicate.subst ((σ.liftN count).extend (reached f count))) ∧
    (lifting_after count types ranks lifting).value.subst (σ.extend f) = (Ctx.ofEntries fun place => (types place).subst (σ.liftN place)).lam (lifting.value.subst ((σ.liftN count).extend (reached f count))) := by
  induction count with
  | zero => exact ⟨rfl, rfl⟩
  | succ count ih =>
    have inner : (Subst.wk.lift.extend ((Expr.var (Fin.last (n + count)) : Expr ζ ℓ _).applyBound 1)).comp ((σ.liftN count).extend (reached f count)).lift = (σ.liftN (count + 1)).extend (reached f (count + 1)) := by
      funext v
      induction v using Fin.lastCases with
      | last =>
        simp only [Subst.comp, Subst.extend_last, Expr.applyBound, Expr.subst, Subst.lift_last]
        refine Eq.trans ?_ (Subst.extend_last _ _).symm
        rw [reached, reached, Expr.apps_last]
        refine congrArg₂ Expr.app ((Expr.wk_subst_lift ..).trans ?_) rfl
        rw [Expr.subst, Subst.extend_last, ← Expr.subst_wk, Expr.subst_apps, Expr.subst_wk]; rfl
      | cast v =>
        simp only [Subst.comp, Subst.extend_castSucc]
        induction v using Fin.lastCases with
        | last => simp [Subst.liftN]
        | cast v =>
          rw [Subst.lift_castSucc]
          change ((Expr.var v.castSucc).wk).subst _ = _
          rw [Expr.wk_subst_lift, Expr.subst, Subst.extend_castSucc]
          simp [Subst.liftN]
    have wk_ : ∀ t : Expr ζ ℓ (n + count), t.wk.subst ((σ.liftN count).extend (reached f count)) = t.subst (σ.liftN count) := fun t => Expr.wk_subst_extend ..
    refine ⟨ih.1.trans (congrArg (Ctx.pi · _) ?_), ih.2.trans (congrArg (Ctx.lam · _) ?_)⟩
    · simp only [Lifting.pi, Expr.subst, Expr.subst_subst, inner, wk_]; rfl
    · simp only [Lifting.pi, Expr.subst, Expr.subst_subst, inner, wk_]; rfl
/-- Where what it gives has the same type and what is shown of it is the same, so it is of the function. -/
theorem lifting_after_alike {ranks' : Fin count → Metalean.Level ℓ} {other : Lifting ζ ℓ (n + count)} (same : lifting.type = other.type ∧ lifting.predicate = other.predicate) : (lifting_after count types ranks lifting).type = (lifting_after count types ranks' other).type ∧ (lifting_after count types ranks lifting).predicate = (lifting_after count types ranks' other).predicate := by
  induction count with
  | zero => exact same
  | succ count ih => exact ih (by simp only [Lifting.pi, same, and_self])

/-! ### Typed -/

variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n}
/-- A function as it is written is typed as such where what is in it is. -/
theorem lam_inverted (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {Δ : Ctx ζ ℓ n m} : ∀ {e T : Expr ζ ℓ m}, E[Γ] ⊢ Δ.lam e : Δ.pi T → E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ e : T := by
  induction Δ with
  | nil => exact fun typed => ⟨good, typed⟩
  | snoc Δ t ih =>
    intro e T typed
    obtain ⟨whole, inner⟩ := ih typed
    obtain ⟨_, _, body, same⟩ := Defeq.lam_inv inner
    obtain ⟨t_, T_⟩ := same.forallE_inj sane whole
    exact ⟨whole.snoc t_.left, T_.1.symm.conv body⟩
/-- What stands under binders and names nothing of a value outside them stands without it. -/
theorem under_strengthen (sane : E ⊢ ok) {B : Expr ζ ℓ n} {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} (good : E[Γ.snoc B ++ Ctx.substN Subst.wk k Δ] ⊢ ok) (whole : E[Γ.snoc B] ⊢ ok) {e T : Expr ζ ℓ (n + k)} (typed : E[Γ.snoc B ++ Ctx.substN Subst.wk k Δ] ⊢ e.subst (Subst.wk.liftN k) : T.subst (Subst.wk.liftN k)) : E[Γ ++ Δ] ⊢ e : T := by
  have inner := (TeleWF.of_append good.teleWF).2
  rw [Tele.nil_append] at inner
  have closed := Ctx.lam_congr inner typed
  rw [← Ctx.lam_subst, ← Ctx.pi_subst, Expr.subst_wk, Expr.subst_wk] at closed
  have .snoc before _ := whole
  exact (lam_inverted sane before (Defeq.strengthen sane whole closed)).2
/-- A function given all it takes, where these stand last, is what it gives. -/
theorem reached_same {Δ : Ctx ζ ℓ n (n + m)} (good : E[Γ ++ Δ] ⊢ ok) {f g : Expr ζ ℓ n} {T : Expr ζ ℓ (n + m)} (same : E[Γ] ⊢ f ≡ g : Δ.pi T) : E[Γ ++ Δ] ⊢ reached f m ≡ reached g m : T := by
  have vars : Fin.append (fun v : Fin n => (.var (v.castAdd m) : Expr ζ ℓ (n + m))) (fun place => .var (place.natAdd n)) = Expr.var := Fin.append_castAdd_natAdd (f := Expr.var)
  have wide := same.wkN (Δ := Δ)
  rw [Expr.wkN_eq_subst (Δ.pi T)] at wide
  have := Ctx.pi_applyFamily (Δ := Δ) (σ := Subst.wkN m) wide (xs₁ := fun place => .var (place.natAdd n)) (xs₂ := fun place => .var (place.natAdd n)) fun place => by
    have there := good.var (place.natAdd n)
    have type := Ctx.get_subst_append_right Γ Δ (fun v => .var (v.castAdd m)) (fun f => .var (f.natAdd n)) place
    rw [vars] at type
    exact (congrArg (Defeq E _ _ _) ((Expr.subst_id _).symm.trans type)).mp there
  rw [show Fin.append (Subst.wkN m) (fun place => .var (place.natAdd n)) = (Expr.var : Subst ζ ℓ (n + m) _) from vars] at this
  exact (congrArg (Defeq E _ _ _) (Expr.subst_id T)).mp this
theorem reached_map {f : Expr ζ ℓ n} {count : Nat} {within : ζ ≤ ζ'} : (reached f count).map within = reached (f.map within) count := by
  rw [reached, Expr.map_apps, Expr.map_wkN]; rfl
theorem reached_instL {f : Expr ζ ℓ n} {count : Nat} {put_ : Param ℓ → Metalean.Level ℓ'} : (reached f count){put_} = reached (f{put_}) count := by
  rw [reached, Expr.instL_apps, Expr.wkN_instL]; rfl
theorem reached_subst {f : Expr ζ ℓ n} {count : Nat} {σ : Subst ζ ℓ n m} : (reached f count).subst (σ.liftN count) = reached (f.subst σ) count := by
  rw [reached, Expr.subst_apps, Expr.wkN_subst]; exact congrArg _ (funext fun place => Subst.liftN_var σ place)
/-- A field that is a function is well said where what it takes and what it gives are. -/
theorem field_after_right {ι : IndSig} {I : Inductive ζ ι} {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {ps : Subst ζ ι.nlevels ι.nparams n} {d : FieldSig ι.toIndArity} {count : Nat} {types : (place : Fin count) → Expr ζ ι.nlevels (n + place)} {ranks : Fin count → Metalean.Level ι.nlevels} {field : PosField ζ ι.nlevels (n + count) d} :
    PosFieldWF E I Γ ps (field_after count types ranks field) ↔ (∀ place : Fin count, E[Γ ++ Ctx.ofEntries fun before : Fin place => types (before.castLE place.isLt.le)] ⊢ types place : .sort (ranks place)) ∧ PosFieldWF E I (Γ ++ Ctx.ofEntries types) (ps.comp (Subst.wkN count)) field := by
  induction count generalizing d with
  | zero => exact ⟨fun right => ⟨fun place => place.elim0, (congrArg (PosFieldWF E I Γ · field) (Subst.comp_id ps)).mpr right⟩, fun right => (congrArg (PosFieldWF E I Γ · field) (Subst.comp_id ps)).mp right.2⟩
  | succ count ih =>
    refine ih.trans ⟨?_, ?_⟩
    · rintro ⟨early, last⟩
      cases last with
      | pi last inner => exact ⟨Fin.lastCases last early, by rw [Subst.comp_assoc] at inner; exact inner⟩
    · rintro ⟨each, inner⟩
      exact ⟨fun place => each place.castSucc, .pi (each (Fin.last _)) (by rw [Subst.comp_assoc]; exact inner)⟩
end Language.Kernel
