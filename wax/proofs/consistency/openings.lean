/- Which parameters of a type may hold values of the type they are given to, found from what the type says: each that is a type, stands only as the type of a field, and is named by nothing else, nor is a field that is of it. All such parameters together are opened, but where a type of one case holds one of theirs before a field of another type: there MetaLean would number the fields in another order than wax. -/
import own_types
import Mathlib.Data.Fintype.Sort
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {ℓ n m k : Nat}
/-! ### Variables that a term does not name -/

open Classical in
/-- Each of these variables left out, any other as it is. -/
noncomputable def hide (these : Fin n → Prop) : Subst ζ ℓ n n := fun v => if these v then .prop else .var v
/-- It names none of these. -/
def Spares (these : Fin n → Prop) (e : Expr ζ ℓ n) : Prop := e.subst (hide these) = e
namespace Spares
variable {these those : Fin n → Prop} {e : Expr ζ ℓ n}
theorem fewer (spares : Spares those e) (less : ∀ v, these v → those v) : Spares these e := by
  have whole := congrArg (Expr.subst (hide these)) spares
  rw [Expr.subst_subst] at whole
  refine whole.symm.trans (Eq.trans (congrArg (Expr.subst · e) (funext fun v => ?_)) spares)
  change (hide those v : Expr ζ ℓ n).subst (hide these) = hide those v
  by_cases is : those v
  · simp only [hide, is, ↓reduceIte]; rfl
  · simp only [hide, is, ↓reduceIte, Expr.subst, show ¬ these v from fun a => is (less v a)]
theorem either (one : Spares these e) (other : Spares those e) : Spares (fun v => these v ∨ those v) e := by
  have whole := congrArg (Expr.subst (hide those)) one
  rw [Expr.subst_subst, other] at whole
  refine Eq.trans (congrArg (Expr.subst · e) (funext fun v => ?_)) whole
  change _ = (hide these v : Expr ζ ℓ n).subst (hide those)
  by_cases a : these v
  · simp only [hide, a, true_or, ↓reduceIte]; rfl
  · by_cases b : those v <;> simp [hide, a, b, Expr.subst]
theorem none (never : ∀ v, ¬ these v) : Spares these e := (congrArg (Expr.subst · e) (funext fun v => ite_eq_right (never v))).trans (Expr.subst_id e)
/-- It names none of these where it names no one of them. -/
theorem each (all : ∀ v, these v → Spares (· = v) e) : Spares these e := by
  classical
  suffices ∀ s : Finset (Fin n), (∀ v ∈ s, these v) → Spares (· ∈ s) e from
    (this (Finset.univ.filter these) fun v among => (Finset.mem_filter.mp among).2).fewer fun v is => Finset.mem_filter.mpr ⟨Finset.mem_univ v, is⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => none fun v => Finset.notMem_empty v
  | insert v s _ ih => exact fun among => ((all v (among v (Finset.mem_insert_self v s))).either (ih fun w is => among w (Finset.mem_insert_of_mem is))).fewer fun w is => Finset.mem_insert.mp is
theorem sort {level : Metalean.Level ℓ} : Spares these (.sort level : Expr ζ ℓ n) := rfl
/-- What names nothing outside a row is said over that row. -/
theorem only {f : Fin k → Fin n} (spares : Spares (fun v => ¬ ∃ w, f w = v) e) : Only f e := by
  rw [Only, Expr.subst_subst]
  refine Eq.trans (congrArg (Expr.subst · e) (funext fun v => ?_)) spares
  change (out f v : Expr ζ ℓ k).subst (into f) = _
  by_cases is : ∃ w, f w = v
  · rw [out, dite_eq_left is]; exact (congrArg Expr.var is.choose_spec).trans (ite_eq_right (not_not.mpr is)).symm
  · rw [out, dite_eq_right is]; exact (ite_eq_left (show ¬ ∃ w, f w = v from is)).symm
end Spares
/-- What is outside two rows, one after the other. -/
theorem outside_abreast {a b c d : Nat} {f : Fin a → Fin c} {g : Fin b → Fin d} {these : Fin c → Prop} {those : Fin d → Prop} (one : ∀ v, (¬ ∃ w, f w = v) → these v) (other : ∀ v, (¬ ∃ w, g w = v) → those v) (v : Fin (c + d)) (is : ¬ ∃ w, abreast f g w = v) : Fin.addCases (motive := fun _ => Prop) these those v := by
  induction v using Fin.addCases with
  | left v => rw [Fin.addCases_left]; exact one v fun ⟨w, same⟩ => is ⟨w.castAdd b, (abreast_left w).trans (congrArg _ same)⟩
  | right v => rw [Fin.addCases_right]; exact other v fun ⟨w, same⟩ => is ⟨w.natAdd a, (abreast_right w).trans (congrArg _ same)⟩
/-- A type of a row names nothing that stands from its place on. -/
theorem Ctx_get_early (Γ : Ctx ζ ℓ 0 n) (v : Fin n) : Spares (v ≤ ·) (Γ.get v) := by
  have next {n : Nat} {e : Expr ζ ℓ n} {these : Fin n → Prop} {those : Fin (n + 1) → Prop} (spares : Spares these e) (low : ∀ w : Fin n, those w.castSucc → these w) : Spares those e.wk := by
    have spares := spares.fewer (these := fun w => those w.castSucc) low
    rw [Spares, ← Expr.subst_wk, Expr.subst_subst]
    refine Eq.trans ?_ ((Expr.subst_subst ..).symm.trans (congrArg (Expr.subst Subst.wk) spares))
    refine congrArg (Expr.subst · e) (funext fun w => ?_)
    change hide those w.castSucc = (hide (fun w => those w.castSucc) w : Expr ζ ℓ n).subst Subst.wk
    by_cases is : those w.castSucc
    · simp only [hide, is, ↓reduceIte]; rfl
    · simp only [hide, is, ↓reduceIte]; rfl
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ A ih =>
    induction v using Fin.lastCases with
    | last => rw [Ctx.get_last]; exact next (these := fun _ => False) (.none fun _ => id) fun w is => absurd (Fin.le_def.mp is) (by simp)
    | cast v => rw [Ctx.get_castSucc]; exact next (ih v) fun w is => Fin.castSucc_le_castSucc_iff.mp is
/-- The part of a row that names nothing else is a row. -/
theorem row_kept (Δ : Ctx ζ ℓ 0 m) : ∀ {k : Nat} {f : Fin k → Fin m}, StrictMono f → (∀ v, Spares (fun w => ¬ ∃ u, f u = w) (Δ.get (f v))) → ∃ Γ : Ctx ζ ℓ 0 k, ∀ v, Δ.get (f v) = (Γ.get v).subst (into f) := by
  intro k
  induction k with
  | zero => exact fun _ _ => ⟨.nil, fun v => v.elim0⟩
  | succ k ih =>
    intro f early spares
    have fewer : ∀ v : Fin (k + 1), Spares (fun w => ¬ ∃ u : Fin k, f u.castSucc = w) (Δ.get (f v)) := fun v => by
      refine ((spares v).either (Ctx_get_early Δ (f v))).fewer fun w is => ?_
      by_cases among : ∃ u, f u = w
      · obtain ⟨u, rfl⟩ := among
        induction u using Fin.lastCases with
        | last => exact .inr (early.monotone (Fin.le_last v))
        | cast u => exact absurd ⟨u, rfl⟩ is
      · exact .inl among
    obtain ⟨Γ, is⟩ := ih (f := fun v => f v.castSucc) (early.comp (Fin.strictMono_castSucc)) fun v => fewer v.castSucc
    have into_ : Subst.comp Subst.wk (into f : Subst ζ ℓ _ m) = into fun v => f v.castSucc := rfl
    refine ⟨Γ.snoc ((Δ.get (f (Fin.last k))).subst (out fun v => f v.castSucc)), fun v => ?_⟩
    induction v using Fin.lastCases with
    | last => rw [Ctx.get_last, ← Expr.subst_wk, Expr.subst_subst, into_]; exact (fewer (Fin.last k)).only.symm
    | cast v => rw [Ctx.get_castSucc, ← Expr.subst_wk, Expr.subst_subst, into_]; exact is v

/-! ### A row parted in two -/

namespace Parted
open Classical in
/-- Those that are not of these. -/
noncomputable def others (these : Fin n → Prop) : Finset (Fin n) := Finset.univ.filter fun v => ¬ these v
/-- Those that are not of these, and those that are, each in their order. -/
noncomputable def parts (these : Fin n → Prop) : Fin n ≃ Fin (others these).card ⊕ Fin (others these)ᶜ.card := (finSumEquivOfFinset rfl rfl).symm
variable {these : Fin n → Prop}
theorem early {one other} (less : one < other) : (parts these).symm (.inl one) < (parts these).symm (.inl other) := by
  classical
  exact (Finset.orderEmbOfFin _ rfl).strictMono less
theorem late {one other} (less : one < other) : (parts these).symm (.inr one) < (parts these).symm (.inr other) := by
  classical
  exact (Finset.orderEmbOfFin _ rfl).strictMono less
theorem left (one) : ¬ these ((parts these).symm (.inl one)) := by
  classical
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (others these) rfl one)).2
theorem right (one) : these ((parts these).symm (.inr one)) := by
  classical
  have := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem (others these)ᶜ rfl one)
  by_contra no
  exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, no⟩)
theorem is_left {v : Fin n} (no : ¬ these v) : ∃ one, (parts these).symm (.inl one) = v := by
  cases is : parts these v with
  | inl one => exact ⟨one, by rw [← is, Equiv.symm_apply_apply]⟩
  | inr one => exact absurd (by have := right (these := these) one; rwa [← is, Equiv.symm_apply_apply] at this) no
theorem is_right {v : Fin n} (yes : these v) : ∃ one, (parts these).symm (.inr one) = v := by
  cases is : parts these v with
  | inr one => exact ⟨one, by rw [← is, Equiv.symm_apply_apply]⟩
  | inl one => exact absurd yes (by have := left (these := these) one; rwa [← is, Equiv.symm_apply_apply] at this)
/-- Where these are the last, all stand as they are parted. -/
theorem last (ends : ∀ v w, v < w → these v → these w) : (∀ one, ((parts these).symm (.inl one)).val = one.val) ∧ ∀ one, ((parts these).symm (.inr one)).val = (others these).card + one.val := by
  have total : (others these).card + (others these)ᶜ.card = n := by simp
  let whole : Fin n → Fin n := fun v => (parts these).symm (finSumFinEquiv.symm (v.cast total.symm))
  have rises : StrictMono whole := by
    have (v w : Fin ((others these).card + (others these)ᶜ.card)) (less : v < w) : (parts these).symm (finSumFinEquiv.symm v) < (parts these).symm (finSumFinEquiv.symm w) := by
      induction v using Fin.addCases <;> induction w using Fin.addCases <;> simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      · exact early (Fin.lt_def.mpr (by have := Fin.lt_def.mp less; simpa only [Fin.val_castAdd] using this))
      · next v w =>
        rcases lt_trichotomy ((parts these).symm (.inl v)) ((parts these).symm (.inr w)) with is | is | is
        · exact is
        · exact absurd ((parts these).symm.injective is) (by simp)
        · exact absurd (ends _ _ is (right w)) (left v)
      · next v w => exact absurd (Fin.lt_def.mp less) (by simp; omega)
      · exact late (Fin.lt_def.mpr (by have := Fin.lt_def.mp less; simp only [Fin.val_natAdd] at this; omega))
    exact fun v w less => this _ _ less
  have same : whole = id := (rises.range_inj_of_wellFoundedLT strictMono_id).mp (by rw [Set.range_id]; exact Set.range_eq_univ.mpr (((finCongr total.symm).trans (finSumFinEquiv.symm.trans (parts these).symm)).surjective))
  constructor
  · intro one
    have := congrFun same ((one.castAdd _).cast total)
    simpa [whole, Fin.ext_iff] using this
  · intro one
    have := congrFun same ((one.natAdd _).cast total)
    simpa [whole, Fin.ext_iff] using this
end Parted

/-! ### The parameters that may be opened -/

namespace Branching
variable {t : Branching} {case : t.Case}
namespace Text
variable (text : t.Text ζ) (these : Fin t.params → Prop)
/-- The field is of one of these parameters. -/
def OfOne (case : t.Case) (f : Fin (t.fields case)) : Prop := ∃ p, these p ∧ text.field case f = .var (p.castAdd f)
/-- These parameters, and of so many fields those that are of one. -/
def Held (case : t.Case) (count : Nat) (low : count ≤ t.fields case) : Fin (t.params + count) → Prop := Fin.addCases these fun f => text.OfOne these case (f.castLE low)
/-- The same, where so many binders more stand. -/
def Reached (case : t.Case) (more : Nat) : Fin (t.params + t.fields case + more) → Prop := Fin.addCases (text.Held these case _ (Nat.le_refl _)) fun _ => False
/-- These parameters may hold values of the type they are given to: each is a type, stands only as the type of a field, and is named by nothing else, nor is a field that is of it; and where values are taken of the one case, such fields are its last. -/
structure Frees : Prop where
  type : ∀ p, these p → ∃ low, text.params.get p = .sort low
  param : ∀ p, Spares these (text.params.get p)
  index : ∀ s i, Spares (Fin.addCases these fun _ => False) ((text.indices s).proj i)
  field : ∀ case (f : Fin (t.fields case)), (∃ p, these p ∧ text.field case f = .var (p.castAdd f) ∧ text.params.get p = .sort (text.rank case f)) ∨ Spares (text.Held these case f f.isLt.le) (text.field case f)
  arm : ∀ case own place, Spares (text.Reached these case _) (Text.seen_arm text case own _ (t.ahead_low case own) place)
  aim : ∀ case own (i : Fin (t.indices (t.of case own))), Spares (text.Reached these case _) (Text.seen_aim text case own _ (t.ahead_low case own) (i.natAdd _))
  target : ∀ case i, Spares (text.Held these case _ (Nat.le_refl _)) (text.target case i)
  last : ∀ case, t.single case.1 = true → ∀ one other, one < other → text.OfOne these case one → text.OfOne these case other
/-- The parameter is one of some that may. -/
def Freed (p : Fin t.params) : Prop := ∃ these, text.Frees these ∧ these p
variable {text these}
/-- What names none of a part of some variables and no more binders, for each such part, names none of them. -/
theorem _root_.Language.Kernel.Spares.parts {e : Expr ζ ℓ (n + m)} {left : Fin n → Prop} {right : Fin m → Prop} (one : ∀ v, left v → Spares (· = v.castAdd m) e) (other : ∀ v, right v → Spares (· = v.natAdd n) e) : Spares (Fin.addCases (motive := fun _ => Prop) left right) e := .each fun v is => by
  induction v using Fin.addCases with
  | left v => rw [Fin.addCases_left] at is; exact one v is
  | right v => rw [Fin.addCases_right] at is; exact other v is
theorem _root_.Language.Kernel.Spares.left {e : Expr ζ ℓ (n + m)} {left : Fin n → Prop} {right : Fin m → Prop} (spares : Spares (Fin.addCases (motive := fun _ => Prop) left right) e) {v : Fin n} (is : left v) : Spares (· = v.castAdd m) e := spares.fewer fun w same => by subst same; rw [Fin.addCases_left]; exact is
theorem _root_.Language.Kernel.Spares.right {e : Expr ζ ℓ (n + m)} {left : Fin n → Prop} {right : Fin m → Prop} (spares : Spares (Fin.addCases (motive := fun _ => Prop) left right) e) {v : Fin m} (is : right v) : Spares (· = v.natAdd n) e := spares.fewer fun w same => by subst same; rw [Fin.addCases_right]; exact is
/-- All that may be opened may be opened together. -/
theorem freed_frees : text.Frees text.Freed := by
  have held : ∀ {case_ : t.Case} {count : Nat} {low : count ≤ t.fields case_} {e : Expr ζ t.levels (t.params + count)}, (∀ these, text.Frees these → Spares (text.Held these case_ count low) e) → Spares (text.Held text.Freed case_ count low) e := fun all =>
    .parts (fun p ⟨these, frees, is⟩ => (all these frees).left is) fun f ⟨p, ⟨these, frees, is⟩, at_⟩ => (all these frees).right (v := f) ⟨p, is, at_⟩
  have reached : ∀ {case : t.Case} {more : Nat} {e : Expr ζ t.levels (t.params + t.fields case + more)}, (∀ these, text.Frees these → Spares (text.Reached these case more) e) → Spares (text.Reached text.Freed case more) e := fun all =>
    .parts (fun v is => by
      induction v using Fin.addCases with
      | left p => obtain ⟨these, frees, is⟩ := (Fin.addCases_left (motive := fun _ => Prop) p).mp is; exact (all these frees).left ((Fin.addCases_left (motive := fun _ => Prop) p).mpr is)
      | right f => obtain ⟨p, ⟨these, frees, is⟩, at_⟩ := (Fin.addCases_right (motive := fun _ => Prop) f).mp is; exact (all these frees).left ((Fin.addCases_right (motive := fun _ => Prop) f).mpr ⟨p, is, at_⟩)) fun _ => False.elim
  exact {
    type := fun p ⟨_, frees, is⟩ => frees.type p is
    param := fun p => .each fun v ⟨_, frees, is⟩ => (frees.param p).fewer fun w same => same ▸ is
    index := fun s i => .parts (fun v ⟨_, frees, is⟩ => (frees.index s i).left is) fun _ => False.elim
    field := fun case f => by
      by_cases one : ∃ p, text.Freed p ∧ text.field case f = .var (p.castAdd f) ∧ text.params.get p = .sort (text.rank case f)
      · exact .inl one
      · exact .inr (held fun these frees => (frees.field case f).resolve_left fun ⟨p, is, at_⟩ => one ⟨p, ⟨these, frees, is⟩, at_⟩)
    arm := fun case own place => reached fun _ frees => frees.arm case own place
    aim := fun case own i => reached fun _ frees => frees.aim case own i
    target := fun case i => held fun _ frees => frees.target case i
    last := fun case_ single one other less ⟨p, ⟨these, frees, is⟩, at_⟩ => let ⟨p, is, at_⟩ := frees.last case_ single one other less ⟨p, is, at_⟩; ⟨p, ⟨these, frees, is⟩, at_⟩ }
theorem Frees.rank (frees : text.Frees these) {case : t.Case} {f : Fin (t.fields case)} {p : Fin t.params} (is : these p) (at_ : text.field case f = .var (p.castAdd f)) : text.params.get p = .sort (text.rank case f) := by
  rcases frees.field case f with ⟨q, _, same, rank⟩ | spares
  · rw [at_] at same; cases Fin.castAdd_injective _ _ (Expr.var.inj same); exact rank
  · rw [Spares, at_] at spares
    have := (ite_eq_left (show text.Held these case f f.isLt.le (p.castAdd f) from (Fin.addCases_left (motive := fun _ => Prop) p).mpr is)).symm.trans spares
    cases this
/-- Which of these parameters a field is of. -/
noncomputable def freed_of (text : t.Text ζ) (case : t.Case) (j : Fin (Parted.others (text.OfOne text.Freed case))ᶜ.card) : Fin (Parted.others text.Freed)ᶜ.card := (Parted.is_right (Parted.right j).choose_spec.1).choose
/-- The type with all opened that may be. -/
noncomputable def opening (text : t.Text ζ) : t.Opening where
  kept := (Parted.others text.Freed).card
  opened := (Parted.others text.Freed)ᶜ.card
  params := Parted.parts text.Freed
  keeps case := (Parted.others (text.OfOne text.Freed case)).card
  gives case := (Parted.others (text.OfOne text.Freed case))ᶜ.card
  fields _ := Parted.parts _
  early _ _ _ := Parted.early
  shapes case j := .input (text.freed_of case j)
  apart _ _ _ := .input
  low i := (freed_frees.type _ (Parted.right i)).choose
theorem opening_value (text : t.Text ζ) (case : t.Case) (j : Fin (text.opening.gives case)) : text.field case (text.opening.value j) = .var ((text.opening.free (text.freed_of case j)).castAdd _) := by
  rw [show text.opening.free (text.freed_of case j) = (Parted.right (these := text.OfOne text.Freed case) j).choose from (Parted.is_right (Parted.right (these := text.OfOne text.Freed case) j).choose_spec.1).choose_spec]
  exact (Parted.right (these := text.OfOne text.Freed case) j).choose_spec.2
theorem opening_free (text : t.Text ζ) (i : Fin text.opening.opened) : text.params.get (text.opening.free i) = .sort (text.opening.low i) := (freed_frees.type _ (Parted.right i)).choose_spec
/-- So opened it is well said. -/
noncomputable def opening_said (text : t.Text ζ) : text.opening.Said text :=
  have frees := freed_frees (text := text)
  have params : ∀ p, (¬ ∃ w, text.opening.param w = p) → text.Freed p := fun p none_ => by
    by_contra no; exact none_ (Parted.is_left no)
  have fields : ∀ case f, (¬ ∃ w, text.opening.field (case := case) w = f) → text.OfOne text.Freed case f := fun case f none_ => by
    by_contra no; exact none_ (Parted.is_left no)
  have no_more : ∀ {n : Nat} (v : Fin n), (¬ ∃ w, id w = v) → False := fun v none_ => none_ ⟨v, rfl⟩
  have held : ∀ case v, (¬ ∃ w, text.opening.held case w = v) → text.Held text.Freed case _ (Nat.le_refl _) v := fun case => outside_abreast params (fields case)
  have row := row_kept text.params (f := text.opening.param) (fun _ _ less => Parted.early less) fun v => (frees.param _).fewer params
  { params := row.choose
    param_is := row.choose_spec
    free_is := text.opening_free
    indices := fun s i => ((frees.index s i).fewer (outside_abreast params no_more)).only
    field := fun case f => (((frees.field case (text.opening.field f)).resolve_left fun ⟨p, is, at_, _⟩ => Parted.left f ⟨p, is, at_⟩).fewer (outside_abreast params fun w none_ => fields case _ fun ⟨u, same⟩ => by
      have there : (text.opening.field u).val = w.val := congrArg Fin.val same
      have less : u < f := by
        by_contra no
        rcases (not_lt.mp no).eq_or_lt with is | is
        · subst is; exact absurd w.isLt (by omega)
        · have later : (text.opening.field f).val < (text.opening.field u).val := text.opening.early case _ _ is
          exact absurd w.isLt (by omega)
      exact none_ ⟨⟨u, less⟩, Fin.ext there⟩)).only
    given := fun _ _ => .input fun j => j.elim0
    value := fun case j => by
      rw [text.opening_value case j]
      have one : (given (fun p => .var (p.castAdd (t.fields case))) (fun f => .var (f.natAdd t.params)) (text.opening.value j).isLt.le ((text.opening.free (text.freed_of case j)).castAdd _) : Expr ζ t.levels _) = .var ((text.opening.free (text.freed_of case j)).castAdd _) := Fin.append_left _ _ _
      have two := fun owns => given_over_input (owns := owns) (ζ := ζ) (ℓ := t.levels) (n := t.params + t.fields case) (α := text.opening.arity) (i := text.freed_of case j) (spots := fun j => j.elim0) (frees := fun i => .var ((text.opening.free i).castAdd (t.fields case))) (σ := into (text.opening.held case))
      exact one.trans (Eq.trans (Fin.append_left (Subst.id : Subst ζ t.levels _ _) _ ((text.opening.free (text.freed_of case j)).castAdd (t.fields case))).symm (two _).symm)
    arm := fun case own place => ((frees.arm case own place).fewer (outside_abreast (held case) no_more)).only
    aim := fun case own i => ((frees.aim case own i).fewer (outside_abreast (held case) no_more)).only
    target := fun case i => ((frees.target case i).fewer (held case)).only }
#print axioms opening_said
/-- And its fields of opened parameters are too. -/
theorem opening_placed {E : Env ζ} (right : text.Right E) : text.opening_said.Placed E where
  flat := rfl
  right _ _ := .input fun j => j.elim0
  below case j := by
    have rank := (text.opening_free _).symm.trans (freed_frees.rank (Parted.right _) (text.opening_value case j))
    injection rank with _ rank
    change (text.opening.low _){Metalean.Level.param} ≤ t.level ∨ _
    rw [rank]; simpa using right.below case (text.opening.value j)
/-- Where values are taken of the one case, what it holds is numbered as it stands: the fields that are kept, those that are opened, and the values of the type itself. -/
theorem opening_numbers (single : t.single case.1 = true) (f : Fin (t.fields case)) : taken_at text.opening case (at_field f) = f.val := by
  have ⟨left, right⟩ := Parted.last (these := text.OfOne text.Freed case) (freed_frees.last case single)
  rw [taken_at, show (t.turn case) (at_field f) = .inl f from (t.turn case).apply_symm_apply _]
  cases is : text.opening.fields case f with
  | inl one => simp only [is]; exact (left one).symm.trans (congrArg Fin.val ((Equiv.symm_apply_eq _).mpr is.symm))
  | inr one => simp only [is]; exact (right one).symm.trans (congrArg Fin.val ((Equiv.symm_apply_eq _).mpr is.symm))
end Text
end Branching
end Language.Kernel
