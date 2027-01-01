/- A judgement holds without the variables that it does not name, wherever among the others these stand. MetaLean says it of the last variable alone, and keeps to itself the lemma that says it of any. -/
import Metalean.Strengthening.Basic
import Lean.Elab.Term
namespace Language.Kernel
open Metalean Metalean.Normalisation

/-- MetaLean's own lemma: what has a type where more variables stand has one without them. -/
elab "strengthens_all%" : term => do
  let some module := (← Lean.getEnv).getModuleIdxFor? ``Metalean.Defeq.strengthen | throwError "no module"
  let name := Lean.mkPrivateNameCore (← Lean.getEnv).header.moduleNames[module]! `Metalean.strengthensSubst
  Lean.Meta.mkConstWithFreshMVarLevels name
variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
theorem named_only (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (among : Embedding E Γ Δ σ) (e : Expr ζ ℓ n) : Strengthens among e := by
  have := strengthens_all% sane e good among (τ := Subst.id) fun i => ⟨_, CtxWF.var i good⟩
  rwa [Expr.subst_id] at this
/-- Two terms of a type that are the same where more variables stand are the same without them. -/
theorem dropped (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (among : Embedding E Γ Δ σ) {one other type : Expr ζ ℓ n} (same : E[Δ] ⊢ one.subst σ ≡ other.subst σ : type.subst σ) : E[Γ] ⊢ one ≡ other : type := by
  have ⟨u, kind⟩ := same.regular
  have type_ : E[Γ] ⊢ type typ := ⟨u, (named_only sane good among type).check sane good ⟨_, .sortDF⟩ kind⟩
  have ⟨_, right⟩ := (named_only sane good among other).infer same.right
  exact reflectDefeq sane good among ((named_only sane good among one).check sane good type_ same.left) right same

/-! ### Rows of variables among others -/

/-- Each variable stands for the one at its new place. -/
def into (f : Fin n → Fin m) : Subst ζ ℓ n m := fun v => .var (f v)
open Classical in
/-- And back, where a variable that is none of these is left out. -/
noncomputable def out (f : Fin n → Fin m) : Subst ζ ℓ m n := fun v => if is : ∃ w, f w = v then .var is.choose else .prop
theorem into_out {f : Fin n → Fin m} (apart : Function.Injective f) : (into f : Subst ζ ℓ n m).comp (out f) = Subst.id := funext fun v => by
  have is : ∃ w, f w = f v := ⟨v, rfl⟩
  change out f (f v) = .var v
  rw [out, dite_eq_left is, apart is.choose_spec]
theorem out_map {ζ' : Sigs} {within : ζ ≤ ζ'} {f : Fin n → Fin m} : Subst.map within (out f : Subst ζ ℓ m n) = out f := funext fun v => by simp only [Subst.map, out]; split <;> rfl
/-- It names none but these. -/
def Only (f : Fin n → Fin m) (e : Expr ζ ℓ m) : Prop := (e.subst (out f)).subst (into f) = e
theorem Only.of {f : Fin n → Fin m} (apart : Function.Injective f) {e : Expr ζ ℓ n} : Only f (e.subst (into f)) := by
  exact congrArg (Expr.subst (into f)) ((Expr.subst_subst ..).trans ((congrArg (Expr.subst · e) (into_out apart)).trans (Expr.subst_id e)))
/-- What it says once the others are left out is, given what these are given, what it says given all. -/
theorem Only.given {f : Fin n → Fin m} {k ℓ' : Nat} {e : Expr ζ ℓ m} (only : Only f e) {levels : Param ℓ → Metalean.Level ℓ'} {all : Subst ζ ℓ' m k} {these : Subst ζ ℓ' n k} (same : ∀ v, these v = all (f v)) : ((e.subst (out f)){levels}).subst these = (e{levels}).subst all := by
  have whole : (e{levels}).subst all = (((e.subst (out f)).subst (into f)){levels}).subst all := by rw [only]
  exact ((whole.trans (congrArg (Expr.subst all) (Expr.instL_subst ..))).trans ((Expr.subst_subst ..).trans (congrArg (Expr.subst · _) (funext fun v => (same v).symm)))).symm
/-- One row and another after it. -/
def abreast {a b c d : Nat} (f : Fin a → Fin c) (g : Fin b → Fin d) : Fin (a + b) → Fin (c + d) := Fin.addCases (fun v => (f v).castAdd d) fun v => (g v).natAdd c
theorem abreast_left {a b c d : Nat} {f : Fin a → Fin c} {g : Fin b → Fin d} (v : Fin a) : abreast f g (v.castAdd b) = (f v).castAdd d := Fin.addCases_left v
theorem abreast_right {a b c d : Nat} {f : Fin a → Fin c} {g : Fin b → Fin d} (v : Fin b) : abreast f g (v.natAdd a) = (g v).natAdd c := Fin.addCases_right v
theorem abreast_apart {a b c d : Nat} {f : Fin a → Fin c} {g : Fin b → Fin d} (one : Function.Injective f) (other : Function.Injective g) : Function.Injective (abreast f g) := fun v w same => by
  have sides : ∀ (x : Fin c) (y : Fin d), x.castAdd d ≠ y.natAdd c := fun x y is => by have := congrArg Fin.val is; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; have := x.isLt; omega
  induction v using Fin.addCases <;> induction w using Fin.addCases <;> simp only [abreast_left, abreast_right] at same
  · exact congrArg _ (one (Fin.castAdd_injective _ _ same))
  · exact absurd same (sides _ _)
  · exact absurd same.symm (sides _ _)
  · exact congrArg _ (other (Fin.natAdd_injective _ _ same))
/-- One row of types stands within another: each variable's type is its type there. -/
structure Among (f : Fin n → Fin m) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m) : Prop where
  apart : Function.Injective f
  get : ∀ v, Δ.get (f v) = (Γ.get v).subst (into f)
def Among.embedding {f : Fin n → Fin m} (among : Among f Γ Δ) (good : E[Δ] ⊢ ok) : Embedding E Γ Δ (into f) where
  index := f
  inj := among.apart
  var _ := rfl
  typed v := by rw [← among.get]; exact good.var (f v)
  target := good
  get := among.get
/-- Such a row is well said where the whole is. -/
theorem Among.right (sane : E ⊢ ok) (good : E[Δ] ⊢ ok) : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f : Fin n → Fin m}, Among f Γ Δ → E[Γ] ⊢ ok := by
  intro n Γ
  induction Γ with
  | nil => exact fun _ => .nil
  | snoc Γ A ih =>
    intro f among
    have into_ : Subst.comp Subst.wk (into f : Subst ζ ℓ _ m) = into fun v => f v.castSucc := rfl
    have before : Among (fun v => f v.castSucc) Γ Δ := ⟨among.apart.comp (Fin.castSucc_injective _), fun v => by
      rw [among.get v.castSucc, Ctx.get_castSucc, ← Expr.subst_wk, Expr.subst_subst, into_]⟩
    have good_ := ih before
    refine good_.snoc ?_
    obtain ⟨u, lies⟩ := good.get (f (Fin.last _))
    rw [among.get, Ctx.get_last, ← Expr.subst_wk, Expr.subst_subst, into_] at lies
    exact ⟨u, dropped sane good_ (before.embedding good) (type := .sort u) lies⟩
/-- What is typed where all stand is typed where these do, if it names only these. -/
theorem Among.typed {f : Fin n → Fin m} (among : Among f Γ Δ) (sane : E ⊢ ok) (good : E[Δ] ⊢ ok) {one other type : Expr ζ ℓ n} (same : E[Δ] ⊢ one.subst (into f) ≡ other.subst (into f) : type.subst (into f)) : E[Γ] ⊢ one ≡ other : type := dropped sane (among.right sane good) (among.embedding good) same
theorem Among.kept {f : Fin n → Fin m} (among : Among f Γ Δ) (sane : E ⊢ ok) (good : E[Δ] ⊢ ok) {one other type : Expr ζ ℓ m} (only : Only f one) (only' : Only f other) (only'' : Only f type) (same : E[Δ] ⊢ one ≡ other : type) : E[Γ] ⊢ one.subst (out f) ≡ other.subst (out f) : type.subst (out f) := among.typed sane good (by rw [only, only', only'']; exact same)
/-- The type of a variable in a row that follows another, as it is given there. -/
theorem row_get {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {A : (v : Fin k) → Expr ζ ℓ (n + v)} (v : Fin k) : (Γ ++ Ctx.ofEntries A).get (v.natAdd n) = (A v).subst (into (abreast id fun w : Fin v => w.castLE v.isLt.le)) := by
  have := Ctx.get_subst_append_right Γ (Ctx.ofEntries A) (fun v => .var (v.castAdd k)) (fun v => .var (v.natAdd n)) v
  rw [show Fin.append (fun v : Fin n => (.var (v.castAdd k) : Expr ζ ℓ (n + k))) (fun v => .var (v.natAdd n)) = Subst.id from Fin.append_castAdd_natAdd (f := Expr.var), Expr.subst_id, Ctx.proj_ofEntries] at this
  rw [this]; congr 1; funext w
  induction w using Fin.addCases with
  | left w => rw [Fin.append_left, into, abreast_left]; rfl
  | right w => rw [Fin.append_right, into, abreast_right]
/-- Two rows each followed by more, where each type of the one is its type in the other. -/
theorem Among.more {f : Fin n → Fin m} (among : Among f Γ Δ) {k count : Nat} {A : (v : Fin k) → Expr ζ ℓ (n + v)} {B : (v : Fin count) → Expr ζ ℓ (m + v)} {g : Fin k → Fin count} (early : ∀ v w : Fin k, v < w → g v < g w)
    (same : ∀ v : Fin k, B (g v) = (A v).subst (into (abreast f fun w : Fin v => (⟨g (w.castLE v.isLt.le), early _ v w.isLt⟩ : Fin (g v))))) : Among (abreast f g) (Γ ++ Ctx.ofEntries A) (Δ ++ Ctx.ofEntries B) where
  apart := abreast_apart among.apart (StrictMono.injective fun v w => early v w)
  get v := by
    induction v using Fin.addCases with
    | left v =>
      rw [abreast_left, Ctx.get_append, Ctx.get_append, among.get, Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.subst_subst, Expr.subst_subst]
      exact congrArg (Expr.subst · _) (funext fun w => congrArg Expr.var (abreast_left (f := f) (g := g) w).symm)
    | right v =>
      rw [abreast_right, row_get, row_get, same, Expr.subst_subst, Expr.subst_subst]
      refine congrArg (Expr.subst · _) (funext fun w => congrArg Expr.var ?_)
      induction w using Fin.addCases with
      | left w => rw [abreast_left, abreast_left, abreast_left]; exact (abreast_left (f := f) (g := g) w).symm
      | right w => rw [abreast_right, abreast_right, abreast_right]; exact (abreast_right (f := f) (g := g) _).symm
#print axioms Among.more
#print axioms dropped
end Language.Kernel
