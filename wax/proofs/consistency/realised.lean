/- What stands for types with cases in an environment of MetaLean, whatever that is: a word for each type, for each case and for a value taken apart, and what is asked of them. MetaLean's own types are one such (own_types.lean). From these alone the words of wax are made: each type, its cases and its recursor as closed functions of all they take. -/
import branches
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain
open Chain (none_is function_wk)
namespace Branching

/-- What stands for these types in an environment and in each larger one: the types at their parameters and indices, their cases given what they hold, a value taken apart by what is to be shown and what shows it at each case, and which field is taken for what stands at each place; the same wherever variables are given values, levels are, or the environment grows. -/
structure Realised (t : Branching) (ζ : Sigs) where
  kindIn {ζ' : Sigs} (within : ζ ≤ ζ') {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ' ℓ (t.indices s) n) : Expr ζ' ℓ n
  madeIn {ζ' : Sigs} (within : ζ ≤ ζ') {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ' ℓ n) : Expr ζ' ℓ n
  takenIn {ζ' : Sigs} (within : ζ ≤ ζ') {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ' ℓ n) (shown : t.Case → Expr ζ' ℓ n) (s : Fin t.sorts) (is : Subst ζ' ℓ (t.indices s) n) (of : Expr ζ' ℓ n) : Expr ζ' ℓ n
  place (case : t.Case) : Fin (t.size case) → Nat
  kind_given {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ n m : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {σ : Subst ζ' ℓ n m} : (kindIn within levels ps s is).subst σ = kindIn within levels (ps.comp σ) s (is.comp σ)
  made_given {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ n m : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {case : t.Case} {held : Fin (t.size case) → Expr ζ' ℓ n} {σ : Subst ζ' ℓ n m} : (madeIn within levels ps case held).subst σ = madeIn within levels (ps.comp σ) case fun place => (held place).subst σ
  taken_given {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ n m : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {of : Expr ζ' ℓ n} {σ : Subst ζ' ℓ n m} :
    (takenIn within levels ps into motive shown s is of).subst σ = takenIn within levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s (is.comp σ) (of.subst σ)
  kind_levels {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ ℓ' n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} (put_ : Param ℓ → Metalean.Level ℓ') : (kindIn within levels ps s is){put_} = kindIn within (fun p => (levels p){put_}) (fun p => (ps p){put_}) s fun i => (is i){put_}
  made_levels {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ ℓ' n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {case : t.Case} {held : Fin (t.size case) → Expr ζ' ℓ n} (put_ : Param ℓ → Metalean.Level ℓ') : (madeIn within levels ps case held){put_} = madeIn within (fun p => (levels p){put_}) (fun p => (ps p){put_}) case fun place => (held place){put_}
  taken_levels {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ ℓ' n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {of : Expr ζ' ℓ n} (put_ : Param ℓ → Metalean.Level ℓ') :
    (takenIn within levels ps into motive shown s is of){put_} = takenIn within (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) (fun case => (shown case){put_}) s (fun i => (is i){put_}) (of{put_})
  kind_within {ζ' ζ'' : Sigs} {within : ζ ≤ ζ'} (more : ζ' ≤ ζ'') {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} : (kindIn within levels ps s is).map more = kindIn (within.trans more) levels (fun p => (ps p).map more) s fun i => (is i).map more
  made_within {ζ' ζ'' : Sigs} {within : ζ ≤ ζ'} (more : ζ' ≤ ζ'') {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {case : t.Case} {held : Fin (t.size case) → Expr ζ' ℓ n} : (madeIn within levels ps case held).map more = madeIn (within.trans more) levels (fun p => (ps p).map more) case fun place => (held place).map more
  taken_within {ζ' ζ'' : Sigs} {within : ζ ≤ ζ'} (more : ζ' ≤ ζ'') {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {of : Expr ζ' ℓ n} :
    (takenIn within levels ps into motive shown s is of).map more = takenIn (within.trans more) levels (fun p => (ps p).map more) into (fun s => (motive s).map more) (fun case => (shown case).map more) s (fun i => (is i).map more) (of.map more)

variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat}
/-- The same in a larger environment. -/
def Realised.map {ζ' : Sigs} (within : ζ ≤ ζ') (η : Realised t ζ) : Realised t ζ' where
  kindIn more := η.kindIn (within.trans more)
  madeIn more := η.madeIn (within.trans more)
  takenIn more := η.takenIn (within.trans more)
  place := η.place
  kind_given := η.kind_given
  made_given := η.made_given
  taken_given := η.taken_given
  kind_levels := η.kind_levels
  made_levels := η.made_levels
  taken_levels := η.taken_levels
  kind_within := η.kind_within
  made_within := η.made_within
  taken_within := η.taken_within
/-- The type at these parameters and indices. -/
def kind (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) : Expr ζ ℓ n := η.kindIn le_rfl levels ps s is
/-- A case, given its parameters and what it holds. -/
def made (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n := η.madeIn le_rfl levels ps case held
/-- A value taken apart, with premises that take what a case holds in its order. -/
def taken (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := η.takenIn le_rfl levels ps into motive shown s is of
/-- What a value of a type of one case holds, each taken of it. -/
def parts (η : Realised t ζ) (case : t.Case) (of : Expr ζ ℓ n) : Fin (t.size case) → Expr ζ ℓ n := fun place => .proj (η.place case place) of
def kinds (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) : t.Kinds ζ ℓ := fun _ => kind η levels
variable {η : Realised t ζ} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} {into : Metalean.Level ℓ} {motive of : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : t.Case} {held held' : Fin (t.size case) → Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n}
@[simp] theorem kind_subst : (kind η levels ps s is).subst σ = kind η levels (ps.comp σ) s (is.comp σ) := η.kind_given
@[simp] theorem made_subst : (made η levels ps case held).subst σ = made η levels (ps.comp σ) case fun place => (held place).subst σ := η.made_given
@[simp] theorem taken_subst {motive : Fin t.sorts → Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} : (taken η levels ps into motive shown s is of).subst σ = taken η levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s (is.comp σ) (of.subst σ) := η.taken_given
/-- Each of its types is one there where it is given the same. -/
structure Realised.Kinded (η : Realised t ζ) (E : Env ζ) (text : t.Text ζ) : Prop where
  kind_same {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels} → E[Γ] ⊢ kind η levels ps s is ≡ kind η levels ps' s is' : .sort t.level{levels}
/-- One of its types and the cases of that are such there: each case is one where it is given the same, and what it is given is what it holds. -/
structure Realised.MadeAt (η : Realised t ζ) (E : Env ζ) (text : t.Text ζ) (s : Fin t.sorts) : Prop where
  made_same {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {one : Fin (t.cases s)} {held held' : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} : E[Γ] ⊢ ok → E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} → Fits E Γ text (kinds η levels) levels ps ⟨s, one⟩ held held' →
    E[Γ] ⊢ made η levels ps ⟨s, one⟩ held ≡ made η levels ps' ⟨s, one⟩ held' : kind η levels ps s (text.targets levels ps ⟨s, one⟩ (others held))
  made_inverted {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} {A : Expr ζ ℓ n} : E[Γ] ⊢ ok → E[Γ] ⊢ made η levels ps ⟨s, one⟩ held : A → E[Γ] ⊢ ps ⊣ text.params{levels} ∧ Fits E Γ text (kinds η levels) levels ps ⟨s, one⟩ held held
  /-- Where two of the types are one, so is what each is given; and none is a function type. -/
  kind_inj {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels levels' : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {is is' : Subst ζ ℓ (t.indices s) n} : E[Γ] ⊢ ok → E[Γ] ⊢ kind η levels ps s is ≡ kind η levels' ps' s is' typ → levels = levels' ∧ E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels}
  kind_never {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ (t.indices s) n} {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : E[Γ] ⊢ ok → ¬ E[Γ] ⊢ kind η levels ps s is ≡ .forallE domain body typ
/-- All of them are. -/
structure Realised.Made (η : Realised t ζ) (E : Env ζ) (text : t.Text ζ) : Prop extends η.Kinded E text where
  each : ∀ s, η.MadeAt E text s
namespace Realised.Made
instance : CoeOut (η.Made E text) (η.Kinded E text) := ⟨toKinded⟩
theorem made_same (at_ : η.Made E text) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (fits : Fits E Γ text (kinds η levels) levels ps case held held') : E[Γ] ⊢ made η levels ps case held ≡ made η levels ps' case held' : kind η levels ps case.1 (text.targets levels ps case (others held)) := (at_.each case.1).made_same good params fits
theorem made_inverted (at_ : η.Made E text) {A : Expr ζ ℓ n} (good : E[Γ] ⊢ ok) (typed : E[Γ] ⊢ made η levels ps case held : A) : E[Γ] ⊢ ps ⊣ text.params{levels} ∧ Fits E Γ text (kinds η levels) levels ps case held held := (at_.each case.1).made_inverted good typed
theorem kind_inj (at_ : η.Made E text) {levels' : Fin t.levels → Metalean.Level ℓ} (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ kind η levels ps s is ≡ kind η levels' ps' s is' typ) : levels = levels' ∧ E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels} := (at_.each s).kind_inj good same
theorem kind_never (at_ : η.Made E text) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} (good : E[Γ] ⊢ ok) : ¬ E[Γ] ⊢ kind η levels ps s is ≡ .forallE domain body typ := (at_.each s).kind_never good
end Realised.Made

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
def called (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) : Expr ζ ℓ n := (type_word text η levels s).wkClosed.apps (Fin.append ps is)
def calls (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) : t.Kinds ζ ℓ := fun _ => called text η levels
@[simp] theorem called_subst : (called text η levels ps s is).subst σ = called text η levels (ps.comp σ) s (is.comp σ) := by rw [called, Expr.subst_apps, Expr.wkClosed_subst, called]; congr 1; exact Subst.append_comp ..
theorem kind_own (at_ : η.Kinded E text) (right : text.Right E) : E[(text.all s){levels}] ⊢ kind η levels (text.own s).1 s (text.own s).2 : .sort t.level{levels} := at_.kind_same (by
  rw [show Fin.append (text.own s).1 (text.own s).2 = Expr.var from Fin.append_castAdd_natAdd (f := Expr.var)]; exact var_fits (all_right right))
theorem type_typed (at_ : η.Kinded E text) (right : text.Right E) : E[.nil] ⊢ type_word text η levels s : (text.all s){levels}.pi (.sort t.level{levels}) := closed_typed (all_right right) (kind_own at_ right)
theorem called_is (at_ : η.Kinded E text) (right : text.Right E) (fit : E[Γ] ⊢ Fin.append ps is ⊣ (text.all s){levels}) : E[Γ] ⊢ called text η levels ps s is ≡ kind η levels ps s is : .sort t.level{levels} := by
  have := closed_applied (all_right right) (kind_own (η := η) at_ right) fit
  rwa [kind_subst, show Subst.comp (text.own s).1 (Fin.append ps is) = ps from funext fun p => Fin.append_left _ _ p, show Subst.comp (text.own s).2 (Fin.append ps is) = is from funext fun i => Fin.append_right _ _ i] at this
/-- The values of other types that stand before a place, seen from there. -/
def seen (n : Nat) (case : t.Case) (place : Nat) : Subst ζ ℓ (t.fields case) (n + place) := fun before => if low : (at_field before).val < place then .var ⟨n + (at_field before).val, by omega⟩ else .prop
/-- The type of what stands at a place, given the parameters and the values of other types before it. -/
def Text.lying (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) {case : t.Case} (xs : Subst ζ ℓ (t.fields case) n) (place : Fin (t.size case)) : Expr ζ ℓ n :=
  match t.turn case place with
  | .inl field => text.lies levels ps xs field
  | .inr own => text.branch (calls text η levels) levels ps xs own
theorem lying_field {xs : Subst ζ ℓ (t.fields case) n} (field : Fin (t.fields case)) : text.lying η levels ps xs (at_field field) = text.lies levels ps xs field := by
  unfold Text.lying; rw [show t.turn case (at_field field) = .inl field from (t.turn case).apply_symm_apply _]
theorem lying_own {xs : Subst ζ ℓ (t.fields case) n} (own : Fin (t.holds case)) : text.lying η levels ps xs (at_own own) = text.branch (calls text η levels) levels ps xs own := by
  unfold Text.lying; rw [show t.turn case (at_own own) = .inr own from (t.turn case).apply_symm_apply _]
/-- The type of what stands at a place, over the parameters and all before it. -/
def Text.entry (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) (place : Fin (t.size case)) : Expr ζ ℓ (t.params + place) := text.lying η levels (fun p => .var (p.castAdd _)) (seen _ case place) place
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
def Text.entries (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Ctx ζ ℓ t.params (t.params + t.size case) := .ofEntries (text.entry η levels case)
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
theorem branch_same (at_ : η.Kinded E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) {xs : Subst ζ ℓ (t.fields case) n} (own : Fin (t.holds case)) (early : ∀ before : Fin (t.fields case), before.val < t.ahead case own → E[Γ] ⊢ xs before : text.lies levels ps xs before) : E[Γ] ⊢ text.branch (calls text η levels) levels ps xs own ≡ text.branch (kinds η levels) levels ps xs own typ :=
  have ⟨good_, fit⟩ := aims_fit right good params own early
  .ofDefEq (pi_same good_ (called_is at_ right fit)).choose_spec
/-- What is given at the type as a word is given at the type, and back. -/
theorem Fits.kind (at_ : η.Kinded E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (calls text η levels) levels ps case held held') : Fits E Γ text (Branching.kinds η levels) levels ps case held held' := fits.retyped fun own => branch_same at_ right good params own fun before _ => (fits.others before).left
theorem Fits.called (at_ : η.Kinded E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (Branching.kinds η levels) levels ps case held held') : Fits E Γ text (Branching.calls text η levels) levels ps case held held' := fits.retyped fun own => (branch_same at_ right good params own fun before _ => (fits.others before).left).symm
/-- Each of them has the type of its place. -/
theorem Fits.lying (fits : Fits E Γ text (Branching.calls text η levels) levels ps case held held') (place : Fin (t.size case)) : E[Γ] ⊢ held place ≡ held' place : text.lying η levels ps (Branching.others held) place :=
  places (motive := fun place => E[Γ] ⊢ held place ≡ held' place : text.lying η levels ps (Branching.others held) place) (fun field => lying_field (η := η) field ▸ fits.others field) (fun own => lying_own (η := η) own ▸ fits.owns own) place
/-- All a case holds, wherever its parameters are. -/
def Text.held_at (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) {k : Nat} (lead : Subst ζ ℓ t.params k) : Ctx ζ ℓ k (k + t.size case) := Ctx.substN lead _ (text.entries η levels case)
theorem held_at_right (at_ : η.Kinded E text) (right : text.Right E) {k : Nat} {Δ : Ctx ζ ℓ 0 k} {lead : Subst ζ ℓ t.params k} (good : E[Δ] ⊢ ok) (fit : E[Δ] ⊢ lead ⊣ text.params{levels}) : E[Δ ++ text.held_at η levels case lead] ⊢ ok := by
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
def Text.whole (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Ctx ζ ℓ 0 (t.params + t.size case) := text.params{levels} ++ text.held_at η levels case .var
def case_word (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Expr ζ ℓ 0 :=
  (text.whole η levels case).lam (made η levels (fun p => .var (p.castAdd _)) case fun place => .var (place.natAdd _))
def case_type (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (case : t.Case) : Expr ζ ℓ 0 := (text.whole η levels case).pi (called text η levels (fun p => .var (p.castAdd _)) case.1 (text.targets levels (fun p => .var (p.castAdd _)) case (others fun place => .var (place.natAdd _))))
/-- A case given these. -/
def cased (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n := (case_word text η levels case).wkClosed.apps (Fin.append ps held)
@[simp] theorem cased_subst : (cased text η levels ps case held).subst σ = cased text η levels (ps.comp σ) case fun place => (held place).subst σ := by
  rw [cased, Expr.subst_apps, Expr.wkClosed_subst, cased]; congr 1; exact Subst.append_comp ..
theorem cased_wkN {k : Nat} : (cased text η levels ps case held).wkN k = cased text η levels (fun p => (ps p).wkN k) case fun place => (held place).wkN k := by
  rw [Expr.wkN_eq_subst, cased_subst]; exact congrArg₂ (fun ps held => cased text η levels ps case held) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
theorem whole_right (at_ : η.Made E text) (right : text.Right E) (case : t.Case) : E[text.whole η levels case] ⊢ ok := held_at_right at_ right (params_right right) (var_fits (params_right right))
theorem whole_fits : E[Γ] ⊢ Fin.append ps held ≡ Fin.append ps' held' ⊣ text.whole η levels case ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} ∧ Fits E Γ text (calls text η levels) levels ps case held held' := entries_fit (lead := .var)
theorem case_typed (at_ : η.Made E text) (right : text.Right E) (case : t.Case) : E[text.whole η levels case] ⊢ made η levels (fun p => .var (p.castAdd _)) case (fun place => .var (place.natAdd _)) : called text η levels (fun p => .var (p.castAdd _)) case.1 (text.targets levels (fun p => .var (p.castAdd _)) case (others fun place => .var (place.natAdd _))) := by
  have good := whole_right (levels := levels) at_ right case
  have fit := var_fits good
  rw [show (Expr.var : Subst ζ ℓ (t.params + t.size case) _) = Fin.append (fun p => .var (p.castAdd _)) fun place => .var (place.natAdd _) from (Fin.append_castAdd_natAdd (f := Expr.var)).symm] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  exact .defeqDF (called_is at_ right (targets_fit right params fits.others)).symm (at_.made_same good params (fits.kind at_ right good params))
theorem case_word_typed (at_ : η.Made E text) (right : text.Right E) (case : t.Case) : E[.nil] ⊢ case_word text η levels case : case_type text η levels case := closed_typed (whole_right at_ right case) (case_typed at_ right case)
theorem cased_is (at_ : η.Made E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (kinds η levels) levels ps case held held) : E[Γ] ⊢ cased text η levels ps case held ≡ made η levels ps case held : kind η levels ps case.1 (text.targets levels ps case (others held)) := by
  have := closed_applied (whole_right at_ right case) (case_typed (η := η) at_ right case) (whole_fits.mpr ⟨params, fits.called at_ right good params⟩)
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
def asked (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Fin t.sorts → Expr ζ ℓ n) (case : t.Case) : Expr ζ ℓ n :=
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
theorem asked_subst : (asked text η levels ps motive case).subst σ = asked text η levels (ps.comp σ) (fun s => (motive s).subst σ) case := by
  have vars : ∀ place : Fin (t.size case), (Expr.var (place.natAdd n) : Expr ζ ℓ (n + t.size case)).subst (σ.liftN _) = .var (place.natAdd m) := fun place => Subst.liftN_var σ place
  have lead : Subst.comp (fun p => (ps p).wkN (t.size case)) (σ.liftN _) = fun p => ((ps.comp σ) p).wkN _ := funext fun p => away
  have motive_ : (fun s => ((motive s).wkN (t.size case)).subst (σ.liftN _)) = fun s => ((motive s).subst σ).wkN _ := funext fun _ => away
  rw [asked, Ctx.pi_subst, Ctx.pi_subst, Ctx.ofTypes_substN, asked]
  refine congrArg₂ Ctx.pi (congrArg₂ Ctx.pi ?_ (congrArg Ctx.ofTypes (funext fun own => ?_))) (Ctx.substN_substN ..)
  · rw [away, due_subst, cased_subst, lead, motive_, funext vars]
  · rw [hoped_subst, lead, motive_, funext vars]
/-- What of these types may be taken apart into this level: they lie in no Prop, or are one type that has no case, or one that holds nothing but proofs, or is a proposition and holds nothing; and into Prop all. -/
def Text.Opens (text : t.Text ζ) (into : Metalean.Level ℓ) : Prop := into = .zero ∨ t.above = false ∧ (∀ case place, text.rank case place ≤ t.level) ∧ (Metalean.Level.one ≤ t.level ∨ (t.sorts = 1 ∧ ∀ s, t.cases s = 0) ∨ t.lone = true ∨ t.bare = true)
/-- What a value is taken apart with: what is to be shown, and what shows it at each case. -/
structure Takes (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) : Prop where
  allowed : text.Opens into
  params : E[Γ] ⊢ ps ⊣ text.params{levels}
  what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)
  shows : ∀ case, E[Γ] ⊢ shown case : asked text η levels ps motive case
theorem fits_wkN {k m : Nat} {Δ : Ctx ζ ℓ 0 m} {xs : Subst ζ ℓ m n} {Ξ : Ctx ζ ℓ n (n + k)} (fit : E[Γ] ⊢ xs ⊣ Δ) : E[Γ ++ Ξ] ⊢ (fun p => (xs p).wkN k) ⊣ Δ := fun p => by
  have := (fit p).wkN (Δ := Ξ)
  rw [Expr.wkN_eq_subst ((Ctx.get _ _).subst _), Expr.subst_subst, show (xs.comp fun v => Expr.var (Ren.wkN k v)) = fun p => (xs p).wkN k from funext fun p => (Expr.wkN_eq_subst _ _).symm] at this
  exact this
theorem asked_wkN {k : Nat} : (asked text η levels ps motive case).wkN k = asked text η levels (fun p => (ps p).wkN k) (fun s => (motive s).wkN k) case := by
  rw [Expr.wkN_eq_subst, asked_subst]; exact congrArg₂ (asked text η levels · · case) (funext fun p => (Expr.wkN_eq_subst _ _).symm) (funext fun s => (Expr.wkN_eq_subst _ _).symm)
theorem goal_wkN {k : Nat} : (text.claims levels ps into s (kind η levels)).wkN k = text.claims levels (fun p => (ps p).wkN k) into s (kind η levels) := by
  rw [Expr.wkN_eq_subst, claims_subst (type := fun {_} => kind η levels) kind_subst]; exact congrArg (text.claims levels · into s _) (funext fun p => (Expr.wkN_eq_subst _ _).symm)
theorem liftN_append {k count : Nat} {ps : Subst ζ ℓ count n} : ps.liftN k = Fin.append (fun p => (ps p).wkN k) fun place => .var (place.natAdd n) := funext fun v => by
  induction v using Fin.addCases with
  | left p => rw [Fin.append_left]; exact Subst.liftN_castAdd ..
  | right i => rw [Fin.append_right]; exact Subst.liftN_var ..
variable {shown : t.Case → Expr ζ ℓ n}
/-- A value of the type itself that a case holds, taken apart for all it is a function of. -/
def onward (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ ℓ n) (shown : t.Case → Expr ζ ℓ n) {case : t.Case} (held : Fin (t.size case) → Expr ζ ℓ n) (own : Fin (t.holds case)) : Expr ζ ℓ n :=
  (text.arms levels ps (others held) own).lam (taken η levels (fun p => (ps p).wkN _) into (fun s => (motive s).wkN _) (fun case => (shown case).wkN _) (t.of case own) (text.aims levels ps (others held) own) (reached (held (at_own own)) _))
/-- What stands for these types does as they do there: besides, what is taken apart alike is the same, and computes at each case; and of a type of one case what is taken of a value fits the case, is what the case was given, and where it holds none of the types makes up the value. -/
structure Realised.Stands (η : Realised t ζ) (E : Env ζ) (text : t.Text ζ) : Prop extends η.Made E text where
  right : text.Right E
  taken_same {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} {s : Fin t.sorts} {is is' : Subst ζ ℓ (t.indices s) n} {of of' : Expr ζ ℓ n} : E[Γ] ⊢ ok → Takes E Γ text η levels ps into motive shown → E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps is' ⊣ (text.all s){levels} → E[Γ] ⊢ of ≡ of' : kind η levels ps s is →
    E[Γ] ⊢ taken η levels ps into motive shown s is of ≡ taken η levels ps into motive shown s is' of' : .app ((motive s).apps is) of
  taken_computes {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ ℓ n} {shown : t.Case → Expr ζ ℓ n} {case : t.Case} {held : Fin (t.size case) → Expr ζ ℓ n} : E[Γ] ⊢ ok → Takes E Γ text η levels ps into motive shown → Fits E Γ text (kinds η levels) levels ps case held held →
    E[Γ] ⊢ taken η levels ps into motive shown case.1 (text.targets levels ps case (others held)) (made η levels ps case held) ≡ ((shown case).apps held).apps (onward text η levels ps into motive shown held) : text.due levels ps motive case held (made η levels ps case held)
  parts_fit {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {case : t.Case} {is : Subst ζ ℓ (t.indices case.1) n} {of of' : Expr ζ ℓ n} : E[Γ] ⊢ ok → t.single case.1 = true → E[Γ] ⊢ ps ⊣ text.params{levels} → E[Γ] ⊢ of ≡ of' : kind η levels ps case.1 is →
    Fits E Γ text (kinds η levels) levels ps case (parts η case of) (parts η case of')
  parts_compute {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {case : t.Case} {held : Fin (t.size case) → Expr ζ ℓ n} : E[Γ] ⊢ ok → t.single case.1 = true → E[Γ] ⊢ ps ⊣ text.params{levels} → Fits E Γ text (kinds η levels) levels ps case held held → ∀ place, ∃ T, E[Γ] ⊢ parts η case (made η levels ps case held) place ≡ held place : T
  parts_make {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {case : t.Case} {is : Subst ζ ℓ (t.indices case.1) n} {of : Expr ζ ℓ n} : E[Γ] ⊢ ok → t.lone = true → E[Γ] ⊢ ps ⊣ text.params{levels} → E[Γ] ⊢ of : kind η levels ps case.1 is →
    E[Γ] ⊢ of ≡ made η levels ps case (parts η case of) : kind η levels ps case.1 is

/-! ### Its recursor, a function of its parameters, of what is to be shown, of what shows it at each case, of the indices and of a value -/

theorem fits_vars {k : Nat} {Δ : Ctx ζ ℓ 0 (n + k)} (good : E[Δ] ⊢ ok) : E[Δ] ⊢ Fin.append (fun p => .var (p.castAdd k)) (fun place => .var (place.natAdd n)) ⊣ Δ := by
  rw [show Fin.append (fun p => .var (p.castAdd k)) (fun place => .var (place.natAdd n)) = (Expr.var : Subst ζ ℓ (n + k) _) from Fin.append_castAdd_natAdd (f := Expr.var)]; exact var_fits good
theorem comp_wkN {k : Nat} : ps.comp (fun p => (.var (p.castAdd k) : Expr ζ ℓ (n + k))) = fun p => (ps p).wkN _ := funext fun _ => (Expr.wkN_eq_subst _ _).symm
/-- What shows it at a case is a proposition or a type. -/
theorem asked_right (at_ : η.Made E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : ∀ s, E[Γ] ⊢ motive s : text.claims levels ps into s (kind η levels)) (case : t.Case) : ∃ u, E[Γ] ⊢ asked text η levels ps motive case : .sort u := by
  have good_ := held_at_right (levels := levels) (case := case) at_.toKinded right good params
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
  have body := (claims_given (type := fun {_} => kind η levels) kind_subst (what_ _) (targets_fit right params_ fits_.others) (cased_is at_ right good_ params_ fits_)).left.wkN (Δ := Ctx.ofTypes (text.hoped levels (fun p => (ps p).wkN _) (fun s => (motive s).wkN _) case fun place => .var (place.natAdd n)))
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
theorem claims_same (at_ : η.Made E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) : ∃ l, E[Γ] ⊢ text.claims levels ps into s (called text η levels) ≡ text.claims levels ps into s (kind η levels) : .sort l := by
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
def Text.goals (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + t.sorts) :=
  text.params{levels} ++ Ctx.ofTypes fun s => text.claims levels .var into s (called text η levels)
/-- What they are, as binders. -/
def shared (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + t.sorts + t.total) :=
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
theorem shared_takes (at_ : η.Stands E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.Opens into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : Takes E Γ text η levels all.leads into all.goal all.shows := by
  obtain ⟨params, what, minors⟩ := shared_fits.mp fit
  exact ⟨allowed, params, fun s => .defeqDF (claims_same at_.toMade right good params).choose_spec (what s), minors⟩
theorem shared_right (at_ : η.Stands E text) (right : text.Right E) : E[shared text η levels into] ⊢ ok := by
  have params := params_right (levels := levels) right
  have good : E[text.goals η levels into] ⊢ ok := TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun s => ⟨_, trivial, (claims_same (η := η) (into := into) at_.toMade right params (var_fits params)).choose_spec.left⟩) params
  obtain ⟨first, what⟩ := goals_fit.mp (var_fits good)
  refine TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun at_' => ?_) good
  obtain ⟨u, lies⟩ := asked_right (motive := fun s => .var (s.natAdd _)) at_.toMade right good first (into := into) (fun s => .defeqDF (claims_same at_.toMade right good first).choose_spec (what s)) (t.flat.symm at_')
  exact ⟨u, trivial, lies⟩
/-- What the recursor of a type takes: the shared, its indices and a value there. -/
def taking (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (s : Fin t.sorts) : Ctx ζ ℓ 0 (t.params + t.sorts + t.total + t.indices s + 1) :=
  (shared text η levels into ++ text.spots levels (Shares.leads (t := t) .var) s).snoc (called text η levels (fun p => (Shares.leads (t := t) .var p).wkN _) s fun i => .var (i.natAdd _))
/-- The recursor of a type: a value of it taken apart. -/
def recursor (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (s : Fin t.sorts) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Shares.within (t := t) .var (t.indices s)
  (taking text η levels into s).lam (taken η levels all.leads into all.goal all.shows s (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)))
def recursor_type (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (s : Fin t.sorts) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Shares.within (t := t) .var (t.indices s)
  (taking text η levels into s).pi (.app ((all.goal s).apps fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)))
variable {all : Shares t ζ ℓ n}
/-- What it takes fits place by place. -/
theorem taking_fits (at_ : η.Stands E text) (right : text.Right E) : E[Γ] ⊢ row all is of ⊣ taking text η levels into s ↔ E[Γ] ⊢ all ⊣ shared text η levels into ∧ E[Γ] ⊢ Fin.append all.leads is ⊣ (text.all s){levels} ∧ E[Γ] ⊢ of : kind η levels all.leads s is := by
  have value : (called text η levels (fun p => (Shares.leads (t := t) (.var : Shares t ζ ℓ _) p).wkN _) s fun i => .var (i.natAdd _)).subst (Fin.append all is) = called text η levels all.leads s is := by
    rw [called_subst]; exact congrArg₂ (called text η levels · s ·) (funext fun p => wkN_append) (funext fun i => Fin.append_right _ _ i)
  rw [taking, fits_more, show Fin.init (row all is of) = Fin.append all is from funext row_early, show (row all is of) (Fin.last _) = of from row_last, value]
  constructor
  · rintro ⟨early, last⟩
    have shared_ : E[Γ] ⊢ all ⊣ shared text η levels into := fun p => by
      have := early (p.castAdd _); rwa [Ctx.get_append, wkN_append, Fin.append_left] at this
    obtain ⟨_, spots⟩ := (spots_behind (lead := Shares.leads (t := t) .var) (shared_fits.mp shared_).1).mp early
    exact ⟨shared_, spots, .defeqDF (called_is at_.toMade right spots) last⟩
  · rintro ⟨shared_, spots, last⟩
    exact ⟨(spots_behind (lead := Shares.leads (t := t) .var) (shared_fits.mp shared_).1).mpr ⟨shared_, spots⟩, .defeqDF (called_is at_.toMade right spots).symm last⟩
theorem taking_right (at_ : η.Stands E text) (right : text.Right E) : E[taking text η levels into s] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ right
  obtain ⟨good_, fit⟩ := spots_right (s := s) right good (shared_fits.mp (var_fits good)).1
  exact good_.snoc ⟨_, (called_is at_.toMade right fit).left⟩
theorem recursor_body (at_ : η.Stands E text) (right : text.Right E) (allowed : text.Opens into) :
    E[taking text η levels into s] ⊢ taken η levels (Shares.within (t := t) .var (t.indices s)).leads into (Shares.within (t := t) .var (t.indices s)).goal (Shares.within (t := t) .var (t.indices s)).shows s (fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) :
      .app (((Shares.within (t := t) .var (t.indices s)).goal s).apps fun i => .var (i.natAdd _).castSucc) (.var (Fin.last _)) := by
  have good := taking_right (s := s) (levels := levels) (into := into) at_ right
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
  exact at_.taken_same good (shared_takes at_ right good allowed shared_) spots last
theorem recursor_typed (at_ : η.Stands E text) (right : text.Right E) (allowed : text.Opens into) : E[.nil] ⊢ recursor text η levels into s : recursor_type text η levels into s :=
  closed_typed (taking_right at_ right) (recursor_body at_ right allowed)
/-- The recursor given the shared, indices and a value there. -/
def again (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (s : Fin t.sorts) (is : Subst ζ ℓ (t.indices s) n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := (recursor text η levels into s).wkClosed.apps (row all is of)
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
theorem recursor_applied (at_ : η.Stands E text) (right : text.Right E) (allowed : text.Opens into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (spots : E[Γ] ⊢ Fin.append all.leads is ⊣ (text.all s){levels}) (of_ : E[Γ] ⊢ of : kind η levels all.leads s is) :
    E[Γ] ⊢ again text η levels into all s is of ≡ taken η levels all.leads into all.goal all.shows s is of : .app ((all.goal s).apps is) of := by
  have first := closed_applied (taking_right at_ right) (recursor_body (levels := levels) at_ right allowed) ((taking_fits at_ right).mpr ⟨fit, spots, of_⟩)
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
def fed (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (case : t.Case) (held : Fin (t.size case) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  ((all.shows case).apps held).apps fun own => (text.arms levels all.leads (others held) own).lam (again text η levels into (fun p => (all p).wkN _) (t.of case own) (text.aims levels all.leads (others held) own) (reached (held (at_own own)) _))
theorem fed_subst : (fed text η levels into all case held).subst σ = fed text η levels into (all.comp σ) case fun place => (held place).subst σ := by
  rw [fed, Expr.subst_apps, Expr.subst_apps, fed]; congr 1; funext own; rw [Ctx.lam_subst, arms_subst, again_subst, aims_subst, reached_subst, show Subst.comp (fun p => (all p).wkN _) (σ.liftN _) = fun p => ((all.comp σ) p).wkN _ from funext fun p => away]; rfl
/-- What the rule at a case is in: the shared, and what the case holds. -/
def beside (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : t.Case) : Ctx ζ ℓ 0 (t.params + t.sorts + t.total + t.size case) := shared text η levels into ++ text.held_at η levels case (Shares.leads (t := t) .var)
/-- What the recursor computes to at a case. -/
def rule (text : t.Text ζ) (η : Realised t ζ) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : t.Case) : Expr ζ ℓ 0 :=
  (beside text η levels into case).lam (fed text η levels into (fun p => .var (p.castAdd _)) case fun place => .var (place.natAdd _))
theorem beside_fits : E[Γ] ⊢ Fin.append all held ⊣ beside text η levels into case ↔ E[Γ] ⊢ all ⊣ shared text η levels into ∧ Fits E Γ text (calls text η levels) levels all.leads case held held := entries_fit (lead := Shares.leads (t := t) .var)
theorem beside_right (at_ : η.Stands E text) (right : text.Right E) : E[beside text η levels into case] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ right
  exact held_at_right at_.toMade right good (shared_fits.mp (var_fits good)).1
/-- A value taken apart at a case is what shows it there, given the recursor at each value of the type itself. -/
theorem fed_again (at_ : η.Stands E text) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.Opens into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kinds η levels) levels all.leads case held held) :
    E[Γ] ⊢ taken η levels all.leads into all.goal all.shows case.1 (text.targets levels all.leads case (others held)) (made η levels all.leads case held) ≡ fed text η levels into all case held : text.due levels all.leads all.goal case held (made η levels all.leads case held) := by
  have takes := shared_takes at_ right good allowed fit
  have first := at_.taken_computes good takes fits
  have next := asked_given (takes.shows case) (fits.called at_.toMade right good takes.params) fun own => by
    obtain ⟨far, spots⟩ := aims_fit right good takes.params own fun before _ => fits.others before
    have inner := (TeleWF.of_append far.teleWF).2
    rw [Tele.nil_append] at inner
    exact (Ctx.lam_congr inner (recursor_applied (all := fun p => (all p).wkN _) at_ right allowed (fits_wkN fit) spots (reached_same far (fits.owns own)))).symm
  exact first.trans ((next.left.uniqTy sane good first.right).conv next)
/-- A rule given these is that. -/
theorem rule_is (at_ : η.Stands E text) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.Opens into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (fits : Fits E Γ text (kinds η levels) levels all.leads case held held) :
    ∃ A, E[Γ] ⊢ (rule text η levels into case).wkClosed.apps (Fin.append all held) ≡ fed text η levels into all case held : A := by
  have good_ := beside_right (levels := levels) (into := into) (case := case) at_ right
  have fit_ := fits_vars good_
  obtain ⟨early, late⟩ := beside_fits.mp fit_
  have inner := (fed_again at_ sane right good_ allowed early (late.kind at_.toMade right good_ (shared_fits.mp early).1)).right
  have := closed_applied good_ inner (beside_fits.mpr ⟨fit, fits.called at_.toMade right good (shared_fits.mp fit).1⟩)
  rw [fed_subst] at this
  have lead : Subst.comp (fun p : Fin (t.params + t.sorts + t.total) => (.var (p.castAdd (t.size case)) : Expr ζ ℓ _)) (Fin.append all held) = all := funext fun p => Fin.append_left _ _ p
  have rest : (fun place : Fin (t.size case) => (Expr.var (place.natAdd (t.params + t.sorts + t.total)) : Expr ζ ℓ _).subst (Fin.append all held)) = held := funext fun p => Fin.append_right _ _ p
  rw [lead, rest] at this
  exact ⟨_, this⟩
/-- The recursor computes at each case as its rule does, both given the shared and all the case holds. -/
theorem recursor_computes (at_ : η.Stands E text) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.Opens into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) {is : Subst ζ ℓ (t.indices case.1) n} (fits : Fits E Γ text (kinds η levels) levels all.leads case held held)
    (spots : E[Γ] ⊢ Fin.append all.leads is ≡ Fin.append all.leads (text.targets levels all.leads case (others held)) ⊣ (text.all case.1){levels}) (major : E[Γ] ⊢ of ≡ made η levels all.leads case held : kind η levels all.leads case.1 is) :
    ∃ A, E[Γ] ⊢ again text η levels into all case.1 is of ≡ (rule text η levels into case).wkClosed.apps (Fin.append all held) : A := by
  have one := recursor_applied at_ right allowed fit (fun v => (spots v).left) major.left
  have two := at_.taken_same good (shared_takes at_ right good allowed fit) spots major
  have three := fed_again at_ sane right good allowed fit fits
  obtain ⟨_, four⟩ := rule_is at_ sane right good allowed fit fits
  have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
  exact ⟨_, join one (join two (join three four.symm))⟩

/-! ### Its words given lists, as terms are -/

theorem called_never (at_ : η.Stands E text) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ Fin.append ps is ⊣ (text.all s){levels}) (domain body) : ¬ E[Γ] ⊢ called text η levels ps s is ≡ .forallE domain body typ := fun same =>
  at_.kind_never good ((TypeEq.ofDefEq (called_is at_.toMade right fit).symm).trans same)
theorem listed_append {one other : List (Expr ζ ℓ n)} {count more : Nat} (long : one.length = count) : (listed (one ++ other) : Subst ζ ℓ (count + more) n) = Fin.append (listed one) (listed other) := funext fun place => by
  subst long
  induction place using Fin.addCases with
  | left place => rw [Fin.append_left]; exact congrArg (·.getD .prop) (List.getElem?_append_left place.isLt)
  | right place => rw [Fin.append_right]; exact congrArg (·.getD .prop) ((List.getElem?_append_right (Nat.le_add_right _ _)).trans (congrArg (other[·]?) (Nat.add_sub_cancel_left _ _)))
/-- The parameters and what a case holds, in a list. -/
def list_leads (case : t.Case) (arguments : List (Expr ζ ℓ n)) : Subst ζ ℓ t.params n := fun p => (listed (count := t.params + t.size case) arguments) (p.castAdd _)
def list_held (case : t.Case) (arguments : List (Expr ζ ℓ n)) : Fin (t.size case) → Expr ζ ℓ n := fun place => (listed (count := t.params + t.size case) arguments) (place.natAdd _)
/-- A case given what makes no function of it is given all its parameters and all it holds, and these fit. -/
theorem case_given (at_ : η.Stands E text) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (never : ∀ domain body, ¬ E[Γ] ⊢ A ≡ .forallE domain body typ) (typed : E[Γ] ⊢ (case_word text η levels case).wkClosed.appList arguments : A) :
    arguments.length = t.params + t.size case ∧ (case_word text η levels case).wkClosed.appList arguments = cased text η levels (list_leads case arguments) case (list_held case arguments) ∧
      E[Γ] ⊢ list_leads case arguments ⊣ text.params{levels} ∧ Fits E Γ text (kinds η levels) levels (list_leads case arguments) case (list_held case arguments) (list_held case arguments) := by
  have function_ := closed_anywhere (Γ := Γ) (case_word_typed (η := η) (levels := levels) at_.toMade right case)
  have split : ∀ xs : Subst ζ ℓ (t.params + t.size case) n, xs = Fin.append (fun p => xs (p.castAdd _)) fun place => xs (place.natAdd _) := fun xs => (Fin.append_castAdd_natAdd (f := xs)).symm
  obtain ⟨all, is, fit, _⟩ := closed_given sane good function_ never (fun xs fit => by
    rw [split xs] at fit ⊢
    obtain ⟨params, fits⟩ := whole_fits.mp fit
    rw [called_subst, targets_subst, lead_given]
    exact called_never at_ right good (targets_fit right params fun field => by
      rw [show Subst.comp (others fun place : Fin (t.size case) => (Expr.var (place.natAdd t.params) : Expr ζ ℓ _)) (Fin.append (fun p => xs (p.castAdd _)) fun place => xs (place.natAdd _)) = others fun place => xs (place.natAdd _) from funext fun f => Fin.append_right _ _ (at_field f)]
      exact fits.others field)) typed
  rw [split (listed arguments)] at fit
  obtain ⟨params, fits⟩ := whole_fits.mp fit
  exact ⟨all, is.trans (congrArg _ (split _)), params, fits.kind at_.toMade right good params⟩
/-- The recursor given a case computes as its rule does, given the shared and what the case holds. The levels and parameters the case is given are those the recursor is, and the indices those of the case. -/
theorem recursor_given (at_ : η.Stands E text) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.Opens into) {others_ : Fin t.levels → Metalean.Level ℓ} {before spots parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = t.params + t.sorts + t.total) (indices_ : spots.length = t.indices case.1) (count : fields.length = t.size case)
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
  have function_ := closed_anywhere (Γ := Γ) (recursor_typed (s := case.1) (η := η) (levels := levels) at_ right allowed)
  obtain ⟨fit, _⟩ := closed_inverted sane good function_ typed
  obtain ⟨shared_, spots_, major⟩ := (taking_fits at_ right).mp fit
  have leads := (shared_fits.mp shared_).1
  obtain ⟨all_long, major_is, params, fits⟩ := case_given (levels := others_) at_ sane right good (fun _ _ => at_.kind_never good) major
  have params_long : parameters.length = t.params := by rw [List.length_append] at all_long; omega
  revert major_is params fits
  have held_is : list_held case (parameters ++ fields) = fun place : Fin (t.size case) => (before ++ fields)[t.params + t.sorts + t.total + place.val]?.getD .prop := funext fun place => by
    change (parameters ++ fields)[t.params + place.val]?.getD .prop = _
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), long, params_long, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  generalize list_held case (parameters ++ fields) = held at held_is
  generalize list_leads case (parameters ++ fields) = ps
  intro major_is params fits
  rw [major_is] at major typed ⊢
  have cased_ := cased_is at_.toMade right good params fits
  obtain ⟨rfl, given_⟩ := at_.kind_inj good (cased_.left.uniqTy sane good major)
  have params_ : E[Γ] ⊢ ps ≡ all.leads ⊣ text.params{others_} := (all_are.mp given_).1
  have both := at_.made_same good params_ fits
  have fits' : Fits E Γ text (kinds η others_) others_ all.leads case held held := (at_.made_inverted good both.right).2
  have moved := (cased_.left.uniqTy sane good major).conv (cased_.trans both)
  -- so its indices are those the recursor is given
  have indices_same := (at_.kind_inj good (moved.right.uniqTy sane good (at_.made_same good leads fits'))).2
  have ruled : (rule text η others_ into case).wkClosed.appList (before ++ fields) = (rule text η others_ into case).wkClosed.apps (Fin.append all held) := by
    rw [listed_fits (count := t.params + t.sorts + t.total + t.size case) (by rw [List.length_append]; omega), listed_append long]
    refine congrArg (fun held => Expr.apps _ (Fin.append all held)) (funext fun place => ?_)
    rw [held_is]; change _ = (before ++ fields)[_]?.getD Expr.prop
    rw [List.getElem?_append_right (by omega), long, Nat.add_sub_cancel_left]; rfl
  obtain ⟨_, computes⟩ := recursor_computes at_ sane right good allowed shared_ fits' indices_same moved
  rw [ruled]
  exact (computes.left.uniqTy sane good typed).conv computes
#print axioms recursor_given
/-- Where a type has no indices, those are what they may. -/
theorem no_spots (single : t.single s = true) : is = is' := funext fun i => absurd i.isLt (by have := (of_decide_eq_true single).2.2; omega)
/-- A value of a type of one case that holds none of these types is the case, given what is taken of it. -/
theorem eta_cased (at_ : η.Stands E text) (good : E[Γ] ⊢ ok) (lone : t.lone = true) (case : t.Case) {is : Subst ζ ℓ (t.indices case.1) n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind η levels ps case.1 is) :
    E[Γ] ⊢ of ≡ cased text η levels ps case (parts η case of) : kind η levels ps case.1 is := by
  have single := Text.lone_single lone case.1
  have cased_ := cased_is at_.toMade at_.right good params (at_.parts_fit good single params of_)
  rw [show text.targets levels ps case (others (parts η case of)) = is from no_spots single] at cased_
  exact (at_.parts_make good lone params of_).trans cased_.symm
end Branching
end Language.Kernel
