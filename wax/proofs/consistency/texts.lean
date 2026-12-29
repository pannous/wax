/- The texts in MetaLean: a type with a case for the empty text and one for each letter put before a text, and the joining and the comparing of two texts as functions of it. -/
import chains
namespace Language.Kernel
open Metalean

/-! ### What is given and taken -/

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
/-- A function's type, whose result is of one type whatever it is given. -/
def arrow (domain result : Expr ζ ℓ n) : Expr ζ ℓ n := .forallE domain result.wk
@[simp] theorem arrow_subst {domain result : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (arrow domain result).subst σ = arrow (domain.subst σ) (result.subst σ) := by simp only [arrow, Expr.subst, Expr.wk_subst_lift]
theorem arrow_wk {domain result : Expr ζ ℓ n} : (arrow domain result).wk = arrow domain.wk result.wk := by simp only [← Expr.subst_wk, arrow_subst]
theorem arrow_is {one two three : Expr ζ ℓ n} : arrow one (arrow two three) = .forallE one (.forallE two.wk three.wk.wk) := by rw [arrow, arrow_wk, arrow]
theorem arrow_typed {domain result : Expr ζ ℓ n} {u v : Metalean.Level ℓ} (d_ : E[Γ] ⊢ domain : .sort u) (r_ : E[Γ] ⊢ result : .sort v) : E[Γ] ⊢ arrow domain result : .sort (u.imax v) := .forallEDF d_ (r_.wk domain) (r_.wk domain)
theorem lambda_typed {domain : Expr ζ ℓ n} {body type : Expr ζ ℓ (n + 1)} {u : Metalean.Level ℓ} (d_ : E[Γ] ⊢ domain : .sort u) (b_ : E[Γ.snoc domain] ⊢ body : type) : E[Γ] ⊢ .lam domain body : .forallE domain type := by
  obtain ⟨_, t_⟩ := b_.regular; exact .lamDF d_ t_ t_ b_ b_
theorem arrow_app {domain result f a : Expr ζ ℓ n} (f_ : E[Γ] ⊢ f : arrow domain result) (a_ : E[Γ] ⊢ a : domain) : E[Γ] ⊢ .app f a : result := by
  have := f_.app a_; rwa [Expr.inst_wk] at this
theorem arrow_same {domain result f f' a a' : Expr ζ ℓ n} (f_ : E[Γ] ⊢ f ≡ f' : arrow domain result) (a_ : E[Γ] ⊢ a ≡ a' : domain) : E[Γ] ⊢ .app f a ≡ .app f' a' : result := by
  have := f_.app a_; rwa [Expr.inst_wk] at this
theorem lambda_computes {domain result a : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} (b_ : E[Γ.snoc domain] ⊢ body : result.wk) (a_ : E[Γ] ⊢ a : domain) : E[Γ] ⊢ .app (.lam domain body) a ≡ body.inst a : result := by
  have := b_.beta_inst a_; rwa [Expr.inst_wk] at this

namespace Chain
variable {chain : Chain} {η : Head ζ (.inductive chain.sig)} {levels : Fin chain.levels → Metalean.Level ℓ} {into : Metalean.Level ℓ} {type start of : Expr ζ ℓ n} {step : Fin chain.cases → Expr ζ ℓ n}

/-! ### A value taken apart into one type -/

/-- What it comes to at a case that holds nothing, and at one that holds a value: a function of that value and of what that comes to. -/
def fold (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (type start : Expr ζ ℓ n) (step : Fin chain.cases → Expr ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  taken η levels into (.lam (kind η levels) type.wk) (fun case => if chain.holds case then step case else start) of
@[simp] theorem fold_subst {σ : Subst ζ ℓ n m} : (fold η levels into type start step of).subst σ = fold η levels into (type.subst σ) (start.subst σ) (fun case => (step case).subst σ) (of.subst σ) := by
  simp only [fold, taken_subst, Expr.subst, kind_subst, Expr.wk_subst_lift, apply_ite (Expr.subst σ)]
/-- What a value is folded with. -/
structure Folds (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive chain.sig)) (levels : Fin chain.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (type start : Expr ζ ℓ n) (step : Fin chain.cases → Expr ζ ℓ n) : Prop where
  large : (chain.block ζ).LargeElim E
  lies : E[Γ] ⊢ type : .sort into
  start : E[Γ] ⊢ start : type
  step : ∀ case, chain.holds case = true → E[Γ] ⊢ step case : arrow (kind η levels) (arrow type type)
theorem always_applied (_ : (E.get η).block = chain.block ζ) (type_ : E[Γ] ⊢ type : .sort into) (of_ : E[Γ] ⊢ of : kind η levels) : E[Γ] ⊢ .app (.lam (kind η levels) type.wk) of ≡ type : .sort into := by
  have := lambda_computes (result := .sort into) (type_.wk (kind η levels)) of_
  rwa [Expr.inst_wk] at this
theorem always_wk : (Expr.lam (kind η levels) type.wk).wk = .lam (kind η levels) type.wk.wk := by rw [← Expr.subst_wk, Expr.subst, kind_subst, Expr.wk_subst_lift, Expr.subst_wk]
theorem Folds.takes (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (folds : Folds E Γ η levels into type start step) : Takes E Γ η levels into (.lam (kind η levels) type.wk) fun case => if chain.holds case then step case else start where
  allowed := .inl folds.large
  what := lambda_typed (kind_typed at_) (folds.lies.wk _)
  minors := fun case => by
    have k_ := kind_typed (E := E) (Γ := Γ) (η := η) (levels := levels) at_
    unfold asks
    split
    · next holds =>
      have t_ := folds.lies.wk (kind η levels)
      have good_ := good.snoc ⟨_, k_⟩
      have one := always_applied (levels := levels) (of := .var (Fin.last n)) at_ t_ (by simpa only [kind_wk] using k_.varLast)
      have two := fun {A : Expr ζ ℓ (n + 1)} {u} (lies : E[Γ.snoc (kind η levels)] ⊢ A : .sort u) => always_applied (levels := levels) at_ (t_.wk A) (made_congruent at_ sane (good_.snoc ⟨_, lies⟩) (case := case) (held := fun _ => .var (Fin.last n).castSucc) (held' := fun _ => .var (Fin.last n).castSucc) (levels := levels) fun _ => by
        have := (k_.varLast).wk A; simpa only [var_wk, kind_wk] using this)
      simp only [always_wk]
      have whole := Defeq.forallEDF k_ (.forallEDF one (two one.left) (two one.right)) (.forallEDF one (two one.left) (two one.right))
      have step_ := folds.step case holds
      rw [arrow, arrow_wk] at step_
      exact .defeqDF whole.symm step_
    · next holds => exact .defeqDF (always_applied at_ folds.lies (made_congruent at_ sane good fun i => (holds_none holds).elim i)).symm folds.start
theorem fold_typed (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (folds : Folds E Γ η levels into type start step) (of_ : E[Γ] ⊢ of : kind η levels) : E[Γ] ⊢ fold η levels into type start step of : type :=
  .defeqDF (always_applied at_ folds.lies of_) (taken_typed at_ (folds.takes at_ sane good) of_)
theorem fold_start (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (folds : Folds E Γ η levels into type start step) {case : Fin chain.cases} (holds : chain.holds case = false) {held : Fin (chain.holds case).toNat → Expr ζ ℓ n} :
    E[Γ] ⊢ fold η levels into type start step (made η levels case held) ≡ start : type := by
  have each : ∀ i, E[Γ] ⊢ held i : kind η levels := fun i => (holds_none (by simp [holds])).elim i
  have := Defeq.defeqDF (always_applied at_ folds.lies (made_congruent at_ sane good each)) (taken_computes at_ sane good (folds.takes at_ sane good) (.inl folds.large) each)
  rwa [Expr.apps_eq_self_of_zero (by rw [holds]; rfl), ite_eq_right (by simp [holds])] at this
theorem fold_step (at_ : (E.get η).block = chain.block ζ) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (folds : Folds E Γ η levels into type start step) {case : Fin chain.cases} (holds : chain.holds case = true) {held : Expr ζ ℓ n} (held_ : E[Γ] ⊢ held : kind η levels) :
    E[Γ] ⊢ fold η levels into type start step (made η levels case fun _ => held) ≡ .app (.app (step case) held) (fold η levels into type start step held) : type := by
  have := Defeq.defeqDF (always_applied at_ folds.lies (made_congruent at_ sane good fun _ => held_)) (taken_computes at_ sane good (folds.takes at_ sane good) (.inl folds.large) (case := case) fun _ => held_)
  have opened : ∀ {count : Nat}, count = 1 → ∀ f y : Expr ζ ℓ n, f.apps (Fin.interleave (fun _ : Fin count => held) fun _ => y) = (f.app held).app y := by rintro _ rfl f y; rfl
  rwa [opened (by rw [holds]; rfl), ite_eq_left holds] at this

/-! ### The type of the texts -/

/-- A case for the empty text, and one for each letter before a text. -/
def lettered (letters : Nat) : Chain := ⟨0, letters + 1, fun case => decide (case ≠ 0), .one⟩
variable {letters : Nat} {η : Head ζ (.inductive (lettered letters).sig)}
/-- The texts. -/
def texts (η : Head ζ (.inductive (lettered letters).sig)) : Expr ζ ℓ n := kind η nofun
/-- A letter before a text. -/
def before (η : Head ζ (.inductive (lettered letters).sig)) (letter : Fin letters) (rest : Expr ζ ℓ n) : Expr ζ ℓ n := made η nofun letter.succ fun _ => rest
/-- A text of these letters. -/
def spelled (η : Head ζ (.inductive (lettered letters).sig)) : List (Fin letters) → Expr ζ ℓ n
  | [] => made η nofun (0 : Fin (letters + 1)) fun _ => .prop
  | letter :: rest => before η letter (spelled η rest)
/-- What is done at each letter; the empty text is not among them. -/
def at_letter (step : Fin letters → Expr ζ ℓ n) : Fin (lettered letters).cases → Expr ζ ℓ n := Fin.cases (n := letters) .prop step
/-- A text taken apart into one type. -/
def told (η : Head ζ (.inductive (lettered letters).sig)) (into : Metalean.Level ℓ) (type start : Expr ζ ℓ n) (step : Fin letters → Expr ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := fold η nofun into type start (at_letter step) of
@[simp] theorem texts_subst {σ : Subst ζ ℓ n m} : (texts η).subst σ = texts η := kind_subst
@[simp] theorem texts_wk : (texts η : Expr ζ ℓ n).wk = texts η := kind_wk
@[simp] theorem before_subst {letter : Fin letters} {rest : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (before η letter rest).subst σ = before η letter (rest.subst σ) := made_subst
@[simp] theorem spelled_subst {σ : Subst ζ ℓ n m} : ∀ {text : List (Fin letters)}, (spelled η text).subst σ = spelled η text
  | [] => made_subst
  | _ :: rest => by rw [spelled, before_subst, spelled_subst, spelled]
@[simp] theorem told_subst {into : Metalean.Level ℓ} {type start of : Expr ζ ℓ n} {step : Fin letters → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} :
    (told η into type start step of).subst σ = told η into (type.subst σ) (start.subst σ) (fun letter => (step letter).subst σ) (of.subst σ) := by
  rw [told, fold_subst]; exact congrArg (fold η _ _ _ _ · _) (funext fun case => by cases case using Fin.cases <;> rfl)

variable (at_ : (E.get η).block = (lettered letters).block ζ) (sane : E ⊢ ok) {into : Metalean.Level ℓ} {type start of : Expr ζ ℓ n} {step : Fin letters → Expr ζ ℓ n}
include at_
theorem texts_typed : E[Γ] ⊢ texts η : .sort .one := kind_typed at_
include sane
theorem before_same (good : E[Γ] ⊢ ok) {letter : Fin letters} {rest rest' : Expr ζ ℓ n} (rest_ : E[Γ] ⊢ rest ≡ rest' : texts η) : E[Γ] ⊢ before η letter rest ≡ before η letter rest' : texts η := made_congruent at_ sane good fun _ => rest_
theorem spelled_typed (good : E[Γ] ⊢ ok) : ∀ {text : List (Fin letters)}, E[Γ] ⊢ spelled η text : texts η
  | [] => made_congruent at_ sane good fun i => i.elim0
  | _ :: _ => before_same at_ sane good (spelled_typed good)
/-- What a text is taken apart with: the type, what it comes to at the empty text, and at each letter a function of the rest and of what that comes to. -/
structure Tells (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive (lettered letters).sig)) (into : Metalean.Level ℓ) (type start : Expr ζ ℓ n) (step : Fin letters → Expr ζ ℓ n) : Prop where
  lies : E[Γ] ⊢ type : .sort into
  start : E[Γ] ⊢ start : type
  step : ∀ letter, E[Γ] ⊢ step letter : arrow (texts η) (arrow type type)
omit at_ sane in
theorem Tells.folds (tells : Tells E Γ η into type start step) : Folds E Γ η nofun into type start (at_letter step) where
  large := (lettered letters).large E (.inl fun _ => Nat.le_refl _)
  lies := tells.lies
  start := tells.start
  step := fun case holds => by
    cases case using Fin.cases with
    | zero => exact absurd holds (by simp [lettered])
    | succ letter => exact tells.step letter
theorem told_typed (good : E[Γ] ⊢ ok) (tells : Tells E Γ η into type start step) (of_ : E[Γ] ⊢ of : texts η) : E[Γ] ⊢ told η into type start step of : type := fold_typed at_ sane good tells.folds of_
theorem told_empty (good : E[Γ] ⊢ ok) (tells : Tells E Γ η into type start step) : E[Γ] ⊢ told η into type start step (spelled η []) ≡ start : type := fold_start at_ sane good tells.folds rfl
theorem told_letter (good : E[Γ] ⊢ ok) (tells : Tells E Γ η into type start step) {letter : Fin letters} {rest : Expr ζ ℓ n} (rest_ : E[Γ] ⊢ rest : texts η) :
    E[Γ] ⊢ told η into type start step (before η letter rest) ≡ .app (.app (step letter) rest) (told η into type start step rest) : type := fold_step at_ sane good tells.folds (case := letter.succ) (by simp [lettered]) rest_

/-! ### Two texts joined -/

omit at_ sane in
/-- A letter before what is made of the rest. -/
def again_before (η : Head ζ (.inductive (lettered letters).sig)) (letter : Fin letters) : Expr ζ ℓ n := .lam (texts η) (.lam (texts η) (before η letter (.var (Fin.last _))))
omit at_ sane in
/-- The second text, with each letter of the first before it. -/
def joining (η : Head ζ (.inductive (lettered letters).sig)) : Expr ζ ℓ n := .lam (texts η) (.lam (texts η) (told η .one (texts η) (.var (Fin.last _)) (again_before η) (.var (Fin.last _).castSucc)))
omit at_ sane in
@[simp] theorem again_before_subst {letter : Fin letters} {σ : Subst ζ ℓ n m} : (again_before η letter).subst σ = again_before η letter := by simp only [again_before, Expr.subst, texts_subst, before_subst, Subst.lift_last]
omit at_ sane in
@[simp] theorem joining_subst {σ : Subst ζ ℓ n m} : (joining η).subst σ = joining η := by simp only [joining, Expr.subst, texts_subst, told_subst, again_before_subst, Subst.lift_last, Subst.lift_castSucc, var_wk]
theorem again_before_typed (good : E[Γ] ⊢ ok) {letter : Fin letters} : E[Γ] ⊢ again_before η letter : arrow (texts η) (arrow (texts η) (texts η)) := by
  have t_ := texts_typed (Γ := Γ) at_
  have good_ := good.snoc ⟨_, t_⟩
  have t_' := texts_typed (Γ := Γ.snoc (texts η)) at_
  have inner := lambda_typed t_' (before_same at_ sane (good_.snoc ⟨_, t_'⟩) (letter := letter) (by simpa only [texts_wk] using t_'.varLast))
  simpa only [again_before, arrow_is, texts_wk] using lambda_typed t_ inner
theorem again_before_applied (good : E[Γ] ⊢ ok) {letter : Fin letters} {rest made : Expr ζ ℓ n} (rest_ : E[Γ] ⊢ rest : texts η) (made_ : E[Γ] ⊢ made : texts η) : E[Γ] ⊢ .app (.app (again_before η letter) rest) made ≡ before η letter made : texts η := by
  have t_ := texts_typed (Γ := Γ) at_
  have whole := arrow_app (arrow_app (again_before_typed at_ sane good (letter := letter)) rest_) made_
  have one := lambda_applied sane good (arrow_app (again_before_typed at_ sane good (letter := letter)) rest_)
  have two := arrow_same one made_
  have three := lambda_applied sane good two.right
  have whole := two.trans three
  simp only [Expr.inst, Expr.subst, before_subst, Subst.lift_last, Subst.extend_last] at whole
  exact whole
theorem joining_tells (good : E[Γ] ⊢ ok) (start_ : E[Γ] ⊢ start : texts η) : Tells E Γ η .one (texts η) start (again_before η) := ⟨texts_typed at_, start_, fun _ => again_before_typed at_ sane good⟩
theorem joining_typed (good : E[Γ] ⊢ ok) : E[Γ] ⊢ joining η : arrow (texts η) (arrow (texts η) (texts η)) := by
  have t_ := texts_typed (Γ := Γ) at_
  have good_ := good.snoc ⟨_, t_⟩
  have t_' := texts_typed (Γ := Γ.snoc (texts η)) at_
  have good_' := good_.snoc ⟨_, t_'⟩
  have last := t_'.varLast
  have first := t_.varLast.wk (texts η)
  simp only [texts_wk, var_wk] at last first
  simpa only [joining, arrow_is, texts_wk] using lambda_typed t_ (lambda_typed t_' (told_typed at_ sane good_' (joining_tells at_ sane good_' last) first))
theorem joining_applied (good : E[Γ] ⊢ ok) {one other : Expr ζ ℓ n} (one_ : E[Γ] ⊢ one : texts η) (other_ : E[Γ] ⊢ other : texts η) : E[Γ] ⊢ .app (.app (joining η) one) other ≡ told η .one (texts η) other (again_before η) one : texts η := by
  have first := lambda_applied sane good (arrow_app (joining_typed at_ sane good) one_)
  have two := arrow_same first other_
  have three := lambda_applied sane good two.right
  have whole := two.trans three
  simp only [Expr.inst, Expr.subst, texts_subst, told_subst, again_before_subst, Subst.lift_last, Subst.lift_castSucc, Subst.extend_last, Expr.wk_subst_extend, Expr.subst_id] at whole
  exact whole
/-- Two texts joined are the letters of the one and then those of the other. -/
theorem joining_computes (good : E[Γ] ⊢ ok) (one other : List (Fin letters)) : E[Γ] ⊢ .app (.app (joining η) (spelled η one)) (spelled η other) ≡ spelled η (one ++ other) : texts η := by
  have spelled_ := fun {text} => spelled_typed (η := η) at_ sane good (text := text)
  refine (joining_applied at_ sane good spelled_ spelled_).trans ?_
  have tells := joining_tells at_ sane good (spelled_ (text := other))
  induction one with
  | nil => exact told_empty at_ sane good tells
  | cons letter rest ih => exact (told_letter at_ sane good tells spelled_).trans ((again_before_applied at_ sane good spelled_ ih.left).trans (before_same at_ sane good ih))

/-! ### Two texts compared -/

omit at_ sane in
/-- The same whatever the letter, the rest and what is made of the rest are. -/
def whatever (η : Head ζ (.inductive (lettered letters).sig)) (type value : Expr ζ ℓ n) : Expr ζ ℓ n := .lam (texts η) (.lam type.wk value.wk.wk)
omit at_ sane in
@[simp] theorem whatever_subst {value : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (whatever η type value).subst σ = whatever η (type.subst σ) (value.subst σ) := by simp only [whatever, Expr.subst, texts_subst, Expr.wk_subst_lift]
omit sane in
theorem whatever_typed {value : Expr ζ ℓ n} (type_ : E[Γ] ⊢ type : .sort into) (value_ : E[Γ] ⊢ value : type) : E[Γ] ⊢ whatever η type value : arrow (texts η) (arrow type type) := by
  simpa only [whatever, arrow_is] using lambda_typed (texts_typed at_) (lambda_typed (type_.wk (texts η)) ((value_.wk (texts η)).wk type.wk))
theorem whatever_applied (good : E[Γ] ⊢ ok) {value rest made : Expr ζ ℓ n} (type_ : E[Γ] ⊢ type : .sort into) (value_ : E[Γ] ⊢ value : type) (rest_ : E[Γ] ⊢ rest : texts η) (made_ : E[Γ] ⊢ made : type) : E[Γ] ⊢ .app (.app (whatever η type value) rest) made ≡ value : type := by
  have first := lambda_applied sane good (arrow_app (whatever_typed at_ type_ value_) rest_)
  have two := arrow_same first made_
  have three := lambda_applied sane good two.right
  have whole := two.trans three
  simp only [Expr.inst, Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.subst_id] at whole
  exact whole
omit at_ sane in
/-- A text taken apart into one type, as a function of the text. -/
def matching (η : Head ζ (.inductive (lettered letters).sig)) (into : Metalean.Level ℓ) (type start : Expr ζ ℓ n) (step : Fin letters → Expr ζ ℓ n) : Expr ζ ℓ n := .lam (texts η) (told η into type.wk start.wk (fun letter => (step letter).wk) (.var (Fin.last _)))
omit at_ sane in
@[simp] theorem matching_subst {σ : Subst ζ ℓ n m} : (matching η into type start step).subst σ = matching η into (type.subst σ) (start.subst σ) fun letter => (step letter).subst σ := by simp only [matching, Expr.subst, texts_subst, told_subst, Expr.wk_subst_lift, Subst.lift_last]
omit at_ sane in
theorem Tells.wk (tells : Tells E Γ η into type start step) (A : Expr ζ ℓ n) : Tells E (Γ.snoc A) η into type.wk start.wk fun letter => (step letter).wk := ⟨tells.lies.wk A, tells.start.wk A, fun letter => by simpa only [arrow_wk, texts_wk] using (tells.step letter).wk A⟩
theorem matching_typed (good : E[Γ] ⊢ ok) (tells : Tells E Γ η into type start step) : E[Γ] ⊢ matching η into type start step : arrow (texts η) type := by
  have t_ := texts_typed (Γ := Γ) at_
  exact lambda_typed t_ (told_typed at_ sane (good.snoc ⟨_, t_⟩) (tells.wk _) (by simpa only [texts_wk] using t_.varLast))
theorem matching_applied (good : E[Γ] ⊢ ok) (tells : Tells E Γ η into type start step) (of_ : E[Γ] ⊢ of : texts η) : E[Γ] ⊢ .app (matching η into type start step) of ≡ told η into type start step of : type := by
  have whole := lambda_applied sane good (arrow_app (matching_typed at_ sane good tells) of_)
  simp only [Expr.inst, told_subst, Expr.wk_subst_extend, Expr.subst_id, Expr.subst, Subst.extend_last] at whole
  exact whole
omit at_ sane in
/-- What the second text is taken apart with after a letter of the first: at the same letter the rests are compared, by `same`. -/
def next_compared (η : Head ζ (.inductive (lettered letters).sig)) (truth no same : Expr ζ ℓ n) (letter other : Fin letters) : Expr ζ ℓ n := if letter = other then .lam (texts η) (.lam truth.wk (.app same.wk.wk (.var (Fin.last _).castSucc))) else whatever η truth no
omit at_ sane in
/-- At a letter of the first text, given what compares the rest of it: a function of the second. -/
def letter_compared (η : Head ζ (.inductive (lettered letters).sig)) (into : Metalean.Level ℓ) (truth no : Expr ζ ℓ n) (letter : Fin letters) : Expr ζ ℓ n :=
  .lam (texts η) (.lam (arrow (texts η) truth.wk) (matching η into truth.wk.wk no.wk.wk (next_compared η truth.wk.wk no.wk.wk (.var (Fin.last _)) letter)))
omit at_ sane in
/-- Whether two texts are the same, for a type of truths in this level and its two. -/
def comparing (η : Head ζ (.inductive (lettered letters).sig)) (into : Metalean.Level ℓ) (truth yes no : Expr ζ ℓ n) : Expr ζ ℓ n :=
  matching η (.imax .one into) (arrow (texts η) truth) (matching η into truth yes fun _ => whatever η truth no) (letter_compared η into truth no)
variable {truth yes no same : Expr ζ ℓ n} {letter other : Fin letters}
omit at_ sane in
@[simp] theorem next_compared_subst {σ : Subst ζ ℓ n m} : (next_compared η truth no same letter other).subst σ = next_compared η (truth.subst σ) (no.subst σ) (same.subst σ) letter other := by
  unfold next_compared; split <;> simp only [Expr.subst, texts_subst, whatever_subst, Expr.wk_subst_lift, Subst.lift_castSucc, Subst.lift_last, var_wk]
omit at_ sane in
@[simp] theorem letter_compared_subst {σ : Subst ζ ℓ n m} : (letter_compared η into truth no letter).subst σ = letter_compared η into (truth.subst σ) (no.subst σ) letter := by
  simp only [letter_compared, Expr.subst, texts_subst, arrow_subst, matching_subst, next_compared_subst, Expr.wk_subst_lift, Subst.lift_last]
omit at_ sane in
@[simp] theorem comparing_subst {σ : Subst ζ ℓ n m} : (comparing η into truth yes no).subst σ = comparing η into (truth.subst σ) (yes.subst σ) (no.subst σ) := by simp only [comparing, matching_subst, arrow_subst, texts_subst, whatever_subst, letter_compared_subst]
variable (truth_ : E[Γ] ⊢ truth : .sort into)
include truth_
omit sane in
theorem next_compared_typed (no_ : E[Γ] ⊢ no : truth) (same_ : E[Γ] ⊢ same : arrow (texts η) truth) : E[Γ] ⊢ next_compared η truth no same letter other : arrow (texts η) (arrow truth truth) := by
  unfold next_compared
  split
  · have t_ := texts_typed (Γ := Γ) at_
    have first := t_.varLast.wk truth.wk
    have same_' := (same_.wk (texts η)).wk truth.wk
    simp only [texts_wk, var_wk, arrow_wk] at first same_'
    simpa only [arrow_is] using lambda_typed t_ (lambda_typed (truth_.wk (texts η)) (arrow_app same_' first))
  · exact whatever_typed at_ truth_ no_
theorem next_compared_applied (good : E[Γ] ⊢ ok) (no_ : E[Γ] ⊢ no : truth) (same_ : E[Γ] ⊢ same : arrow (texts η) truth) {rest made : Expr ζ ℓ n} (rest_ : E[Γ] ⊢ rest : texts η) (made_ : E[Γ] ⊢ made : truth) :
    E[Γ] ⊢ .app (.app (next_compared η truth no same letter other) rest) made ≡ if letter = other then .app same rest else no : truth := by
  have typed := next_compared_typed (letter := letter) (other := other) at_ truth_ no_ same_
  unfold next_compared at typed ⊢
  split at typed
  · next is =>
    rw [ite_eq_left is]
    have first := lambda_applied sane good (arrow_app typed rest_)
    have two := arrow_same first made_
    have three := lambda_applied sane good two.right
    have whole := two.trans three
    simp only [Expr.inst, Expr.subst, Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.subst_id, Subst.lift_castSucc, Subst.extend_last] at whole
    simpa only [ite_eq_left is] using whole
  · next is => simpa only [ite_eq_right is] using whatever_applied at_ sane good truth_ no_ rest_ made_
omit sane in
theorem letter_compared_tells (no_ : E[Γ] ⊢ no : truth) (same_ : E[Γ] ⊢ same : arrow (texts η) truth) : Tells E Γ η into truth no (next_compared η truth no same letter) := ⟨truth_, no_, fun _ => next_compared_typed at_ truth_ no_ same_⟩
omit sane in
theorem function_typed : E[Γ] ⊢ arrow (texts η) truth : .sort (.imax .one into) := arrow_typed (texts_typed at_) truth_
theorem letter_compared_typed (good : E[Γ] ⊢ ok) (no_ : E[Γ] ⊢ no : truth) : E[Γ] ⊢ letter_compared η into truth no letter : arrow (texts η) (arrow (arrow (texts η) truth) (arrow (texts η) truth)) := by
  have t_ := texts_typed (Γ := Γ) at_
  have good_ := good.snoc ⟨_, t_⟩
  have f_ := function_typed at_ (truth_.wk (texts η))
  have good_' := good_.snoc ⟨_, f_⟩
  have last := f_.varLast
  have t_' := (truth_.wk (texts η)).wk (arrow (texts η) truth.wk)
  have n_' := (no_.wk (texts η)).wk (arrow (texts η) truth.wk)
  simp only [arrow_wk, texts_wk] at last
  have := lambda_typed t_ (lambda_typed f_ (matching_typed at_ sane good_' (letter_compared_tells (letter := letter) at_ t_' n_' last)))
  rw [arrow_is]
  simpa only [letter_compared, arrow_wk, texts_wk] using this
theorem letter_compared_applied (good : E[Γ] ⊢ ok) (no_ : E[Γ] ⊢ no : truth) (same_ : E[Γ] ⊢ same : arrow (texts η) truth) {rest : Expr ζ ℓ n} (rest_ : E[Γ] ⊢ rest : texts η) :
    E[Γ] ⊢ .app (.app (letter_compared η into truth no letter) rest) same ≡ matching η into truth no (next_compared η truth no same letter) : arrow (texts η) truth := by
  have first := lambda_applied sane good (arrow_app (letter_compared_typed (letter := letter) at_ sane truth_ good no_) rest_)
  have two := arrow_same first same_
  have three := lambda_applied sane good two.right
  have whole := two.trans three
  simp only [Expr.inst, matching_subst, next_compared_subst, Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.subst_id, Expr.subst, Subst.lift_last, Subst.extend_last] at whole
  exact whole
variable (yes_ : E[Γ] ⊢ yes : truth) (no_ : E[Γ] ⊢ no : truth)
include yes_ no_
omit sane in
theorem end_tells : Tells E Γ η into truth yes fun _ => whatever η truth no := ⟨truth_, yes_, fun _ => whatever_typed at_ truth_ no_⟩
theorem comparing_tells (good : E[Γ] ⊢ ok) : Tells E Γ η (.imax .one into) (arrow (texts η) truth) (matching η into truth yes fun _ => whatever η truth no) (letter_compared η into truth no) :=
  ⟨function_typed at_ truth_, matching_typed at_ sane good (end_tells at_ truth_ yes_ no_), fun _ => letter_compared_typed at_ sane truth_ good no_⟩
theorem comparing_typed (good : E[Γ] ⊢ ok) : E[Γ] ⊢ comparing η into truth yes no : arrow (texts η) (arrow (texts η) truth) := matching_typed at_ sane good (comparing_tells at_ sane truth_ yes_ no_ good)
/-- Two texts compared give the one truth where they are the same, and the other where not. -/
theorem comparing_computes (good : E[Γ] ⊢ ok) (one other : List (Fin letters)) : E[Γ] ⊢ .app (.app (comparing η into truth yes no) (spelled η one)) (spelled η other) ≡ if one = other then yes else no : truth := by
  have spelled_ := fun {text} => spelled_typed (η := η) at_ sane good (text := text)
  have tells := comparing_tells at_ sane truth_ yes_ no_ good
  have ends := end_tells at_ truth_ yes_ no_
  refine (arrow_same (matching_applied at_ sane good tells spelled_) spelled_).trans ?_
  induction one generalizing other with
  | nil =>
    refine (arrow_same (told_empty at_ sane good tells) spelled_).trans ((matching_applied at_ sane good ends spelled_).trans ?_)
    cases other with
    | nil => exact told_empty at_ sane good ends
    | cons letter rest => rw [ite_eq_right nofun]; exact (told_letter at_ sane good ends spelled_).trans (whatever_applied at_ sane good truth_ no_ spelled_ (told_typed at_ sane good ends spelled_))
  | cons letter rest ih =>
    have same_ := told_typed at_ sane good tells (spelled_ (text := rest))
    have nexts := letter_compared_tells (letter := letter) at_ truth_ no_ same_
    refine (arrow_same ((told_letter at_ sane good tells spelled_).trans (letter_compared_applied at_ sane truth_ good no_ same_ spelled_)) spelled_).trans ((matching_applied at_ sane good nexts spelled_).trans ?_)
    cases other with
    | nil => simpa using told_empty at_ sane good nexts
    | cons other rest' =>
      refine ((told_letter at_ sane good nexts spelled_).trans (next_compared_applied at_ sane truth_ good no_ same_ spelled_ (told_typed at_ sane good nexts spelled_))).trans ?_
      by_cases is : letter = other
      · simpa [is] using ih rest'
      · simpa [is] using no_
end Chain

/-! ### The letters of a text -/

/-- As many letters as Unicode has places. -/
def letters : Nat := 0x110000
def letter_at (letter : Char) : Fin letters := ⟨letter.toNat, by have : letter.toNat.IsValidChar := letter.isValidChar_val; simp only [Nat.IsValidChar] at this; simp only [letters]; omega⟩
def letters_of (text : String) : List (Fin letters) := text.toList.map letter_at
theorem letters_joined {one other : String} : letters_of (one ++ other) = letters_of one ++ letters_of other := by simp [letters_of]
theorem letters_same {one other : String} : letters_of one = letters_of other ↔ one = other := by
  have : Function.Injective letter_at := fun one other same => Char.toNat_inj.mp (Fin.mk.inj same)
  rw [letters_of, letters_of, this.list_map.eq_iff, String.toList_inj]
#print axioms Chain.joining_computes
#print axioms Chain.comparing_computes
end Language.Kernel
