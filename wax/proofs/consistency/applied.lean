/- Closed functions of MetaLean that take what a context holds: what they are given, and what they are then. -/
import chains
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
/-- What a context holds and one value more. -/
theorem fits_more {Δ : Ctx ζ ℓ 0 k} {t : Expr ζ ℓ k} {xs : Subst ζ ℓ (k + 1) n} : E[Γ] ⊢ xs ⊣ Δ.snoc t ↔ E[Γ] ⊢ Fin.init xs ⊣ Δ ∧ E[Γ] ⊢ xs (Fin.last k) : t.subst (Fin.init xs) := by
  have is : xs = Subst.extend (Fin.init xs) (xs (Fin.last k)) := (Fin.snoc_init_self xs).symm
  constructor
  · intro fit
    have wk : ∀ e : Expr ζ ℓ k, e.wk.subst xs = e.subst (Fin.init xs) := fun e => by rw [is, Expr.wk_subst_extend]; congr 1; simp [Subst.extend]
    refine ⟨fun v => ?_, ?_⟩
    · have := fit v.castSucc
      rwa [Ctx.get_castSucc, wk] at this
    · have := fit (Fin.last k)
      rwa [Ctx.get_last, wk] at this
  · rintro ⟨fit, last⟩
    rw [is]; exact SubstEq.extend last fit
/-- A closed function given what it takes is its body at that. -/
theorem closed_applied {Δ : Ctx ζ ℓ 0 k} {e T : Expr ζ ℓ k} (whole : E[Δ] ⊢ ok) (typed : E[Δ] ⊢ e : T) {xs : Subst ζ ℓ k n} (fit : E[Γ] ⊢ xs ⊣ Δ) : E[Γ] ⊢ (Δ.lam e).wkClosed.apps xs ≡ e.subst xs : T.subst xs := by
  induction Δ with
  | nil =>
    have := typed.substitution fit
    rw [Expr.apps_zero]
    change E[Γ] ⊢ Expr.wkClosed e ≡ _ : _
    rw [← Expr.subst_closed e xs]; exact this
  | snoc Δ t ih =>
    have .snoc whole ⟨_, t_⟩ := whole
    obtain ⟨_, T_⟩ := typed.regular
    obtain ⟨early, last⟩ := fits_more.mp fit
    have first := ih whole (.lamDF t_ T_ T_ typed typed) early
    rw [Expr.subst, Expr.subst] at first
    have second := (typed.substitution (early.lift ⟨_, t_⟩)).beta_inst last
    have joined := (first.app last).trans second
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift, show Subst.extend (Fin.init xs) (xs (Fin.last _)) = xs from Fin.snoc_init_self xs] at joined
    rw [Expr.apps_last]; exact joined
/-- What a closed function is given, where the whole has a type, is what it takes. -/
theorem closed_inverted (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {Δ : Ctx ζ ℓ 0 k} {T : Expr ζ ℓ k} {f : Expr ζ ℓ n} (function_ : E[Γ] ⊢ f : (Δ.pi T).wkClosed) {xs : Subst ζ ℓ k n} {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ f.apps xs : A) :
    E[Γ] ⊢ xs ⊣ Δ ∧ E[Γ] ⊢ f.apps xs : T.subst xs := by
  induction Δ generalizing A with
  | nil => exact ⟨fun v => v.elim0, by rw [Expr.apps_zero, Expr.subst_closed]; exact function_⟩
  | snoc Δ t ih =>
    rw [Expr.apps_last] at typed ⊢
    obtain ⟨_, _, inner, last_, _⟩ := Defeq.app_inv typed
    obtain ⟨early, there⟩ := ih (T := .forallE t T) function_ inner
    rw [Expr.subst] at there
    have last := (((inner.uniqTy sane good there).forallE_inj sane good).1).conv last_
    refine ⟨fits_more.mpr ⟨early, last⟩, ?_⟩
    have := there.app last
    rw [Expr.inst_subst_lift] at this
    exact (congrArg (fun given => Defeq E Γ _ _ (T.subst given)) (Fin.snoc_init_self xs)).mp this
/-- A closed function has its type wherever it is named. -/
theorem closed_typed {Δ : Ctx ζ ℓ 0 k} {e T : Expr ζ ℓ k} (whole : E[Δ] ⊢ ok) (typed : E[Δ] ⊢ e : T) : E[.nil] ⊢ Δ.lam e : Δ.pi T := by
  have := Ctx.lam_congr (Γ := .nil) (Δ := Δ) (P := fun _ => True) whole.teleWF (by rw [Tele.nil_append]; exact typed)
  exact this
theorem closed_anywhere {e T : Expr ζ ℓ 0} (typed : E[.nil] ⊢ e : T) : E[Γ] ⊢ e.wkClosed : T.wkClosed := by
  rw [← Expr.subst_closed e (fun v => v.elim0), ← Expr.subst_closed T (fun v => v.elim0)]
  exact typed.substitution fun v => v.elim0
/-- Two types under the same binders are equal once what is in them is. -/
theorem pi_same {m : Nat} {Δ : Ctx ζ ℓ n m} {one other : Expr ζ ℓ m} {l : Metalean.Level ℓ} (whole : E[Γ ++ Δ] ⊢ ok) (same : E[Γ ++ Δ] ⊢ one ≡ other : .sort l) : ∃ l, E[Γ] ⊢ Δ.pi one ≡ Δ.pi other : .sort l := by
  induction Δ generalizing l with
  | nil => exact ⟨l, same⟩
  | snoc Δ t ih =>
    have .snoc whole ⟨_, t_⟩ := whole
    exact ih whole (.forallEDF t_ same same)
theorem appList_apps {f : Expr ζ ℓ n} : ∀ {args : List (Expr ζ ℓ n)}, f.appList args = f.apps fun i : Fin args.length => args[i] := fun {args} => by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton early last ih =>
    rw [appList_snoc, ih]
    have : ∀ {count : Nat} (is : (early ++ [last]).length = count + 1), f.apps (fun i : Fin (early ++ [last]).length => (early ++ [last])[i]) = (f.apps fun i : Fin count => (early ++ [last])[i.val]'(by omega)).app ((early ++ [last])[count]'(by omega)) := by
      intro count is
      have general : ∀ {k : Nat} (same : k = count + 1) (g : Fin k → Expr ζ ℓ n), f.apps g = (f.apps fun i : Fin count => g ⟨i.val, by omega⟩).app (g ⟨count, by omega⟩) := by rintro _ rfl g; exact Expr.apps_last f g
      exact general is _
    rw [this (count := early.length) (by simp)]
    congr 1
    · congr 1; funext i; simp [List.getElem_append_left i.isLt]
    · simp
/-- A function given a list is given it place by place. -/
theorem appList_fits {f : Expr ζ ℓ n} {count : Nat} {args : List (Expr ζ ℓ n)} {xs : Fin count → Expr ζ ℓ n} (long : args.length = count) (same : ∀ place : Fin count, args[place.val]? = some (xs place)) : f.appList args = f.apps xs := by
  subst long
  rw [appList_apps]
  refine congrArg _ (funext fun place => ?_)
  have := same place
  rw [List.getElem?_eq_getElem place.isLt] at this
  exact Option.some.inj this
/-- A closed function given less than it takes is a function still. -/
theorem closed_fewer (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {Δ : Ctx ζ ℓ 0 k} : ∀ {T : Expr ζ ℓ k} {f A : Expr ζ ℓ n} {args : List (Expr ζ ℓ n)}, E[Γ] ⊢ f : (Δ.pi T).wkClosed → E[Γ] ⊢ f.appList args : A → args.length < k → ∃ domain body, E[Γ] ⊢ A ≡ .forallE domain body typ := by
  induction Δ with
  | nil => exact fun _ _ low => absurd low (Nat.not_lt_zero _)
  | @snoc k Δ t ih =>
    intro T f A args function_ typed low
    by_cases less : args.length < k
    · exact ih (T := .forallE t T) function_ typed less
    · have long : args.length = k := by omega
      have is := appList_fits (f := f) (xs := fun place : Fin k => args[place.val]'(long ▸ place.isLt)) long fun place => List.getElem?_eq_getElem _
      rw [is] at typed
      exact ⟨_, _, typed.uniqTy sane good (closed_inverted sane good (T := .forallE t T) function_ typed).2⟩
/-- What a list of parameters is, place by place. -/
def listed {count : Nat} (args : List (Expr ζ ℓ n)) : Subst ζ ℓ count n := fun place => args[place.val]?.getD .prop
theorem listed_fits {f : Expr ζ ℓ n} {count : Nat} {args : List (Expr ζ ℓ n)} (long : args.length = count) : f.appList args = f.apps (listed (count := count) args) :=
  appList_fits long fun place => by rw [listed, List.getElem?_eq_getElem (long ▸ place.isLt)]; rfl
/-- What a closed function is given, where neither the whole nor what it gives is a function, is all it takes. -/
theorem closed_given (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {Δ : Ctx ζ ℓ 0 k} {T : Expr ζ ℓ k} {f A : Expr ζ ℓ n} {args : List (Expr ζ ℓ n)} (function_ : E[Γ] ⊢ f : (Δ.pi T).wkClosed) (never : ∀ domain body, ¬ E[Γ] ⊢ A ≡ .forallE domain body typ) (gives : ∀ xs, E[Γ] ⊢ xs ⊣ Δ → ∀ domain body, ¬ E[Γ] ⊢ T.subst xs ≡ .forallE domain body typ) (typed : E[Γ] ⊢ f.appList args : A) :
    args.length = k ∧ f.appList args = f.apps (listed (count := k) args) ∧ E[Γ] ⊢ (listed args : Subst ζ ℓ k n) ⊣ Δ ∧ E[Γ] ⊢ f.appList args : T.subst (listed args) := by
  have enough : ¬ args.length < k := fun low => let ⟨_, _, same⟩ := closed_fewer sane good function_ typed low; never _ _ same
  have all : args.length = k := by
    by_contra more
    have split := (List.take_append_drop k args).symm
    rw [split, appList_append] at typed
    obtain ⟨_, first⟩ := appList_head typed
    rw [listed_fits (count := k) (f := f) (by simp; omega)] at first typed
    obtain ⟨fit, given_⟩ := closed_inverted sane good function_ first
    have := congrArg List.length (Chain.stuck sane good (gives _ fit) given_ typed)
    simp at this; omega
  rw [listed_fits all] at typed ⊢
  obtain ⟨fit, given_⟩ := closed_inverted sane good function_ typed
  exact ⟨all, rfl, fit, given_⟩
/-- A function given a list, the last apart where there is one more. -/
theorem listed_held {f : Expr ζ ℓ n} {count : Nat} {more : Bool} {args : List (Expr ζ ℓ n)} (long : args.length = count + more.toNat) : f.appList args = if more then (f.apps (listed (count := count) args)).app (args[count]?.getD .prop) else f.apps (listed (count := count) args) := by
  cases more with
  | false => exact listed_fits long
  | true => rw [listed_fits (count := count + 1) long, Expr.apps_last]; rfl
end Language.Kernel
