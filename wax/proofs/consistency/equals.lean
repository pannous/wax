/- The equality of MetaLean, `Eq`, as functions of what they take: that two values of a type are equal, that one is itself, and what is carried along an equality from one to the other. -/
import applied
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain
namespace Equals
variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
def args (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) (T a : Expr ζ ℓ n) : IndArgs ζ ℓ n Eq.sig := ⟨η, ![l], ![T, a], nofun⟩
def kind (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) (T a b : Expr ζ ℓ n) : Expr ζ ℓ n := (args η l T a).ind 0 ![b]
def itself (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) (T a : Expr ζ ℓ n) : Expr ζ ℓ n := (args η l T a).ctor 0 0 (fun i => i.elim0) fun i => i.elim0
def elimination (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) (T a P m : Expr ζ ℓ n) : Eliminator ζ ℓ n Eq.sig := ⟨args η l T a, nofun, nofun, nofun, into, fun _ => P, fun _ _ => m, fun _ _ j => j.elim0⟩
def carried (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) (T a P m b h : Expr ζ ℓ n) : Expr ζ ℓ n := (elimination η l into T a P m).apply 0 ![b] h
variable {η : Head ζ (.inductive Eq.sig)} {l into : Metalean.Level ℓ} {T T' a a' b b' P P' m₁ m₂ h h' : Expr ζ ℓ n}
theorem none_is {α : Fin 0 → Sort*} {f g : (i : Fin 0) → α i} : f = g := funext fun i => i.elim0
theorem one_subst {σ : Subst ζ ℓ n m} {b : Expr ζ ℓ n} : (fun i => (![b] i : Expr ζ ℓ n).subst σ) = ![b.subst σ] := by funext i; obtain rfl := Fin.eq_zero i; rfl
theorem args_subst {σ : Subst ζ ℓ n m} : (args η l T a).subst σ = args η l (T.subst σ) (a.subst σ) := by
  simp only [args, IndArgs.subst]; congr 1
  · funext i; match i with | 0 => rfl | 1 => rfl
  · exact none_is
@[simp] theorem kind_subst {σ : Subst ζ ℓ n m} : (kind η l T a b).subst σ = kind η l (T.subst σ) (a.subst σ) (b.subst σ) := by
  rw [kind, IndArgs.ind_subst, args_subst]; exact congrArg _ one_subst
@[simp] theorem itself_subst {σ : Subst ζ ℓ n m} : (itself η l T a).subst σ = itself η l (T.subst σ) (a.subst σ) := by
  rw [itself, IndArgs.ctor_subst, args_subst]; exact congrArg₂ _ none_is none_is
theorem elimination_subst {σ : Subst ζ ℓ n m} : (elimination η l into T a P m₁).subst σ = elimination η l into (T.subst σ) (a.subst σ) (P.subst σ) (m₁.subst σ) := by
  simp only [elimination, Eliminator.subst, args_subst]; congr 1
  · exact none_is
  · exact none_is
  · funext _ _ j; exact j.elim0
@[simp] theorem carried_subst {σ : Subst ζ ℓ n m} : (carried η l into T a P m₁ b h).subst σ = carried η l into (T.subst σ) (a.subst σ) (P.subst σ) (m₁.subst σ) (b.subst σ) (h.subst σ) := by
  rw [carried, Eliminator.apply_subst, elimination_subst]; exact congrArg (fun f => Eliminator.apply _ _ f _) one_subst
theorem kind_wk : (kind η l T a b).wk = kind η l T.wk a.wk b.wk := by simp only [← Expr.subst_wk, kind_subst]
theorem args_same (at_ : (E.get η).block = Eq.block) (t : E[Γ] ⊢ T ≡ T' : .sort l) (a_ : E[Γ] ⊢ a ≡ a' : T) : E[Γ] ⊢ (args η l T a) ≡ (args η l T' a') args :=
  ⟨rfl, rfl, fun p => by
    rw [show (args η l T a).head = η from rfl, at_]
    match p with | 0 => exact t | 1 => exact a_, fun i => i.elim0⟩
theorem kind_same (at_ : (E.get η).block = Eq.block) (t : E[Γ] ⊢ T ≡ T' : .sort l) (a_ : E[Γ] ⊢ a ≡ a' : T) (b_ : E[Γ] ⊢ b ≡ b' : T) : E[Γ] ⊢ kind η l T a b ≡ kind η l T' a' b' : .prop := by
  unfold kind args
  typing
theorem target_is (at_ : (E.get η).block = Eq.block) {fs} : ((E.get η).block.ctors 0 0).targetIndex ![l] ![T, a] fs = ![a] := by
  rw [at_]; funext i; obtain rfl := Fin.eq_zero i; rfl
theorem itself_same (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (t : E[Γ] ⊢ T ≡ T' : .sort l) (a_ : E[Γ] ⊢ a ≡ a' : T) : E[Γ] ⊢ itself η l T a ≡ itself η l T' a' : kind η l T a a := by
  have := Defeq.ctor_congr (s := 0) (c := 0) (fds₁ := fun i => i.elim0) (fds₂ := fun i => i.elim0) (posFds₁ := fun i => i.elim0) (posFds₂ := fun i => i.elim0) sane (.id good) (args_same (η := η) at_ t a_) (fun i => i.elim0) fun i => i.elim0
  rw [show (args η l T a).head = η from rfl, show (args η l T a).levels = ![l] from rfl, show (args η l T a).params = ![T, a] from rfl, target_is at_] at this
  exact this
/-- What the motive is a function of. -/
def goal (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) (T a : Expr ζ ℓ n) : Expr ζ ℓ n := .forallE T (.forallE (kind η l T.wk a.wk (.var (Fin.last n))) (.sort into))
theorem motive_is (at_ : (E.get η).block = Eq.block) {s} : (elimination η l into T a P m₁).motiveType s E = goal η l into T a := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, show (elimination η l into T a P m₁).args.head = η from rfl, at_]
  change Expr.forallE _ (Expr.forallE (((args η l T a).subst (Subst.wkN 1)).ind 0 _) _) = _
  rw [args_subst]
  refine congrArg₂ Expr.forallE rfl (congrArg₂ Expr.forallE ?_ rfl)
  rw [kind]
  have wk : ∀ e : Expr ζ ℓ n, e.subst (Subst.wkN 1) = e.wk := fun e => (Expr.wkN_eq_subst e 1).symm
  rw [wk, wk]
  refine congrArg _ ?_
  funext i; obtain rfl := Fin.eq_zero i; rfl
theorem minor_is (at_ : (E.get η).block = Eq.block) {s c} : (elimination η l into T a P m₁).caseFnType E s c = .app (.app P a) (itself η l T a) := by
  obtain rfl := Fin.eq_zero s; obtain rfl := Fin.eq_zero c
  have still : ∀ e : Expr ζ ℓ n, e.subst ((Subst.wkN 0).comp (Subst.wkN (2 * 0))) = e := fun e => by
    rw [← Expr.subst_subst]; exact (Chain.subst_still).trans Chain.subst_still
  change (elimination η l into T a P m₁).caseType E 0 0 = _
  rw [Eliminator.caseType, Eliminator.iotaType, elimination_subst, still, still, still, still]
  change Expr.app (Expr.app P (((E.get η).block.ctors 0 0).targetIndex ![l] ![T, a] _ 0)) ((args η l T a).ctor 0 0 _ _) = _
  rw [target_is at_, itself]
  exact congrArg₂ (fun f g => Expr.app (.app P a) ((args η l T a).ctor 0 0 f g)) none_is none_is
theorem large (at_ : (E.get η).block = Eq.block) : (E.get η).block.LargeElim E := by
  rw [at_]
  exact ⟨rfl, .inl ⟨rfl, fun _ a b => by obtain rfl := Fin.eq_zero a; obtain rfl := Fin.eq_zero b; rfl, fun _ _ j => j.elim0, fun _ _ => .inr ⟨rfl, rfl, rfl⟩, fun _ _ f => f.elim0, fun _ _ j => j.elim0⟩⟩
/-- What is to be shown of a value and an equality with it is a type. -/
theorem shown_same (P_ : E[Γ] ⊢ P ≡ P' : goal η l into T a) (b_ : E[Γ] ⊢ b ≡ b' : T) (h_ : E[Γ] ⊢ h ≡ h' : kind η l T a b) : E[Γ] ⊢ .app (.app P b) h ≡ .app (.app P' b') h' : .sort into := by
  have first := P_.app b_
  simp only [Expr.inst, Expr.subst, kind_subst, Expr.wk_subst_extend, Expr.subst_id, Subst.extend_last] at first
  exact first.app h_
/-- Carried along an equality, with what it is carried by; it has the type the goal has there. -/
theorem carried_same (at_ : (E.get η).block = Eq.block) (t : E[Γ] ⊢ T ≡ T' : .sort l) (a_ : E[Γ] ⊢ a ≡ a' : T) (P_ : E[Γ] ⊢ P ≡ P' : goal η l into T a) (m_ : E[Γ] ⊢ m₁ ≡ m₂ : .app (.app P a) (itself η l T a)) (b_ : E[Γ] ⊢ b ≡ b' : T) (h_ : E[Γ] ⊢ h ≡ h' : kind η l T a b) :
    E[Γ] ⊢ carried η l into T a P m₁ b h ≡ carried η l into T' a' P' m₂ b' h' : .app (.app P b) h :=
  Defeq.recr (F₁ := elimination η l into T a P m₁) (F₂ := elimination η l into T' a' P' m₂) (s := 0) (is₁ := ![b]) (is₂ := ![b']) (args_same at_ t a_) none_is (fun i => i.elim0) (fun i => i.elim0) rfl (.inl (large at_))
    (fun _ => by rw [motive_is at_]; exact P_) (fun _ _ => by rw [minor_is at_]; exact m_) (fun s c j => by obtain rfl := Fin.eq_zero s; obtain rfl := Fin.eq_zero c; exact j.elim0) (fun i => by
      obtain rfl := Fin.eq_zero i
      rw [show (elimination η l into T a P m₁).args.head = η from rfl, at_]; exact b_) h_
theorem carried_computes (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (t : E[Γ] ⊢ T : .sort l) (a_ : E[Γ] ⊢ a : T) (P_ : E[Γ] ⊢ P : goal η l into T a) (m_ : E[Γ] ⊢ m₁ : .app (.app P a) (itself η l T a)) :
    E[Γ] ⊢ carried η l into T a P m₁ a (itself η l T a) ≡ m₁ : .app (.app P a) (itself η l T a) := by
  let F := elimination η l into T a P m₁
  have type_is : F.iotaType E 0 0 (fun i => i.elim0) (fun i => i.elim0) = .app (.app P a) (itself η l T a) := by
    change Expr.app (Expr.app P (((E.get η).block.ctors 0 0).targetIndex ![l] ![T, a] _ 0)) _ = _
    rw [target_is at_]; rfl
  have left_is : F.iotaLhs E 0 0 (fun i => i.elim0) (fun i => i.elim0) = carried η l into T a P m₁ a (itself η l T a) := by
    change F.apply 0 (((E.get η).block.ctors 0 0).targetIndex ![l] ![T, a] _) _ = _
    rw [target_is at_]; rfl
  have right_is : F.iotaRhs E 0 0 (fun i => i.elim0) (fun i => i.elim0) = m₁ := rfl
  have whole := carried_same (into := into) at_ t a_ P_ m_ a_ (itself_same at_ sane good t a_)
  obtain ⟨_, type_⟩ := whole.regular
  have := Defeq.iota (F := F) (s := 0) (c := 0) (fds := fun i => i.elim0) (posFds := fun i => i.elim0) (E := E) (Γ := Γ) (large at_) (args_same (η := η) at_ t a_).params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun _ => by rw [motive_is at_]; exact P_) (fun _ _ => by rw [minor_is at_]; exact m_) (fun s c j => by obtain rfl := Fin.eq_zero s; obtain rfl := Fin.eq_zero c; exact j.elim0) (fun i => i.elim0) (fun i => i.elim0) (by rw [type_is]; exact shown_same P_ a_ (itself_same at_ sane good t a_)) (by rw [type_is, left_is]; exact whole) (by rw [type_is, right_is]; exact m_)
  rwa [type_is, left_is, right_is] at this

/-! ### Its words, as functions of what they take -/

def over_type (l : Metalean.Level ℓ) : Ctx ζ ℓ 0 3 := #t[.sort l, .var 0, .var 0]
def over_case (l : Metalean.Level ℓ) : Ctx ζ ℓ 0 2 := #t[.sort l, .var 0]
def type_word (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_type l).lam (kind η l (.var 0) (.var 1) (.var 2))
def case_word (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_case l).lam (itself η l (.var 0) (.var 1))
/-- That these are equal, by the word for it. -/
def called (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) (T a b : Expr ζ ℓ n) : Expr ζ ℓ n := .app (.app (.app (type_word η l).wkClosed T) a) b
/-- That a value is itself, by the word for it. -/
def made (η : Head ζ (.inductive Eq.sig)) (l : Metalean.Level ℓ) (T a : Expr ζ ℓ n) : Expr ζ ℓ n := .app (.app (case_word η l).wkClosed T) a
def aim (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) (T a : Expr ζ ℓ n) : Expr ζ ℓ n := .forallE T (.forallE (called η l T.wk a.wk (.var (Fin.last n))) (.sort into))
@[simp] theorem called_subst {σ : Subst ζ ℓ n m} : (called η l T a b).subst σ = called η l (T.subst σ) (a.subst σ) (b.subst σ) := by simp [called]
@[simp] theorem made_subst {σ : Subst ζ ℓ n m} : (made η l T a).subst σ = made η l (T.subst σ) (a.subst σ) := by simp [made]
theorem over_case_good : E[(over_case l : Ctx ζ ℓ 0 2)] ⊢ ok := .snoc (.snoc .nil ⟨_, .sortDF⟩) ⟨l, .var .sortDF⟩
theorem over_type_good : E[(over_type l : Ctx ζ ℓ 0 3)] ⊢ ok := over_case_good.snoc ⟨l, .var .sortDF⟩
theorem type_word_typed (at_ : (E.get η).block = Eq.block) : E[.nil] ⊢ type_word η l : (over_type l).pi .prop := by
  refine closed_typed over_type_good (kind_same at_ ?_ ?_ ?_) <;> (unfold over_type; typing)
theorem case_word_typed (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) : E[.nil] ⊢ case_word η l : (over_case l).pi (kind η l (.var 0) (.var 1) (.var 1)) := by
  refine closed_typed over_case_good (itself_same at_ sane over_case_good ?_ ?_) <;> (unfold over_case; typing)
/-- A type and a value of it, and another value. -/
def two (T a : Expr ζ ℓ n) : Subst ζ ℓ 2 n := Subst.extend (Subst.extend Fin.elim0 T) a
def three (T a b : Expr ζ ℓ n) : Subst ζ ℓ 3 n := Subst.extend (two T a) b
theorem extended {count : Nat} {Δ : Ctx ζ ℓ 0 count} {t : Expr ζ ℓ count} {x : Expr ζ ℓ n} {xs : Subst ζ ℓ count n} : E[Γ] ⊢ xs.extend x ⊣ Δ.snoc t ↔ E[Γ] ⊢ xs ⊣ Δ ∧ E[Γ] ⊢ x : t.subst xs := by
  rw [fits_more, show Fin.init (xs.extend x) = xs from Fin.init_snoc _ _, Subst.extend_last]
theorem fits_case : E[Γ] ⊢ two T a ⊣ over_case l ↔ E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ a : T :=
  (extended).trans (and_congr ((extended).trans ⟨fun is => is.2, fun is => ⟨fun v => v.elim0, is⟩⟩) .rfl)
theorem fits_type : E[Γ] ⊢ three T a b ⊣ over_type l ↔ (E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ a : T) ∧ E[Γ] ⊢ b : T := (extended).trans (and_congr fits_case .rfl)
theorem called_is (at_ : (E.get η).block = Eq.block) (t : E[Γ] ⊢ T : .sort l) (a_ : E[Γ] ⊢ a : T) (b_ : E[Γ] ⊢ b : T) : E[Γ] ⊢ called η l T a b ≡ kind η l T a b : .prop := by
  have := closed_applied (over_type_good (l := l)) (kind_same at_ (l := l) (T := .var 0) (a := .var 1) (b := .var 2) (by unfold over_type; typing) (by unfold over_type; typing) (by unfold over_type; typing)) (fits_type.mpr ⟨⟨t, a_⟩, b_⟩)
  rw [kind_subst] at this
  exact this
theorem made_is (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (t : E[Γ] ⊢ T : .sort l) (a_ : E[Γ] ⊢ a : T) : E[Γ] ⊢ made η l T a ≡ itself η l T a : kind η l T a a := by
  have := closed_applied (over_case_good (l := l)) (itself_same at_ sane over_case_good (l := l) (T := .var 0) (a := .var 1) (by unfold over_case; typing) (by unfold over_case; typing)) (fits_case.mpr ⟨t, a_⟩)
  rw [kind_subst, itself_subst] at this
  exact this
/-- The goal by the word for equality is the goal. -/
theorem aim_is (at_ : (E.get η).block = Eq.block) (t : E[Γ] ⊢ T : .sort l) (a_ : E[Γ] ⊢ a : T) : ∃ u, E[Γ] ⊢ aim η l into T a ≡ goal η l into T a : .sort u := by
  have inner := called_is (Γ := Γ.snoc T) (T := T.wk) (a := a.wk) (b := .var (Fin.last n)) at_ (t.wk T) (a_.wk T) (t.varLast)
  have := Defeq.forallEDF inner (.sortDF (l := into)) .sortDF
  exact ⟨_, .forallEDF t this this⟩
theorem shown_is (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (t : E[Γ] ⊢ T : .sort l) (a_ : E[Γ] ⊢ a : T) (P_ : E[Γ] ⊢ P : goal η l into T a) : E[Γ] ⊢ .app (.app P a) (made η l T a) ≡ .app (.app P a) (itself η l T a) : .sort into :=
  shown_same P_ a_ (made_is at_ sane t a_)
/-- What a recursor and what it computes to share: a type and a value of it, what is to be shown, and what shows it of the value itself. -/
def over_rule (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) : Ctx ζ ℓ 0 4 := ((over_case l).snoc (aim η l into (.var 0) (.var 1))).snoc (.app (.app (.var 2) (.var 1)) (made η l (.var 0) (.var 1)))
def over_all (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) : Ctx ζ ℓ 0 6 := ((over_rule η l into).snoc (.var 0)).snoc (called η l (.var 0) (.var 1) (.var 4))
def recursor_word (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_all η l into).lam (carried η l into (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
def rule_word (η : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_rule η l into).lam (.var 3)
def four (T a P m : Expr ζ ℓ n) : Subst ζ ℓ 4 n := Subst.extend (Subst.extend (two T a) P) m
def six (T a P m b h : Expr ζ ℓ n) : Subst ζ ℓ 6 n := Subst.extend (Subst.extend (four T a P m) b) h
theorem aim_subst {σ : Subst ζ ℓ n m} : (aim η l into T a).subst σ = aim η l into (T.subst σ) (a.subst σ) := by simp [aim, Expr.subst, Expr.wk_subst_lift]
theorem fits_rule : E[Γ] ⊢ four T a P m₁ ⊣ over_rule η l into ↔ ((E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ a : T) ∧ E[Γ] ⊢ P : aim η l into T a) ∧ E[Γ] ⊢ m₁ : .app (.app P a) (made η l T a) :=
  extended.trans (and_congr (extended.trans (and_congr fits_case (by rw [aim_subst]; rfl))) (by simp only [Expr.subst, made_subst]; rfl))
theorem fits_all : E[Γ] ⊢ six T a P m₁ b h ⊣ over_all η l into ↔ ((E[Γ] ⊢ four T a P m₁ ⊣ over_rule η l into) ∧ E[Γ] ⊢ b : T) ∧ E[Γ] ⊢ h : called η l T a b :=
  extended.trans (and_congr (extended.trans (and_congr .rfl .rfl)) (by rw [called_subst]; rfl))
/-- What a context holds fits it. -/
theorem fits_id {count : Nat} {Δ : Ctx ζ ℓ 0 count} (good : E[Δ] ⊢ ok) : E[Δ] ⊢ Subst.id ⊣ Δ := .id good
/-- What fits is what carrying takes. -/
theorem fit_is (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (fit : E[Γ] ⊢ four T a P m₁ ⊣ over_rule η l into) : (E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ a : T) ∧ E[Γ] ⊢ P : goal η l into T a ∧ E[Γ] ⊢ m₁ : .app (.app P a) (itself η l T a) := by
  obtain ⟨⟨⟨t, a_⟩, P_⟩, m_⟩ := fits_rule.mp fit
  have P_ := Defeq.defeqDF (aim_is at_ t a_).choose_spec P_
  exact ⟨⟨t, a_⟩, P_, .defeqDF (shown_is at_ sane t a_ P_) m_⟩
theorem carried_fit (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (fit : E[Γ] ⊢ six T a P m₁ b h ⊣ over_all η l into) : E[Γ] ⊢ carried η l into T a P m₁ b h : .app (.app P b) h := by
  obtain ⟨⟨fit, b_⟩, h_⟩ := fits_all.mp fit
  obtain ⟨⟨t, a_⟩, P_, m_⟩ := fit_is at_ sane fit
  exact carried_same at_ t a_ P_ m_ b_ (.defeqDF (called_is at_ t a_ b_) h_)
theorem over_rule_good (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) : E[over_rule η l into] ⊢ ok := by
  have first := over_case_good (E := E) (l := l)
  have two_ := fits_case.mp (show E[over_case l] ⊢ two (.var 0) (.var 1) ⊣ over_case l from by
    have := fits_id first
    convert this using 1; (funext i; match i with | 0 => rfl | 1 => rfl))
  obtain ⟨u, same⟩ := aim_is (into := into) at_ two_.1 two_.2
  have second := first.snoc ⟨u, same.left⟩
  have three_ := (extended (t := aim η l into (.var 0) (.var 1))).mp (show E[(over_case l).snoc (aim η l into (.var 0) (.var 1))] ⊢ (two (.var 0) (.var 1)).extend (.var 2) ⊣ (over_case l).snoc (aim η l into (.var 0) (.var 1)) from by
    have := fits_id second
    convert this using 1; (funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl))
  obtain ⟨early, P_⟩ := three_
  obtain ⟨t, a_⟩ := fits_case.mp early
  rw [aim_subst] at P_
  exact second.snoc ⟨into, (shown_is at_ sane t a_ (.defeqDF (aim_is at_ t a_).choose_spec P_)).left⟩
theorem over_rule_id (good : E[over_rule η l into] ⊢ ok) : E[over_rule η l into] ⊢ four (.var 0) (.var 1) (.var 2) (.var 3) ⊣ over_rule η l into := by
  have := fits_id good
  convert this using 1; (funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl)
theorem over_all_good (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) : E[over_all η l into] ⊢ ok := by
  have first := over_rule_good (l := l) (into := into) at_ sane
  obtain ⟨⟨t, a_⟩, _⟩ := fit_is at_ sane (over_rule_id first)
  have second := first.snoc (A := .var 0) ⟨l, t⟩
  have b_ : E[(over_rule η l into).snoc (.var 0)] ⊢ .var 4 : .var 0 := t.varLast
  exact second.snoc ⟨.zero, (called_is at_ (t.wk (.var 0)) (a_.wk (.var 0)) b_).left⟩
theorem over_all_id (good : E[over_all η l into] ⊢ ok) : E[over_all η l into] ⊢ six (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) ⊣ over_all η l into := by
  have := fits_id good
  convert this using 1; (funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl)
theorem recursor_word_typed (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) : E[.nil] ⊢ recursor_word η l into : (over_all η l into).pi (.app (.app (.var 2) (.var 4)) (.var 5)) :=
  closed_typed (over_all_good at_ sane) (carried_fit at_ sane (over_all_id (over_all_good at_ sane)))
theorem rule_word_typed (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) : E[.nil] ⊢ rule_word η l into : (over_rule η l into).pi (.app (.app (.var 2) (.var 1)) (made η l (.var 0) (.var 1))) :=
  closed_typed (over_rule_good at_ sane) (fits_rule.mp (over_rule_id (over_rule_good at_ sane))).2
/-- The same with the type as the word for equality has it. -/
theorem case_word_typed' (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) : E[.nil] ⊢ case_word η l : (over_case l).pi (called η l (.var 0) (.var 1) (.var 1)) := by
  have good := over_case_good (E := E) (l := l)
  have t : E[over_case l] ⊢ .var 0 : .sort l := .var .sortDF
  have a_ : E[over_case l] ⊢ .var 1 : .var 0 := .var (.var .sortDF)
  exact closed_typed good (.defeqDF (called_is at_ t a_ a_).symm (itself_same at_ sane good t a_))
theorem list_two {f : Expr ζ ℓ n} : f.appList [T, a] = f.apps (two T a) := appList_fits rfl fun place => match place with | 0 => rfl | 1 => rfl
theorem list_three {f : Expr ζ ℓ n} : f.appList [T, a, b] = f.apps (three T a b) := appList_fits rfl fun place => match place with | 0 => rfl | 1 => rfl | 2 => rfl
theorem list_four {f : Expr ζ ℓ n} : f.appList [T, a, P, m₁] = f.apps (four T a P m₁) := appList_fits rfl fun place => match place with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
theorem list_six {f : Expr ζ ℓ n} : f.appList [T, a, P, m₁, b, h] = f.apps (six T a P m₁ b h) := appList_fits rfl fun place => match place with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
/-- It is no function's type. -/
theorem kind_never (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ kind η l T a b ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, kind, IndArgs.ind, eval_eq E Γ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e
/-- The case given what makes it a value of no function's type is given a type and a value of it, and says of the value that it is itself. -/
theorem case_given (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (never : ∀ domain body, ¬ E[Γ] ⊢ A ≡ .forallE domain body typ) (typed : E[Γ] ⊢ (case_word η l).wkClosed.appList arguments : A) :
    ∃ T a, arguments = [T, a] ∧ E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ a : T ∧ E[Γ] ⊢ (case_word η l).wkClosed.appList arguments : kind η l T a a := by
  obtain ⟨long, is, fit, typed⟩ := closed_given sane good (closed_anywhere (Γ := Γ) (case_word_typed (l := l) at_ sane)) never (fun xs _ domain body => by rw [kind_subst]; exact kind_never sane good) typed
  match arguments, long with
  | [T, a], _ =>
    have : (listed [T, a] : Subst ζ ℓ 2 n) = two T a := funext fun i => match i with | 0 => rfl | 1 => rfl
    rw [this] at fit typed
    rw [kind_subst] at typed
    exact ⟨T, a, rfl, (fits_case.mp fit).1, (fits_case.mp fit).2, typed⟩
/-- Given the case, the recursor is what is shown of the value itself: by the equality the two values are one, and each proof of it is the case. -/
theorem recursor_given (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {l' : Metalean.Level ℓ} {before arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = 5) (typed : E[Γ] ⊢ (recursor_word η l into).wkClosed.appList (before ++ [(case_word η l').wkClosed.appList arguments]) : A) :
    E[Γ] ⊢ (recursor_word η l into).wkClosed.appList (before ++ [(case_word η l').wkClosed.appList arguments]) ≡ (rule_word η l into).wkClosed.appList (before.take 4) : A := by
  match before, long with
  | [T, a, P, m₁, b], _ =>
    generalize major : (case_word η l').wkClosed.appList arguments = h at typed ⊢
    change E[Γ] ⊢ (recursor_word η l into).wkClosed.appList [T, a, P, m₁, b, h] : A at typed
    change E[Γ] ⊢ (recursor_word η l into).wkClosed.appList [T, a, P, m₁, b, h] ≡ (rule_word η l into).wkClosed.appList [T, a, P, m₁] : A
    rw [list_six] at typed ⊢
    rw [list_four]
    obtain ⟨all, _⟩ := closed_inverted sane good (closed_anywhere (Γ := Γ) (recursor_word_typed (l := l) (into := into) at_ sane)) typed
    obtain ⟨⟨fit, b_⟩, h_⟩ := fits_all.mp all
    obtain ⟨⟨t, a_⟩, P_, m_⟩ := fit_is at_ sane fit
    have h_ := Defeq.defeqDF (called_is at_ t a_ b_) h_
    subst major
    obtain ⟨T', a', rfl, t', _, itself_⟩ := case_given at_ sane good (fun _ _ => kind_never sane good) h_
    obtain ⟨_, params, _, indices⟩ := TypeEq.ind_inj (η := η) (s := 0) sane good (itself_.uniqTy sane good h_)
    have ab : E[Γ] ⊢ a ≡ b : T := by
      have one := params 1
      have other := indices 0
      have types := params 0
      rw [at_] at one other types
      have one : E[Γ] ⊢ a' ≡ a : T' := one
      have other : E[Γ] ⊢ a' ≡ b : T' := other
      obtain ⟨_, types⟩ : ∃ u, E[Γ] ⊢ T' ≡ T : .sort u := ⟨_, types⟩
      exact .defeqDF types (one.symm.trans other)
    have there := itself_same at_ sane good t a_
    have shown := Defeq.proofIrrel (kind_same at_ t a_ b_) h_ (.defeqDF (kind_same at_ t a_ ab) there)
    have first := closed_applied (over_all_good (l := l) (into := into) at_ sane) (carried_fit at_ sane (over_all_id (over_all_good at_ sane))) all
    rw [carried_subst] at first
    have second := carried_same at_ t a_ P_ m_ ab.symm shown
    have third := carried_computes at_ sane good t a_ P_ m_
    have last := closed_applied (over_rule_good (l := l) (into := into) at_ sane) (fits_rule.mp (over_rule_id (over_rule_good at_ sane))).2 fit
    have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
    have whole := join first (join second (join third last.symm))
    exact (whole.left.uniqTy sane good typed).conv whole
#print axioms recursor_given
/-- The type given what makes it a type is given a type and two values of it, and lies in Prop. -/
theorem type_given (at_ : (E.get η).block = Eq.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {arguments : List (Expr ζ ℓ n)} {u : Metalean.Level ℓ} (typed : E[Γ] ⊢ (type_word η l).wkClosed.appList arguments : .sort u) : u = .zero := by
  obtain ⟨_, _, _, type⟩ := closed_given sane good (closed_anywhere (Γ := Γ) (type_word_typed (l := l) at_)) (fun _ _ => Chain.sort_no_function sane good) (fun _ _ _ _ => Chain.sort_no_function sane good) typed
  exact (typed.uniqTy sane good type).sort_inj sane good
end Equals
end Language.Kernel
