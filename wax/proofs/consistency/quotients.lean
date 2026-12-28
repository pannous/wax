/- The quotients of MetaLean as functions of what they take: a quotient, the value made of one of the type's own, a function out of the quotient and a proof about each of its values.
   MetaLean's quotient of a type in `Sort l` lies in `Sort (max 1 l)`, wax's in `Sort l`. Above Prop the two levels are one. At Prop the proposition stands for its quotient: its proofs are one already, so whatever is lifted out of them is one too.
   Which of the two a level is must be known: at `Decided` levels it is, and a level without parameters is such a one. -/
import equals
namespace Language.Kernel
open Metalean
/-- A level that is Prop's, or above it whatever is given for its parameters. -/
def Decided (l : Metalean.Level ℓ) : Prop := l = .zero ∨ Metalean.Level.max .one l = l
theorem decided (l : Metalean.Level 0) : Decided l := by
  by_cases none_ : l.eval Fin.elim0 = 0
  · exact .inl (Metalean.Level.ext fun ν => by rw [show ν = Fin.elim0 from funext fun i => i.elim0, none_]; rfl)
  · exact .inr (Metalean.Level.ext fun ν => by rw [show ν = Fin.elim0 from funext fun i => i.elim0]; simp; omega)
namespace Quotiented
variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
open Classical in
/-- The quotient of a type by a relation. -/
noncomputable def kind (η : Head ζ .init_quot) (l : Metalean.Level ℓ) (T r : Expr ζ ℓ n) : Expr ζ ℓ n := if l = .zero then T else .quot η l T r
open Classical in
/-- The value of the quotient that this value of the type makes. -/
noncomputable def made (η : Head ζ .init_quot) (l : Metalean.Level ℓ) (T r a : Expr ζ ℓ n) : Expr ζ ℓ n := if l = .zero then a else .quotMk η l T r a
open Classical in
/-- A function that gives equal results on related values, at a value of the quotient. -/
noncomputable def lifted (η : Head ζ .init_quot) (l into : Metalean.Level ℓ) (T r B f h q : Expr ζ ℓ n) : Expr ζ ℓ n := if l = .zero then .app f q else .quotLift η l into T r B f h q
open Classical in
/-- What holds of each value made, at a value of the quotient. -/
noncomputable def induced (η : Head ζ .init_quot) (l : Metalean.Level ℓ) (T r P h q : Expr ζ ℓ n) : Expr ζ ℓ n := if l = .zero then .app h q else .quotInd η l T r P h q
variable {η : Head ζ .init_quot} {l into : Metalean.Level ℓ} {T T' r r' B B' f f' h h' a a' q q' P P' : Expr ζ ℓ n}
@[simp] theorem kind_subst {σ : Subst ζ ℓ n m} : (kind η l T r).subst σ = kind η l (T.subst σ) (r.subst σ) := by unfold kind; split <;> simp
@[simp] theorem made_subst {σ : Subst ζ ℓ n m} : (made η l T r a).subst σ = made η l (T.subst σ) (r.subst σ) (a.subst σ) := by unfold made; split <;> simp
@[simp] theorem lifted_subst {σ : Subst ζ ℓ n m} : (lifted η l into T r B f h q).subst σ = lifted η l into (T.subst σ) (r.subst σ) (B.subst σ) (f.subst σ) (h.subst σ) (q.subst σ) := by unfold lifted; split <;> simp
@[simp] theorem induced_subst {σ : Subst ζ ℓ n m} : (induced η l T r P h q).subst σ = induced η l (T.subst σ) (r.subst σ) (P.subst σ) (h.subst σ) (q.subst σ) := by unfold induced; split <;> simp

/-! ### Their types -/

theorem kind_same (lies : Decided l) (t : E[Γ] ⊢ T ≡ T' : .sort l) (r_ : E[Γ] ⊢ r ≡ r' : Quot.relType T) : E[Γ] ⊢ kind η l T r ≡ kind η l T' r' : .sort l := by
  unfold kind; split
  · exact t
  · next above => have := Defeq.quotDF (η := η) t r_; rwa [lies.resolve_left above] at this
theorem made_same (t : E[Γ] ⊢ T ≡ T' : .sort l) (r_ : E[Γ] ⊢ r ≡ r' : Quot.relType T) (a_ : E[Γ] ⊢ a ≡ a' : T) : E[Γ] ⊢ made η l T r a ≡ made η l T' r' a' : kind η l T r := by
  unfold made kind; split
  · exact a_
  · exact .quotMkDF t r_ a_
theorem lifted_same (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (B_ : E[Γ] ⊢ B : .sort into) (f_ : E[Γ] ⊢ f : .forallE T B.wk) (h_ : E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead into T r B f) (q_ : E[Γ] ⊢ q ≡ q' : kind η l T r) :
    E[Γ] ⊢ lifted η l into T r B f h q ≡ lifted η l into T r B f h q' : B := by
  unfold lifted; unfold kind at q_; split
  · next is => rw [ite_eq_left is] at q_; have := f_.app q_; rwa [Expr.inst_wk] at this
  · next is => rw [ite_eq_right is] at q_; exact .quotLiftDF t r_ B_ f_ h_ q_
theorem induced_same (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (P_ : E[Γ] ⊢ P : .forallE (kind η l T r) .prop) (h_ : E[Γ] ⊢ h : .forallE T (.app P.wk (made η l T.wk r.wk (.var (Fin.last n))))) (q_ : E[Γ] ⊢ q ≡ q' : kind η l T r) :
    E[Γ] ⊢ induced η l T r P h q ≡ induced η l T r P h q' : .app P q := by
  unfold induced; unfold made at h_; unfold kind at P_ q_; split
  · next is =>
    rw [ite_eq_left is] at P_ h_ q_
    have := h_.app q_
    simpa [Expr.inst, Expr.wk_subst_extend] using this
  · next is =>
    rw [ite_eq_right is] at P_ h_ q_
    exact .quotIndDF t r_ P_ h_ q_ (P_.app q_)
/-- Two quotients that are one type are so of one type, by one relation, at one level: a quotient above Prop is no proposition. -/
theorem kind_apart (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {l' : Metalean.Level ℓ} (t : E[Γ] ⊢ T : .sort l) (t' : E[Γ] ⊢ T' : .sort l') (same : E[Γ] ⊢ kind η l T r ≡ kind η l' T' r' typ) : l = l' ∧ E[Γ] ⊢ T ≡ T' typ ∧ (l ≠ .zero → E[Γ] ⊢ r ≡ r' : Quot.relType T) := by
  have apart {l : Metalean.Level ℓ} {P T r : Expr ζ ℓ n} (p : E[Γ] ⊢ P : .prop) (q : E[Γ] ⊢ P ≡ .quot η l T r typ) : False := by
    have there := (q.sortEq sane good p).right
    obtain ⟨t_, r_⟩ := there.quot_formation_inv
    have := congrArg (Metalean.Level.eval fun _ => 0) (((Defeq.quotDF (η := η) t_ r_).uniqTy sane good there).sort_inj sane good)
    simp at this
  unfold kind at same
  by_cases low : l = .zero <;> by_cases low' : l' = .zero
  · subst low low'; simp only [↓reduceIte] at same; exact ⟨rfl, same, fun is => absurd rfl is⟩
  · subst low; rw [ite_eq_left rfl, ite_eq_right low'] at same; exact (apart t same).elim
  · subst low'; rw [ite_eq_right low, ite_eq_left rfl] at same; exact (apart t' same.symm).elim
  · rw [ite_eq_right low, ite_eq_right low'] at same
    obtain ⟨is, t_, r_⟩ := same.quot_inj sane good
    exact ⟨is, .ofDefEq t_, fun _ => r_⟩
/-- A value made with one type and relation is the value made with another, where the quotients are one. -/
theorem made_apart (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {l' : Metalean.Level ℓ} (t : E[Γ] ⊢ T : .sort l) (t' : E[Γ] ⊢ T' : .sort l') (a_ : E[Γ] ⊢ a : T') (same : E[Γ] ⊢ kind η l T r ≡ kind η l' T' r' typ) : E[Γ] ⊢ a : T ∧ E[Γ] ⊢ made η l T r a ≡ made η l' T' r' a : kind η l T r := by
  obtain ⟨rfl, t_, related⟩ := kind_apart sane good t t' same
  have a_ := t_.symm.conv a_
  refine ⟨a_, ?_⟩
  by_cases low : l = .zero
  · unfold made kind; simp only [ite_eq_left low]; exact a_
  · exact made_same (t_.sortEq sane good t) (related low) a_
/-- What is lifted computes at the value made of one of the type's own, whatever type and relation that value is said to be made with. -/
theorem lifted_computes (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {l' : Metalean.Level ℓ} (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (B_ : E[Γ] ⊢ B : .sort into) (f_ : E[Γ] ⊢ f : .forallE T B.wk) (h_ : E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead into T r B f)
    (t' : E[Γ] ⊢ T' : .sort l') (a_ : E[Γ] ⊢ a : T') (same : E[Γ] ⊢ kind η l T r ≡ kind η l' T' r' typ) : E[Γ] ⊢ lifted η l into T r B f h (made η l' T' r' a) ≡ .app f a : B := by
  obtain ⟨a_, made_⟩ := made_apart sane good t t' a_ same
  have whole := lifted_same t r_ B_ f_ h_ made_
  have given := f_.app a_
  rw [Expr.inst_wk] at given
  refine whole.symm.trans ?_
  have whole := whole.left
  unfold lifted made at whole ⊢; split
  · exact given
  · next is => simp only [ite_eq_right is] at whole; exact .quotIota t r_ B_ f_ h_ a_ whole given
/-- So does what holds of each value made: at Prop it is the function itself, above it a proof as any other. -/
theorem induced_computes (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {l' : Metalean.Level ℓ} (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (P_ : E[Γ] ⊢ P : .forallE (kind η l T r) .prop) (h_ : E[Γ] ⊢ h : .forallE T (.app P.wk (made η l T.wk r.wk (.var (Fin.last n)))))
    (t' : E[Γ] ⊢ T' : .sort l') (a_ : E[Γ] ⊢ a : T') (same : E[Γ] ⊢ kind η l T r ≡ kind η l' T' r' typ) : E[Γ] ⊢ induced η l T r P h (made η l' T' r' a) ≡ .app h a : .app P (made η l' T' r' a) := by
  obtain ⟨a_, made_⟩ := made_apart sane good t t' a_ same
  have whole := (induced_same t r_ P_ h_ made_).right
  have type_ := P_.app made_
  have given := h_.app a_
  simp only [Expr.inst, Expr.subst, made_subst, Expr.wk_subst_extend, Subst.extend_last, Expr.subst_id] at given
  exact .proofIrrel type_.right (.defeqDF type_ whole) (.defeqDF type_ given)

/-! ### As functions of what they take -/

def over_kind (l : Metalean.Level ℓ) : Ctx ζ ℓ 0 2 := #t[.sort l, Quot.relType (.var 0)]
def over_made (l : Metalean.Level ℓ) : Ctx ζ ℓ 0 3 := (over_kind l).snoc (.var 0)
noncomputable def kind_word (η : Head ζ .init_quot) (l : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_kind l).lam (kind η l (.var 0) (.var 1))
noncomputable def made_word (η : Head ζ .init_quot) (l : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_made l).lam (made η l (.var 0) (.var 1) (.var 2))
/-- The quotient, by the word for it. -/
noncomputable def called (η : Head ζ .init_quot) (l : Metalean.Level ℓ) (T r : Expr ζ ℓ n) : Expr ζ ℓ n := .app (.app (kind_word η l).wkClosed T) r
/-- A value of it, by the word for that. -/
noncomputable def called_made (η : Head ζ .init_quot) (l : Metalean.Level ℓ) (T r a : Expr ζ ℓ n) : Expr ζ ℓ n := .app (.app (.app (made_word η l).wkClosed T) r) a
/-- That a function gives equal results on related values, by the word for equality. -/
def respects (same : Head ζ (.inductive Eq.sig)) (into : Metalean.Level ℓ) (T r B f : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .forallE T (.forallE T.wk (.forallE (.app (.app r.wk.wk (.var (Fin.last n).castSucc)) (.var (Fin.last (n + 1))))
    (Equals.called same into B.wk.wk.wk (.app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)) (.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc)))))
/-- That something holds of each value made, by the words for those. -/
noncomputable def shown (η : Head ζ .init_quot) (l : Metalean.Level ℓ) (T r P : Expr ζ ℓ n) : Expr ζ ℓ n := .forallE T (.app P.wk (called_made η l T.wk r.wk (.var (Fin.last n))))
@[simp] theorem called_subst {σ : Subst ζ ℓ n m} : (called η l T r).subst σ = called η l (T.subst σ) (r.subst σ) := by simp [called]
@[simp] theorem called_made_subst {σ : Subst ζ ℓ n m} : (called_made η l T r a).subst σ = called_made η l (T.subst σ) (r.subst σ) (a.subst σ) := by simp [called_made]
@[simp] theorem relType_subst {σ : Subst ζ ℓ n m} : (Quot.relType T).subst σ = Quot.relType (T.subst σ) := by simp [Expr.wk_subst_lift]
@[simp] theorem shown_subst {σ : Subst ζ ℓ n m} : (shown η l T r P).subst σ = shown η l (T.subst σ) (r.subst σ) (P.subst σ) := by simp [shown, Expr.wk_subst_lift]
@[simp] theorem respects_subst {same : Head ζ (.inductive Eq.sig)} {σ : Subst ζ ℓ n m} : (respects same into T r B f).subst σ = respects same into (T.subst σ) (r.subst σ) (B.subst σ) (f.subst σ) := by
  simp only [respects, Expr.subst, Equals.called_subst, Expr.wk_subst_lift, Subst.lift_last, Subst.lift_castSucc, Chain.var_wk]
theorem over_kind_good : E[(over_kind l : Ctx ζ ℓ 0 2)] ⊢ ok := .snoc (.snoc .nil ⟨_, .sortDF⟩) (by exact ⟨_, Quot.relType_congr (.var .sortDF)⟩)
theorem over_made_good : E[(over_made l : Ctx ζ ℓ 0 3)] ⊢ ok := over_kind_good.snoc ⟨l, by unfold over_kind; typing⟩
def three (T r a : Expr ζ ℓ n) : Subst ζ ℓ 3 n := Subst.extend (Equals.two T r) a
theorem fits_kind : E[Γ] ⊢ Equals.two T r ⊣ over_kind l ↔ E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T :=
  (Equals.extended).trans (and_congr ((Equals.extended).trans ⟨fun is => is.2, fun is => ⟨fun v => v.elim0, is⟩⟩) (by rw [relType_subst]; exact .rfl))
theorem fits_made : E[Γ] ⊢ three T r a ⊣ over_made l ↔ (E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T) ∧ E[Γ] ⊢ a : T := (Equals.extended).trans (and_congr fits_kind .rfl)
theorem kind_word_typed (lies : Decided l) : E[.nil] ⊢ kind_word η l : (over_kind l).pi (.sort l) := closed_typed over_kind_good (kind_same lies (by unfold over_kind; typing) (by unfold over_kind; typing))
theorem called_is (lies : Decided l) (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) : E[Γ] ⊢ called η l T r ≡ kind η l T r : .sort l := by
  have := closed_applied (over_kind_good (l := l)) (kind_same (η := η) lies (T := .var 0) (r := .var 1) (by unfold over_kind; typing) (by unfold over_kind; typing)) (fits_kind.mpr ⟨t, r_⟩)
  rw [kind_subst] at this
  exact this
theorem made_word_typed (lies : Decided l) : E[.nil] ⊢ made_word η l : (over_made l).pi (called η l (.var 0) (.var 1)) := by
  have t : E[(over_made l : Ctx ζ ℓ 0 3)] ⊢ .var 0 : .sort l := by unfold over_made over_kind; typing
  have r_ : E[(over_made l : Ctx ζ ℓ 0 3)] ⊢ .var 1 : Quot.relType (.var 0) := by unfold over_made over_kind; typing
  exact closed_typed over_made_good (.defeqDF (called_is lies t r_).symm (made_same t r_ (by unfold over_made over_kind; typing)))
theorem called_made_is (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (a_ : E[Γ] ⊢ a : T) : E[Γ] ⊢ called_made η l T r a ≡ made η l T r a : kind η l T r := by
  have := closed_applied (over_made_good (l := l)) (made_same (η := η) (T := .var 0) (r := .var 1) (a := .var 2) (by unfold over_made over_kind; typing) (by unfold over_made over_kind; typing) (by unfold over_made over_kind; typing)) (fits_made.mpr ⟨⟨t, r_⟩, a_⟩)
  rw [kind_subst, made_subst] at this
  exact this

variable {same : Head ζ (.inductive Eq.sig)}
theorem relType_wk : (Quot.relType T).wk = Quot.relType T.wk := by rw [← Expr.subst_wk, relType_subst, Expr.subst_wk]
theorem related_typed {b : Expr ζ ℓ n} (r_ : E[Γ] ⊢ r : Quot.relType T) (a_ : E[Γ] ⊢ a : T) (b_ : E[Γ] ⊢ b : T) : E[Γ] ⊢ .app (.app r a) b : .prop := by
  have := r_.app a_
  simp only [Expr.inst, Expr.subst, Expr.wk_subst_extend, Expr.subst_id] at this
  exact this.app b_
theorem function_wk : (Expr.forallE T B.wk).wk = .forallE T.wk B.wk.wk := by rw [← Expr.subst_wk, Expr.subst, Expr.wk_subst_lift, Expr.subst_wk, Expr.subst_wk]
theorem function_app (f_ : E[Γ] ⊢ f : .forallE T B.wk) (a_ : E[Γ] ⊢ a ≡ a' : T) : E[Γ] ⊢ .app f a ≡ .app f a' : B := by have := f_.app a_; rwa [Expr.inst_wk] at this
/-- What the word for it says of related values is what MetaLean's quotient asks. -/
theorem respects_is (at_ : (E.get same).block = Eq.block) (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (B_ : E[Γ] ⊢ B : .sort into) (f_ : E[Γ] ⊢ f : .forallE T B.wk) : ∃ u, E[Γ] ⊢ respects same into T r B f ≡ Quot.compatType same into T r B f : .sort u := by
  let R : Expr ζ ℓ (n + 2) := .app (.app r.wk.wk (.var (Fin.last n).castSucc)) (.var (Fin.last (n + 1)))
  have one : E[(Γ.snoc T).snoc T.wk] ⊢ .var (Fin.last n).castSucc : T.wk.wk := by have := (t.varLast).wk T.wk; rwa [Chain.var_wk] at this
  have two : E[(Γ.snoc T).snoc T.wk] ⊢ .var (Fin.last (n + 1)) : T.wk.wk := (t.wk T).varLast
  have related : E[(Γ.snoc T).snoc T.wk] ⊢ R : .prop := related_typed (by have := (r_.wk T).wk T.wk; rwa [relType_wk, relType_wk] at this) one two
  have given {v : Expr ζ ℓ (n + 2)} (is : E[(Γ.snoc T).snoc T.wk] ⊢ v : T.wk.wk) : E[((Γ.snoc T).snoc T.wk).snoc R] ⊢ .app f.wk.wk.wk v.wk : B.wk.wk.wk := by
    have := (f_.wk T).wk T.wk
    rw [function_wk, function_wk] at this
    exact (function_app this is).wk R
  have same := Equals.called_is at_ (((B_.wk T).wk T.wk).wk R) (given one) (given two)
  rw [Chain.var_wk, Chain.var_wk] at same
  have deeper := Defeq.forallEDF (t.wk T) (.forallEDF related same same) (.forallEDF related same same)
  exact ⟨_, .forallEDF t deeper deeper⟩
noncomputable def over_lifted (η : Head ζ .init_quot) (same : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) : Ctx ζ ℓ 0 6 :=
  ((((over_kind l).snoc (.sort into)).snoc (.forallE (.var 0) (Expr.var 2).wk)).snoc (respects same into (.var 0) (.var 1) (.var 2) (.var 3))).snoc (called η l (.var 0) (.var 1))
noncomputable def over_induced (η : Head ζ .init_quot) (l : Metalean.Level ℓ) : Ctx ζ ℓ 0 5 :=
  (((over_kind l).snoc (.forallE (called η l (.var 0) (.var 1)) .prop)).snoc (shown η l (.var 0) (.var 1) (.var 2))).snoc (called η l (.var 0) (.var 1))
noncomputable def lifted_word (η : Head ζ .init_quot) (same : Head ζ (.inductive Eq.sig)) (l into : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_lifted η same l into).lam (lifted η l into (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
noncomputable def induced_word (η : Head ζ .init_quot) (l : Metalean.Level ℓ) : Expr ζ ℓ 0 := (over_induced η l).lam (induced η l (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
def five (T r P h q : Expr ζ ℓ n) : Subst ζ ℓ 5 n := Subst.extend (Equals.four T r P h) q
theorem fits_lifted : E[Γ] ⊢ Equals.six T r B f h q ⊣ over_lifted η same l into ↔ ((((E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T) ∧ E[Γ] ⊢ B : .sort into) ∧ E[Γ] ⊢ f : .forallE T B.wk) ∧ E[Γ] ⊢ h : respects same into T r B f) ∧ E[Γ] ⊢ q : called η l T r :=
  (Equals.extended).trans (and_congr ((Equals.extended).trans (and_congr ((Equals.extended).trans (and_congr ((Equals.extended).trans (and_congr fits_kind .rfl)) (by rw [Expr.subst, Expr.wk_subst_lift]; exact .rfl))) (by rw [respects_subst]; exact .rfl))) (by rw [called_subst]; exact .rfl))
theorem fits_induced : E[Γ] ⊢ five T r P h q ⊣ over_induced η l ↔ (((E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T) ∧ E[Γ] ⊢ P : .forallE (called η l T r) .prop) ∧ E[Γ] ⊢ h : shown η l T r P) ∧ E[Γ] ⊢ q : called η l T r :=
  (Equals.extended).trans (and_congr ((Equals.extended).trans (and_congr ((Equals.extended).trans (and_congr fits_kind (by rw [Expr.subst, called_subst]; exact .rfl))) (by rw [shown_subst]; exact .rfl))) (by rw [called_subst]; exact .rfl))
theorem goal_wk : (Expr.forallE (kind η l T r) .prop).wk = .forallE (kind η l T.wk r.wk) .prop := by rw [← Expr.subst_wk, Expr.subst, kind_subst, Expr.subst_wk, Expr.subst_wk]; rfl
theorem shown_is (t : E[Γ] ⊢ T : .sort l) (r_ : E[Γ] ⊢ r : Quot.relType T) (P_ : E[Γ] ⊢ P : .forallE (kind η l T r) .prop) : ∃ u, E[Γ] ⊢ shown η l T r P ≡ .forallE T (.app P.wk (made η l T.wk r.wk (.var (Fin.last n)))) : .sort u := by
  have P_ := P_.wk T
  have r_ := r_.wk T
  rw [relType_wk] at r_
  rw [goal_wk] at P_
  have := P_.app (called_made_is (η := η) (t.wk T) r_ t.varLast)
  exact ⟨_, .forallEDF t this this⟩
/-- What MetaLean asks for is had from what the words ask for. -/
theorem lifted_fit (lies : Decided l) (at_ : (E.get same).block = Eq.block) (own : (E.get η).eqHead = same) (fit : E[Γ] ⊢ Equals.six T r B f h q ⊣ over_lifted η same l into) :
    (((E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T) ∧ E[Γ] ⊢ B : .sort into) ∧ E[Γ] ⊢ f : .forallE T B.wk) ∧ E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead into T r B f ∧ E[Γ] ⊢ q : kind η l T r := by
  obtain ⟨⟨fit, h_⟩, q_⟩ := fits_lifted.mp fit
  obtain ⟨_, is⟩ := respects_is at_ fit.1.1.1 fit.1.1.2 fit.1.2 fit.2
  exact ⟨fit, own ▸ .defeqDF is h_, .defeqDF (called_is lies fit.1.1.1 fit.1.1.2) q_⟩
theorem induced_fit (lies : Decided l) (fit : E[Γ] ⊢ five T r P h q ⊣ over_induced η l) :
    ((E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T) ∧ E[Γ] ⊢ P : .forallE (kind η l T r) .prop) ∧ E[Γ] ⊢ h : .forallE T (.app P.wk (made η l T.wk r.wk (.var (Fin.last n)))) ∧ E[Γ] ⊢ q : kind η l T r := by
  obtain ⟨⟨⟨⟨t, r_⟩, P_⟩, h_⟩, q_⟩ := fits_induced.mp fit
  have is := called_is (η := η) lies t r_
  have P_ : E[Γ] ⊢ P : .forallE (kind η l T r) .prop := .defeqDF (.forallEDF is .sortDF .sortDF) P_
  obtain ⟨_, shown_⟩ := shown_is t r_ P_
  exact ⟨⟨⟨t, r_⟩, P_⟩, .defeqDF shown_ h_, .defeqDF is q_⟩
theorem over_lifted_good (lies : Decided l) (at_ : (E.get same).block = Eq.block) : E[over_lifted η same l into] ⊢ ok := by
  have one : E[((over_kind l).snoc (.sort into) : Ctx ζ ℓ 0 3)] ⊢ ok := over_kind_good.snoc ⟨_, .sortDF⟩
  have two : E[(((over_kind l).snoc (.sort into)).snoc (.forallE (.var 0) (Expr.var 2).wk) : Ctx ζ ℓ 0 4)] ⊢ ok := one.snoc (by unfold over_kind; exact ⟨_, by typing⟩)
  have t : E[(((over_kind l).snoc (.sort into)).snoc (.forallE (.var 0) (Expr.var 2).wk) : Ctx ζ ℓ 0 4)] ⊢ .var 0 : .sort l := by unfold over_kind; typing
  have r_ : E[(((over_kind l).snoc (.sort into)).snoc (.forallE (.var 0) (Expr.var 2).wk) : Ctx ζ ℓ 0 4)] ⊢ .var 1 : Quot.relType (.var 0) := by unfold over_kind; typing
  obtain ⟨_, is⟩ := respects_is (into := into) (B := .var 2) (f := .var 3) at_ t r_ (by unfold over_kind; typing) (by unfold over_kind; typing)
  exact (two.snoc ⟨_, is.left⟩).snoc ⟨_, (called_is lies (t.wk _) (r_.wk _)).left⟩
theorem over_induced_good (lies : Decided l) : E[over_induced η l] ⊢ ok := by
  have t : E[(over_kind l : Ctx ζ ℓ 0 2)] ⊢ .var 0 : .sort l := by unfold over_kind; typing
  have r_ : E[(over_kind l : Ctx ζ ℓ 0 2)] ⊢ .var 1 : Quot.relType (.var 0) := by unfold over_kind; typing
  have is := called_is (η := η) lies t r_
  have goal := Defeq.forallEDF is (.sortDF (l := .zero)) .sortDF
  have one : E[((over_kind l).snoc (.forallE (called η l (.var 0) (.var 1)) .prop) : Ctx ζ ℓ 0 3)] ⊢ ok := over_kind_good.snoc ⟨_, goal.left⟩
  have P_ := Defeq.defeqDF (goal.wk _) (Defeq.varLast goal.left)
  rw [goal_wk] at P_
  obtain ⟨_, shown_⟩ := shown_is (P := .var 2) (t.wk _) (r_.wk _) P_
  exact (one.snoc ⟨_, shown_.left⟩).snoc ⟨_, (called_is lies ((t.wk _).wk _) ((r_.wk _).wk _)).left⟩
/-- Under its own binders each function is what it is at the variables they bind. -/
theorem lifted_open (lies : Decided l) (at_ : (E.get same).block = Eq.block) (own : (E.get η).eqHead = same) : E[over_lifted η same l into] ⊢ lifted η l into (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) : .var 2 := by
  have id_ := Equals.fits_id (over_lifted_good (E := E) (η := η) (into := into) lies at_)
  rw [show Subst.id = Equals.six (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) from funext fun v => by match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl] at id_
  obtain ⟨⟨⟨⟨t, r_⟩, B_⟩, f_⟩, h_, q_⟩ := lifted_fit lies at_ own id_
  exact lifted_same t r_ B_ f_ h_ q_
theorem induced_open (lies : Decided l) : E[over_induced η l] ⊢ induced η l (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) : .app (.var 2) (.var 4) := by
  have id_ := Equals.fits_id (over_induced_good (E := E) (η := η) lies)
  rw [show Subst.id = five (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) from funext fun v => by match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl] at id_
  obtain ⟨⟨⟨t, r_⟩, P_⟩, h_, q_⟩ := induced_fit lies id_
  exact induced_same t r_ P_ h_ q_
theorem lifted_word_typed (lies : Decided l) (at_ : (E.get same).block = Eq.block) (own : (E.get η).eqHead = same) : E[.nil] ⊢ lifted_word η same l into : (over_lifted η same l into).pi (.var 2) := closed_typed (over_lifted_good lies at_) (lifted_open lies at_ own)
theorem induced_word_typed (lies : Decided l) : E[.nil] ⊢ induced_word η l : (over_induced η l).pi (.app (.var 2) (.var 4)) := closed_typed (over_induced_good lies) (induced_open lies)
theorem list_three {f : Expr ζ ℓ n} : f.appList [T, r, a] = f.apps (three T r a) := appList_fits rfl fun place => match place with | 0 => rfl | 1 => rfl | 2 => rfl
theorem list_five {f : Expr ζ ℓ n} : f.appList [T, r, P, h, q] = f.apps (five T r P h q) := appList_fits rfl fun place => match place with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
/-- A value made, where the word for it is given all it takes. -/
theorem made_given (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lies : Decided l) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ (made_word η l).wkClosed.appList [T, r, a] : A) :
    (E[Γ] ⊢ T : .sort l ∧ E[Γ] ⊢ r : Quot.relType T) ∧ E[Γ] ⊢ a : T ∧ E[Γ] ⊢ (made_word η l).wkClosed.appList [T, r, a] ≡ made η l T r a : A ∧ E[Γ] ⊢ A ≡ kind η l T r typ := by
  rw [list_three] at typed ⊢
  obtain ⟨fit, there⟩ := closed_inverted sane good (closed_anywhere (made_word_typed (η := η) lies)) typed
  obtain ⟨⟨t, r_⟩, a_⟩ := fits_made.mp fit
  have is := called_made_is (η := η) t r_ a_
  have same := typed.uniqTy sane good is.left
  exact ⟨⟨t, r_⟩, a_, same.symm.conv is, same⟩
/-- What is lifted out of a quotient computes at each value made. -/
theorem lifted_given (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (at_ : (E.get same).block = Eq.block) (own : (E.get η).eqHead = same) {l' : Metalean.Level ℓ} (lies : Decided l) (lies' : Decided l') {before : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = 5) (function_ : before[3]? = some f)
    (typed : E[Γ] ⊢ (lifted_word η same l into).wkClosed.appList (before ++ [(made_word η l').wkClosed.appList [T', r', a]]) : A) :
    E[Γ] ⊢ (lifted_word η same l into).wkClosed.appList (before ++ [(made_word η l').wkClosed.appList [T', r', a]]) ≡ .app f a : A := by
  match before, long with
  | [T, r, B, f', h], _ =>
    cases function_
    simp only [List.cons_append, List.nil_append] at typed ⊢
    rw [Equals.list_six] at typed ⊢
    obtain ⟨fit, there⟩ := closed_inverted sane good (closed_anywhere (lifted_word_typed (into := into) lies at_ own)) typed
    obtain ⟨⟨⟨⟨t, r_⟩, B_⟩, f_⟩, h_, q_⟩ := lifted_fit lies at_ own fit
    obtain ⟨⟨t', _⟩, a_, made_, same_⟩ := made_given sane good lies' q_
    have opened := closed_applied (over_lifted_good lies at_) (lifted_open (into := into) lies at_ own) fit
    rw [lifted_subst] at opened
    have opened : E[Γ] ⊢ (lifted_word η same l into).wkClosed.apps _ ≡ lifted η l into T r B f h ((made_word η l').wkClosed.appList [T', r', a]) : B := opened
    exact (opened.trans ((lifted_same t r_ B_ f_ h_ made_).trans (lifted_computes sane good t r_ B_ f_ h_ t' a_ same_))).retype sane good typed
/-- And so does a proof about every value of the quotient. -/
theorem induced_given (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {l' : Metalean.Level ℓ} (lies : Decided l) (lies' : Decided l') {before : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before.length = 4) (function_ : before[3]? = some f)
    (typed : E[Γ] ⊢ (induced_word η l).wkClosed.appList (before ++ [(made_word η l').wkClosed.appList [T', r', a]]) : A) :
    E[Γ] ⊢ (induced_word η l).wkClosed.appList (before ++ [(made_word η l').wkClosed.appList [T', r', a]]) ≡ .app f a : A := by
  match before, long with
  | [T, r, P, h], _ =>
    cases function_
    simp only [List.cons_append, List.nil_append] at typed ⊢
    rw [list_five] at typed ⊢
    obtain ⟨fit, there⟩ := closed_inverted sane good (closed_anywhere (induced_word_typed (η := η) lies)) typed
    obtain ⟨⟨⟨t, r_⟩, P_⟩, h_, q_⟩ := induced_fit lies fit
    obtain ⟨⟨t', _⟩, a_, made_, same_⟩ := made_given sane good lies' q_
    have opened := closed_applied (over_induced_good lies) (induced_open (η := η) lies) fit
    rw [induced_subst] at opened
    have opened : E[Γ] ⊢ (induced_word η l).wkClosed.apps _ ≡ induced η l T r P f ((made_word η l').wkClosed.appList [T', r', a]) : .app P ((made_word η l').wkClosed.appList [T', r', a]) := opened
    exact (opened.trans ((induced_same t r_ P_ h_ made_).trans (.defeqDF (P_.app made_).symm (induced_computes sane good t r_ P_ h_ t' a_ same_)))).retype sane good typed
#print axioms lifted_given
#print axioms induced_given
end Quotiented
end Language.Kernel
