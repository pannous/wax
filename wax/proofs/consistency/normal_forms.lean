/- What normalises in an environment does so in a larger one, to the same normal form. The proofs are those MetaLean has of a larger context (Metalean/NormalForm/Syntax.lean, Metalean/Normalisation/Read.lean, by Jeremy Chen, Apache-2.0), said of a larger environment. -/
import Metalean.Normalisation.Reification
import Metalean.Strengthening.Strengthens
import Metalean.Typing.Structure
import Metalean.Meta.Typing
namespace Language.Kernel
open Metalean Metalean.Normalisation

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ n : Nat}
mutual
/-- A normal form where the environment is larger. -/
@[simp] def grown (within : ζ ≤ ζ') {n : Nat} {k : Metalean.Normalisation.Kind} : Form E ℓ n k → Form E' ℓ n k
  | .proof p => .proof (grown within p)
  | .sort u => .sort u
  | .forallE a b => .forallE (grown within a) (grown within b)
  | .lam a b => .lam (grown within a) (grown within b)
  | .ind η s ls ps as is => .ind (η.map within) s ls (fun p => grown within (ps p)) (fun i => grown within (as i)) fun i => grown within (is i)
  | .ctor η s c ls ps as fs rs => .ctor (η.map within) s c ls (fun p => grown within (ps p)) (fun i => grown within (as i)) (fun f => grown within (fs f)) fun r => grown within (rs r)
  | .quot η u α r => .quot (η.map within) u (grown within α) (grown within r)
  | .quotMk η u α r a => .quotMk (η.map within) u (grown within α) (grown within r) (grown within a)
  | .ne a => .ne (grown within a)
  | .var i => .var i
  | .const η ls h => .const (η.map within) ls h
  | .app f a => .app (grown within f) (grown within a)
  | .proj idx a => .proj idx (grown within a)
  | .recr η s ls ps as vs preds sections b is a => .recr (η.map within) s ls (fun p => grown within (ps p)) (fun i => grown within (as i)) vs (fun i => grown within (preds i)) (fun i => grown within (sections i)) (grown_block within b) (fun i => grown within (is i)) (grown within a)
  | .quotLift η u v α r β f h a => .quotLift (η.map within) u v (grown within α) (grown within r) (grown within β) (grown within f) (grown within h) (grown within a)
@[simp] def grown_choice (within : ζ ≤ ζ') {n : Nat} {α : IndArity} {d : FieldSig α} : Form.Choice E ℓ n d → Form.Choice E' ℓ n d
  | .skip => .skip
  | .pi q => .pi (grown_choice within q)
  | .leaf => .leaf
  | .input => .input
  | .nested b es => .nested (grown_block within b) fun i => grown_choice within (es i)
@[simp] def grown_block (within : ζ ≤ ζ') {n : Nat} {ι : IndSig} : Form.BlockElim E ℓ n ι → Form.BlockElim E' ℓ n ι
  | ⟨u, ms, cs, qs⟩ => ⟨u, fun t => grown within (ms t), fun t c => grown within (cs t c), fun t c j => grown_choice within (qs t c j)⟩
end
theorem head_injective {sig : Sig} (within : ζ ≤ ζ') {one other : Head ζ sig} (same : one.map within = other.map within) : one = other := by
  cases one; cases other; simpa [Head.map] using same
theorem grown_injective (within : ζ ≤ ζ') {k : Metalean.Normalisation.Kind} : Function.Injective (grown (E := E) (E' := E') (ℓ := ℓ) (n := n) (k := k) within) := by
  intro x y h
  induction x using Form.rec
    (motive_3 := fun _ _ b => ∀ y, grown_block (E' := E') within b = grown_block within y → b = y)
    (motive_2 := fun _ _ _ q => ∀ y, grown_choice (E' := E') within q = grown_choice within y → q = y) with
  | skip y h | leaf y h | input y h => cases y <;> simp_all
  | pi _ ih y h =>
    cases y <;> simp only [grown_choice, Form.Choice.pi.injEq, reduceCtorEq] at h
    exact congrArg Form.Choice.pi (ih _ h)
  | nested _ _ ib ie y h =>
    cases y <;> simp only [grown_choice, Form.Choice.nested.injEq, funext_iff, reduceCtorEq] at h ⊢
    exact ⟨ib _ h.1, fun i => ie i _ (h.2 i)⟩
  | mk _ _ _ _ im ic iq y h =>
    cases y
    simp only [grown_block, Form.BlockElim.mk.injEq, funext_iff] at h ⊢
    have ⟨hu, hm, hc, hq⟩ := h
    exact ⟨hu, fun s => im s (hm s), fun s c => ic s c (hc s c), fun s c j => iq s c j _ (hq s c j)⟩
  | _ =>
    cases y <;> simp only [grown] at h <;> injection h
    subst_vars
    congr 1 <;> simp only [heq_eq_eq, funext_iff] at * <;> intros <;> solve_by_elim [head_injective]

/-! ### What normalises still does -/

theorem typ_map (pre : Env.Prefix E E') {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} (is : E[Γ] ⊢ A typ) : E'[Γ.map pre.sigs] ⊢ A.map pre.sigs typ := let ⟨u, is⟩ := is; ⟨u, is.map pre⟩
theorem typeEq_map (pre : Env.Prefix E E') {Γ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n} : E[Γ] ⊢ A ≡ B typ → E'[Γ.map pre.sigs] ⊢ A.map pre.sigs ≡ B.map pre.sigs typ :=
  Relation.TransGen.lift (Expr.map pre.sigs) (fun _ _ ⟨u, is⟩ => ⟨u, is.map pre⟩) _ _
theorem alone {ι : IndSig} {η : Head ζ (.inductive ι)} {η' : Head ζ' (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (one : SingletonCase E η c) : SingletonCase E' η' c := ⟨one.unique, one.fields, one.positive, one.nonstruct⟩
theorem Normalises_grown (pre : Env.Prefix E E') {Γ : Ctx ζ ℓ 0 n} {a A : Expr ζ ℓ n} {x : Nf E ℓ n} (h : E[Γ] ⊢ a ⇓ x : A) : E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ⇓ grown pre.sigs x : A.map pre.sigs := by
  refine Normalises.rec
    (motive_1 := fun {_} Γ a b _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ↝ b.map pre.sigs)
    (motive_2 := fun {_} Γ a _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs whnf)
    (motive_3 := fun {_} Γ a _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs whne)
    (motive_4 := fun {_} Γ a b A _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ↠ b.map pre.sigs : A.map pre.sigs)
    (motive_5 := fun {_} Γ a x A _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ⇓ grown pre.sigs x : A.map pre.sigs)
    (motive_6 := fun {_} Γ a z A _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ⇓ₙₑ grown pre.sigs z : A.map pre.sigs)
    (motive_7 := fun {_} Γ a x A _ => E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ⇓ᵥ grown pre.sigs x : A.map pre.sigs)
    (motive_8 := fun {_} Γ {_} F {_} fd q q' _ => E'[Γ.map pre.sigs] ⊢ [F.map pre.sigs; fd.map pre.sigs] q.map pre.sigs ⇓ grown_choice pre.sigs q')
    ?beta ?zeta ?delta ?app ?lift ?quot_iota ?proj ?proj_case ?recr ?iota ?eta ?proof_struct ?transport
    ?f1 ?f2 ?f3 ?f4 ?f5 ?f6 ?f7 ?f8 ?e1 ?e2 ?e3 ?e4 ?e5 ?e6 ?e7 ?e8 ?head_refl ?head_step ?proof ?term
    ?n_var ?n_const ?n_app ?n_lift ?n_proj ?n_recr ?c_sort ?c_pi ?c_lam ?c_quot ?c_quotMk ?c_ind ?c_ctor ?c_eta ?c_ne ?skip ?q_pi ?leaf ?input ?nested h
  case f1 | f2 | f3 | f4 | f5 | f6 | f7 | skip | leaf | input => intros; constructor
  case quot_iota | beta | zeta | delta => intros; map_judgement pre; constructor
  case app | lift | proj | f8 | e1 | e2 | e3 | e4 | e5 => intros; map_judgement pre; constructor <;> assumption
  case c_sort => intros; exact .sort
  case proj_case => intro n Γ ι η s c f idx ls ps as fs rs is; cases f with | inl f => exact .projCtor (f := .inl f) is | inr f => exact .projCtor (f := .inr f) is
  case eta => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a c h zero _ ih; map_judgement pre; exact .eta h zero ih
  case proof_struct => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a c h zero; map_judgement pre; exact .proofStruct h zero
  case recr => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a a' zero _ ih; map_judgement pre; exact .recr zero ih
  case iota => intros; map_judgement pre; constructor; assumption
  case transport => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a c fs rs js is' zero one _ _ same ih jh; subst same; have target := pre.target ⟨η, ls, ps, as⟩ s c fs; map_judgement pre; exact .transport zero (alone one) ih jh target
  case e6 => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a zero _ never ih; map_judgement pre; exact .recr zero ih never
  case e7 => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a zero none_; map_judgement pre; exact .empty zero none_
  case e8 => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a c fs js is' js' zero one _ _ same apart ih jh; subst same; have apart_ : (fun i => grown (E' := E') pre.sigs (is' i)) ≠ fun i => grown pre.sigs (js' i) := (fun is => apart (funext fun i => grown_injective pre.sigs (congrFun is i))); have target := pre.target ⟨η, ls, ps, as⟩ s c fs; map_judgement pre; exact .mismatch (fs := fun f => (fs f).map pre.sigs) zero (alone one) ih jh target apart_
  case head_refl => intro n Γ a A _ typed ih; exact .refl ih (typed.map pre)
  case head_step => intro n Γ a b c A _ same _ ih jh; exact .step ih (same.map pre) jh
  case proof => intro n Γ a A A' x typed _ _ ih jh; exact .proof (typed.map pre) ih jh
  case term => intro n Γ a a' A A' u x y zero _ _ _ _ ih jh kh lh; exact .term zero ih jh kh lh
  case n_var => intro n Γ i is; have is := typ_map pre is; map_judgement pre; exact .var is
  case n_const => intro n k kind Γ η ls h is; have is := typ_map pre is; map_judgement pre; exact .const h is
  case n_app => intro n Γ f f' a a' F A B u _ _ _ is ih jh kh; have is := typ_map pre is; map_judgement pre; exact .app ih jh kh is
  case n_lift => intro n Γ η u v α r β f h a α' r' β' f' h' a' A _ _ _ _ _ _ same i1 i2 i3 i4 i5 i6; have same := typeEq_map pre same; map_judgement pre; exact .quotLift i1 i2 i3 i4 i5 i6 same
  case n_proj => intro n Γ ι η s c f idx ls ps as is a a' A u h is _ _ typed ih jh; have typed := typ_map pre typed; map_judgement pre; exact .proj h is ih jh typed
  case n_recr => intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a ps' as' preds' sections' ms' cs' qs' is' a' _ large zero never _ _ _ _ _ _ _ _ _ typed i0 i1 i2 i3 i4 i5 i6 i7 i8 i9; have typed := typ_map pre typed; have large := pre.large large; map_judgement pre; exact .recr i0 large zero never i1 i2 i3 i4 i5 i6 i7 i8 i9 typed
  case c_pi => intro n Γ A B A' B' u v _ _ ih jh; exact .pi ih jh
  case c_lam => intro n Γ f A B A' f' u typed _ _ _ ih jh kh; have typed := typed.map pre; map_judgement pre; exact .lam typed ih jh kh
  case c_quot => intro n Γ η u α r α' r' _ _ ih jh; map_judgement pre; exact .quot ih jh
  case c_quotMk => intro n Γ η u α r a β t α' r' a' _ _ _ typed ih jh kh; have typed := typed.map pre; map_judgement pre; exact .quotMk ih jh kh typed
  case c_ind => intro n Γ ι η s ls ps as is ps' as' is' _ _ _ ih jh kh; map_judgement pre; exact .ind ih jh kh
  case c_ctor => intro n Γ ι η s c ls ps as fs rs qs bs is ps' as' fs' rs' zero never typed _ _ _ _ i1 i2 i3 i4; have typed := typed.map pre; map_judgement pre; exact .ctor zero never typed i1 i2 i3 i4
  case c_eta => intro n Γ ι η s c ls ps as is a ps' as' fs' rs' h zero typed _ _ _ _ _ i0 i1 i2 i3 i4; have typed := typed.map pre; map_judgement pre; exact .eta h zero typed i0 i1 i2 (fun f => (congrArg (Normalises E' _ _ _) (h.toProjectible.projectionType_map pre ⟨η, ls, ps, as⟩ (.inl f) a)).mp (i3 f)) (fun j => (congrArg (Normalises E' _ _ _) (h.toProjectible.projectionType_map pre ⟨η, ls, ps, as⟩ (.inr j) a)).mp (i4 j))
  case c_ne =>
    intro n Γ A T a a' _ function_ structure_ _ _ same _ ih jh kh lh
    exact .ne ih (fun D C is => by cases A <;> simp only [Expr.map] at is <;> cases is; exact function_ _ _ rfl) (fun {_} η s ls ps as is c is' => by cases A <;> simp only [Expr.map] at is' <;> cases is'; exact structure_ _ _ _ _ _ _ _ rfl) jh kh (typeEq_map pre same)
      fun u is => by cases A <;> simp only [Expr.map] at is <;> cases is; exact lh _ rfl
  case q_pi => intro n Γ ι F d t u fd q q' _ ih; map_judgement pre; exact .pi ih
  case nested => intro n Γ ι F κ fields t η ds args ls ps is u ms cs qs es ms' cs' qs' es' allowed _ _ _ _ i1 i2 i3 i4; have allowed := pre.allowed allowed; map_judgement pre; exact .nested allowed i1 i2 i3 i4
#print axioms Normalises_grown

/-! ### What a larger environment types of a smaller one's, the smaller one types -/

variable (pre : Env.Prefix E E') {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n}
include pre in
/-- Two typed expressions equal in a larger environment are equal in their own. -/
theorem equal_before (sane : E ⊢ ok) (sane' : E' ⊢ ok) (good : E[Γ] ⊢ ok) (a_ : E[Γ] ⊢ a : A) (b_ : E[Γ] ⊢ b : B) (same : E'[Γ.map pre.sigs] ⊢ a.map pre.sigs ≡ b.map pre.sigs : A.map pre.sigs) : E[Γ] ⊢ a ≡ b : A := by
  have a' := computes sane good a_
  have b' := computes sane good b_
  have is := grown_injective pre.sigs ((Normalises_grown pre a').eq_of_defeq sane' (good.map pre) same (Normalises_grown pre b'))
  exact a'.defeq sane good (is.symm ▸ b')
/-- What the terms of a world are read as: functions, their types and what they are given, sorts, fields, and closed expressions that have a type. -/
inductive Built (E : Env ζ) {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Prop
  | var {n : Nat} (i : Var n) : Built E (.var i)
  | sort {n : Nat} (u : Metalean.Level ℓ) : Built E (.sort u : Expr ζ ℓ n)
  | app {n : Nat} {f a : Expr ζ ℓ n} : Built E f → Built E a → Built E (.app f a)
  | lam {n : Nat} {A : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)} : Built E A → Built E b → Built E (.lam A b)
  | function {n : Nat} {A : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)} : Built E A → Built E b → Built E (.forallE A b)
  | let_ {n : Nat} {A v : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)} : Built E A → Built E v → Built E b → Built E (.letE A v b)
  | field {n : Nat} {a : Expr ζ ℓ n} (place : Nat) : Built E a → Built E (.proj place a)
  | closed {n : Nat} {c C : Expr ζ ℓ 0} : E[#t[]] ⊢ c : C → Built E (c.wkClosed : Expr ζ ℓ n)
/-- Where a larger environment gives it a type, its own does. -/
structure Lowers (pre : Env.Prefix E E') (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Prop where
  gives : ∀ {T}, E'[Γ.map pre.sigs] ⊢ a.map pre.sigs : T → ∃ A, E[Γ] ⊢ a : A
variable {pre}
theorem Lowers.type (lowers : Lowers pre Γ a) (sane' : E' ⊢ ok) (good : E[Γ] ⊢ ok) {T : Expr ζ' ℓ n} (typed : E'[Γ.map pre.sigs] ⊢ a.map pre.sigs : T) : ∃ A u, E[Γ] ⊢ a : A ∧ E[Γ] ⊢ A : .sort u ∧ E'[Γ.map pre.sigs] ⊢ A.map pre.sigs ≡ T : .sort u := by
  obtain ⟨_, a_⟩ := lowers.gives typed
  obtain ⟨_, t_⟩ := a_.regular
  exact ⟨_, _, a_, t_, (Defeq.uniqTy sane' (good.map pre) (a_.map pre) typed).sortEq sane' (good.map pre) (t_.map pre)⟩
theorem Lowers.check (lowers : Lowers pre Γ a) (sane : E ⊢ ok) (sane' : E' ⊢ ok) (good : E[Γ] ⊢ ok) (type : E[Γ] ⊢ A typ) (typed : E'[Γ.map pre.sigs] ⊢ a.map pre.sigs : A.map pre.sigs) : E[Γ] ⊢ a : A := by
  obtain ⟨_, _, a_, t_, same⟩ := lowers.type sane' good typed
  obtain ⟨_, type⟩ := type
  exact .defeqDF (equal_before pre sane sane' good t_ type same) a_
/-- What is so built is typed by its own environment where a larger one types it, whatever typed values are put in. -/
theorem Built.lowers (sane : E ⊢ ok) (sane' : E' ⊢ ok) {k : Nat} {e : Expr ζ ℓ k} (built : Built E e) : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {τ : Subst ζ ℓ k n}, E[Γ] ⊢ ok → (∀ i, ∃ T, E[Γ] ⊢ τ i : T) → Lowers pre Γ (e.subst τ) := by
  induction built with
  | var i => exact fun _ given_ => ⟨fun _ => given_ i⟩
  | sort => exact fun _ _ => ⟨fun _ => ⟨_, .sortDF⟩⟩
  | closed typed => intro n Γ τ _ _; rw [Expr.wkClosed_subst]; exact ⟨fun _ => ⟨_, typed.wkClosed⟩⟩
  | field place _ ih =>
    intro n Γ τ good given_
    refine ⟨fun {T} typed => ?_⟩
    obtain ⟨ι, a, s, c, h, f, is, _, _, of_, _⟩ := Defeq.proj_typed sane' (good.map pre) typed
    obtain ⟨_, _, of_', type_, same⟩ := (ih good given_).type sane' good of_
    obtain ⟨_, normal⟩ := normalisation sane good type_
    obtain ⟨_, reduces, canonical⟩ := normal.type_inv
    have target := computes sane' (good.map pre) same.right
    obtain ⟨_, _, _, _, shape⟩ := target.ind_inv
    have x := ((Normalises_grown pre normal).eq_of_defeq sane' (good.map pre) same target).trans shape
    cases canonical with
    | @ind _ _ κ η t ls ps as is' _ _ _ hp ha _ =>
      let b := IndArgs.mk η ls ps as
      have same_ : E'[Γ.map pre.sigs] ⊢ (b.map pre.sigs).ind t (fun i => (is' i).map pre.sigs) ≡ a.ind s h.indices typ := .ofDefEq ((reduces.defeq.map pre).symm.trans same)
      obtain ⟨kinds, _, sorts⟩ := same_.ind_head sane' (good.map pre)
      cases kinds
      have sorts := eq_of_heq sorts
      subst t
      have of_'' := Defeq.defeqDF reduces.defeq of_'
      rw [h.indices_eq is'] at of_''
      rw [← is]
      exact ⟨_, h.projection_congr (a₁ := b) sane (.id good) f ⟨rfl, rfl, fun p => (hp p).typed, fun i => (ha i).typed⟩ of_''⟩
    | _ => cases x
  | app _ _ ih jh =>
    intro n Γ τ good given_
    refine ⟨fun {T} typed => ?_⟩
    obtain ⟨_, _, f_, a_, _⟩ := typed.app_inv
    obtain ⟨_, _, f_', type_, same⟩ := (ih good given_).type sane' good f_
    obtain ⟨_, normal⟩ := normalisation sane good type_
    obtain ⟨_, reduces, canonical⟩ := normal.type_inv
    have x := ((Normalises_grown pre normal).eq_of_defeq sane' (good.map pre) same (computes sane' (good.map pre) same.right)).trans ((reification sane' ℓ).forallE (good.map pre) ⟨_, same.right⟩)
    cases canonical with
    | pi domain =>
      have types := TypeEq.ofDefEq (same.symm.trans (reduces.defeq.map pre))
      have a_' := (types.forallE_inj sane' (good.map pre)).1.conv a_
      exact ⟨_, .app (.defeqDF reduces.defeq f_') ((jh good given_).check sane sane' good ⟨_, domain.typed⟩ a_')⟩
    | _ => cases x
  | lam _ _ ih jh =>
    intro n Γ τ good given_
    refine ⟨fun {T} typed => ?_⟩
    obtain ⟨_, ⟨u, domain⟩, b_, _⟩ := typed.lam_inv
    have domain' := (ih good given_).check sane sane' good (A := .sort u) ⟨_, .sortDF⟩ domain
    have good' := good.snoc ⟨_, domain'⟩
    obtain ⟨_, _, b_', type_, _⟩ := (jh good' (liftTypable good' given_)).type sane' good' (by simpa [map_simps] using! b_)
    exact ⟨_, .lamDF domain' type_ type_ b_' b_'⟩
  | function _ _ ih jh =>
    intro n Γ τ good given_
    refine ⟨fun {T} typed => ?_⟩
    obtain ⟨u, v, domain, b_, _⟩ := typed.forallE_ty_inv
    have domain' := (ih good given_).check sane sane' good (A := .sort u) ⟨_, .sortDF⟩ domain
    have good' := good.snoc ⟨_, domain'⟩
    have b_' := (jh good' (liftTypable good' given_)).check sane sane' good' (A := .sort v) ⟨_, .sortDF⟩ (by simpa [map_simps] using! b_)
    exact ⟨_, .forallEDF domain' b_' b_'⟩
  | @let_ _ A v b _ _ _ ih jh kh =>
    intro n Γ τ good given_
    refine ⟨fun {T} typed => ?_⟩
    obtain ⟨_, ⟨u, type_⟩, v_, b_, _⟩ := typed.letE_inv
    have type_' := (ih good given_).check sane sane' good (A := .sort u) ⟨_, .sortDF⟩ type_
    have v_' := (jh good given_).check sane sane' good ⟨_, type_'⟩ v_
    have given' : ∀ i, ∃ T, E[Γ] ⊢ τ.extend (v.subst τ) i : T := by
      simp only [Fin.forall_fin_succ', Subst.extend_castSucc, Subst.extend_last]
      exact ⟨given_, _, v_'⟩
    obtain ⟨_, _, b_', type_, _⟩ := (kh good given').type sane' good (T := _) (by
      have := b_
      rw [← Expr.map_inst, Expr.inst_subst_lift] at this
      exact this)
    rw [← Expr.inst_subst_lift] at b_'
    exact ⟨_, (Defeq.zeta type_' v_' type_ b_').left⟩
#print axioms Built.lowers
end Language.Kernel
