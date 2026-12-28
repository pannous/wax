/- Types of MetaLean with parameters, whose cases hold values of types over these, and at the end perhaps one value of the type itself: a pair, one of two, a list. -/
import applied
import chains
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

/-- Such a type by its counts: how many level parameters and parameters it has, its cases, how many fields each holds and which hold a value of the type after them, the level it lies in, and whether it is a proposition that holds what lies above it. -/
structure Template where
  levels : Nat
  params : Nat
  cases : Nat
  fields : Fin cases → Nat
  holds : Fin cases → Bool
  level : Metalean.Level levels
  above : Bool
namespace Template
variable (t : Template)
/-- A type of one case that holds no value of the type. -/
def lone : Bool := decide (t.cases = 1 ∧ (∀ case, t.holds case = false) ∧ t.above = false)
@[reducible] def sig : IndSig where
  nlevels := t.levels
  nparams := t.params
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := 0
  nctors _ := t.cases
  ctors _ case := ⟨t.fields case, (t.holds case).toNat⟩
  isImpredicative := t.above
  isK := false
  hasProjections := #v[t.lone]
  hasEta := #v[t.lone]
  hasLargeElim := !t.above && (decide (Metalean.Level.one ≤ t.level) || decide (t.cases = 0) || t.lone)
  fields _ _ _ := .leaf 0
/-- What it says: the types of its parameters, each over those before, and those of its fields over the parameters and the fields before, with their levels. -/
structure Text (ζ : Sigs) where
  params : Ctx ζ t.levels 0 t.params
  field (case : Fin t.cases) (place : Fin (t.fields case)) : Expr ζ t.levels (t.params + place)
  rank (case : Fin t.cases) (place : Fin (t.fields case)) : Metalean.Level t.levels
variable {t} {ζ : Sigs}
namespace Text
variable (text : t.Text ζ)
def block : Inductive ζ t.sig where
  params := text.params
  inputs := nofun
  inputLevels := nofun
  indices _ := .nil
  level := t.level
  ctors _ case := { ordinary := fun place => ⟨text.field case place, text.rank case place⟩, positive := fun _ => .leaf nofun, targetIndices := nofun }
/-- The fields of a case that hold no value of the type, over the parameters. -/
def fields (case : Fin t.cases) (count : Nat) (low : count ≤ t.fields case) : Ctx ζ t.levels t.params (t.params + count) := .ofEntries fun place : Fin count => text.field case (place.castLE low)
/-- It is well said: each type has its level, and none lies above the type's own but where that is allowed. -/
structure Right (E : Env ζ) : Prop where
  params : E[text.params] ⊢ ok
  field : ∀ case (place : Fin (t.fields case)), E[text.params ++ text.fields case place (Nat.le_of_lt place.isLt)] ⊢ text.field case place : .sort (text.rank case place)
  below : ∀ case (place : Fin (t.fields case)), text.rank case place ≤ t.level ∨ t.above = true
  above : t.above = true → t.level = .zero
variable {text}
theorem lone_empty (lone : t.lone = true) (case : Fin t.cases) : IsEmpty (Fin (t.holds case).toNat) := by
  rw [(of_decide_eq_true lone).2.1 case]; exact Fin.isEmpty
theorem block_right {E : Env ζ} (right : text.Right E) : InductiveWF E text.block where
  flags := {
    impredicative := right.above
    k := nofun
    projections := fun s is => by
      obtain rfl := Fin.eq_zero s
      have lone := of_decide_eq_true (show t.lone = true from is)
      exact ⟨by simp [lone.2.2], lone.1, rfl⟩
    eta := fun s is => by
      obtain rfl := Fin.eq_zero s
      exact ⟨is, fun _ c j => (lone_empty (show t.lone = true from is) c).elim j⟩
    largeElim := fun is => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at is
      refine ⟨by simp [is.1], ?_⟩
      rcases is.2 with (is | is) | is
      · exact .inl is
      · exact .inr ⟨rfl, fun _ => .inl is⟩
      · exact .inr ⟨rfl, fun s => .inr (.inl (by obtain rfl := Fin.eq_zero s; exact is))⟩ }
  params := right.params.teleWF
  inputs := nofun
  indices _ := .nil
  ctors _ case := {
    ordinary := fun place => ⟨right.field case place, (right.below case place).symm.imp_left fun is => ⟨right.above is, is⟩⟩
    positive := fun _ => .leaf nofun
    levelOK := fun _ => .inr (by simp [block, PosField.level])
    targetIndices := nofun }
/-- It is taken apart into every level where it lies in no Prop, or has no case, or one that holds nothing but proofs. -/
theorem large (E : Env ζ) (apart : t.above = false) (below : ∀ case place, text.rank case place ≤ t.level) (is : Metalean.Level.one ≤ t.level ∨ t.cases = 0 ∨ t.lone = true) : text.block.LargeElim E := by
  refine ⟨by simp only [apart, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; tauto, ?_⟩
  rcases is with is | is | is
  · exact .inr is
  · exact .inl ⟨rfl, fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is]), fun _ c => absurd c.isLt (by simp [is])⟩
  · exact .inl ⟨rfl, fun _ a b => Fin.ext (by have := (of_decide_eq_true is).1; have := a.isLt; have := b.isLt; simp only at *; omega), fun _ c j => (lone_empty is c).elim j, fun s c => .inl ⟨by obtain rfl := Fin.eq_zero s; exact is, rfl⟩, fun _ => below, fun _ c j => (lone_empty is c).elim j⟩
end Text

/-! ### Its words, given their parameters -/

variable {text : t.Text ζ} {E : Env ζ} {ℓ n m : Nat}
def args (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : IndArgs ζ ℓ n t.sig := ⟨η, levels, ps, nofun⟩
/-- The type at these parameters. -/
def kind (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Expr ζ ℓ n := (args η levels ps).ind 0 nofun
/-- The parameters among what a case is given. -/
def leading {count : Nat} (xs : Subst ζ ℓ (t.params + count) n) : Subst ζ ℓ t.params n := fun p => xs (p.castAdd count)
/-- A case, given its parameters and fields, and the value it holds. -/
def made (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) (xs : Subst ζ ℓ (t.params + t.fields case) n) (held : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (args η levels (leading xs)).ctor 0 case (fun f => xs (f.natAdd t.params)) fun _ => held
/-- A value taken apart: what is to be shown of each, and what shows it at each case. -/
def elimination (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin t.cases → Expr ζ ℓ n) : Eliminator ζ ℓ n t.sig :=
  ⟨args η levels ps, nofun, nofun, nofun, into, fun _ => motive, fun _ => minors, fun _ _ _ => .leaf⟩
def taken (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin t.cases → Expr ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := (elimination η levels ps into motive minors).apply 0 nofun of
theorem none_is {α : Fin 0 → Sort _} {f g : (i : Fin 0) → α i} : f = g := funext fun i => i.elim0
variable {η : Head ζ (.inductive t.sig)} {levels : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {into : Metalean.Level ℓ} {motive of held held' : Expr ζ ℓ n} {minors : Fin t.cases → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} {case : Fin t.cases} {xs xs' : Subst ζ ℓ (t.params + t.fields case) n}
theorem args_subst : (args η levels ps).subst σ = args η levels (ps.comp σ) := by simp only [args, IndArgs.subst]; congr 1; exact none_is
@[simp] theorem kind_subst : (kind η levels ps).subst σ = kind η levels (ps.comp σ) := by rw [kind, IndArgs.ind_subst, args_subst]; exact congrArg _ none_is
@[simp] theorem made_subst : (made η levels case xs held).subst σ = made η levels case (xs.comp σ) (held.subst σ) := by rw [made, IndArgs.ctor_subst, args_subst]; rfl
theorem elimination_subst : (elimination η levels ps into motive minors).subst σ = elimination η levels (ps.comp σ) into (motive.subst σ) fun case => (minors case).subst σ := by
  simp only [elimination, Eliminator.subst, args_subst]; congr 1 <;> exact none_is
@[simp] theorem taken_subst : (taken η levels ps into motive minors of).subst σ = taken η levels (ps.comp σ) into (motive.subst σ) (fun case => (minors case).subst σ) (of.subst σ) := by
  rw [taken, Eliminator.apply_subst, elimination_subst]; exact congrArg (fun f => Eliminator.apply _ _ f _) none_is
theorem comp_wk {count : Nat} {ps : Subst ζ ℓ count n} : ps.comp Subst.wk = fun p => (ps p).wk := funext fun _ => Expr.subst_wk _
@[simp] theorem kind_wk : (kind η levels ps).wk = kind η levels fun p => (ps p).wk := by rw [← Expr.subst_wk, kind_subst, comp_wk]

variable {Γ : Ctx ζ ℓ 0 n}
/-- What a case is given fits its parameters and fields. -/
def Text.whole (text : t.Text ζ) (case : Fin t.cases) : Ctx ζ t.levels 0 (t.params + t.fields case) := text.params ++ text.fields case _ (Nat.le_refl _)
theorem params_are (at_ : (E.get η).block = text.block) : (∀ p, E[Γ] ⊢ ps p ≡ ps' p : (E.get η).block.paramType levels ps p) ↔ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels} := by
  rw [at_]; exact (Inductive.forall_paramSubst text.block levels (Defeq E Γ)).symm
theorem args_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ (args η levels ps) ≡ (args η levels ps') args := ⟨rfl, rfl, (params_are at_).mpr same, fun i => i.elim0⟩
theorem kind_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ kind η levels ps ≡ kind η levels ps' : .sort t.level{levels} := by
  have := Defeq.indDF (E := E) (Γ := Γ) (a₁ := args η levels ps) (a₂ := args η levels ps') (s := 0) (is₁ := nofun) (is₂ := nofun) rfl rfl ((params_are at_).mpr same) (fun i => i.elim0) (fun i => i.elim0)
  rwa [show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
theorem leading_same (same : E[Γ] ⊢ xs ≡ xs' ⊣ (text.whole case){levels}) : E[Γ] ⊢ leading xs ≡ leading xs' ⊣ text.params{levels} := fun p => by
  have := same (p.castAdd _)
  rw [Text.whole, Ctx.instL_append] at this
  rw [Ctx.get_append, Expr.wkN_eq_subst, Expr.subst_subst] at this
  exact this
theorem fields_same (at_ : (E.get η).block = text.block) (same : E[Γ] ⊢ xs ≡ xs' ⊣ (text.whole case){levels}) (f : Fin (t.fields case)) :
    E[Γ] ⊢ xs (f.natAdd _) ≡ xs' (f.natAdd _) : ((E.get η).block.ctors 0 case).ordinaryFieldExpr levels (leading xs) (fun f => xs (f.natAdd _)) f := by
  have := same (f.natAdd _)
  have type := Ctx.get_subst_append_right text.params{levels} (text.fields case _ (Nat.le_refl _)){levels} (leading xs) (fun f => xs (f.natAdd _)) f
  rw [show Fin.append (leading xs) (fun f => xs (f.natAdd _)) = xs from Fin.append_castAdd_natAdd (f := xs), Ctx.proj_instL, Text.fields, Ctx.proj_ofEntries] at type
  rw [at_]
  rw [Text.whole, Ctx.instL_append, Text.fields, type] at this
  exact this
theorem holds_is (at_ : (E.get η).block = text.block) {fds : Subst ζ ℓ (t.fields case) n} {i} : ((E.get η).block.ctors 0 case).positiveFieldExpr (args η levels ps) fds i = kind η levels ps := by
  rw [at_]; exact congrArg _ none_is
/-- What is held is a value of the type, where the case holds one. -/
def Holds (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (case : Fin t.cases) (one other type : Expr ζ ℓ n) : Prop := t.holds case = true → E[Γ] ⊢ one ≡ other : type
theorem count_holds (i : Fin (t.holds case).toNat) : t.holds case = true := by
  cases is : t.holds case with
  | true => rfl
  | false => rw [is] at i; exact i.elim0
theorem made_same (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ xs ≡ xs' ⊣ (text.whole case){levels}) (each : Holds E Γ case held held' (kind η levels (leading xs))) :
    E[Γ] ⊢ made η levels case xs held ≡ made η levels case xs' held' : kind η levels (leading xs) := by
  have := Defeq.ctor_congr (s := 0) (c := case) (posFds₁ := fun _ => held) (posFds₂ := fun _ => held') sane (.id good) (args_same at_ (leading_same same)) (fields_same at_ same) (fun i => by
    rw [show (args η levels (leading xs) : IndArgs ζ ℓ n t.sig).head = η from rfl, holds_is at_]; exact each (count_holds i))
  rwa [show IndArgs.ind _ _ _ = kind η levels (leading xs) from congrArg _ none_is] at this
/-- What a case is given, where the whole has a type, is what it holds. -/
theorem made_inverted (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} (typed : E[Γ] ⊢ made η levels case xs held : A) : E[Γ] ⊢ xs ⊣ (text.whole case){levels} ∧ Holds E Γ case held held (kind η levels (leading xs)) := by
  obtain ⟨params, _, fields, positive⟩ := Defeq.ctor_typed sane good typed
  constructor
  · rw [show (args η levels (leading xs) : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at params fields
    have := Ctor.forall_ordinarySubst (I := text.block) (ctor := text.block.ctors 0 case) (Nat.le_refl _) (motive := Defeq E Γ) (ps₁ := leading xs) (ps₂ := leading xs) (fds₁ := fun f => xs (f.natAdd _)) (fds₂ := fun f => xs (f.natAdd _)) params fields
    rw [show Fin.append (leading xs) (fun f => xs (f.natAdd _)) = xs from Fin.append_castAdd_natAdd (f := xs)] at this
    exact this
  · intro holds
    have := positive ⟨0, by simp [holds]⟩
    rwa [show (args η levels (leading xs) : IndArgs ζ ℓ n t.sig).head = η from rfl, holds_is at_] at this

/-! ### A value taken apart -/

/-- The fields of a case at these parameters. -/
def Text.at (text : t.Text ζ) (case : Fin t.cases) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Ctx ζ ℓ n (n + t.fields case) := Ctx.substN ps _ (text.fields case _ (Nat.le_refl _)){levels}
/-- What shows it at a case given these fields: for the value the case holds and what is shown of that, what is to be shown of the case. -/
def shows (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (motive : Expr ζ ℓ n) (case : Fin t.cases) (xs : Subst ζ ℓ (t.params + t.fields case) n) : Expr ζ ℓ n :=
  if t.holds case then .forallE (kind η levels (leading xs)) (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (made η levels case (fun v => (xs v).wk.wk) (.var (Fin.last n).castSucc)))) else .app motive (made η levels case xs .prop)
/-- What shows it at a case. -/
def asks (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) : Expr ζ ℓ n :=
  (text.at case levels ps).pi (shows η levels (motive.wkN _) case (ps.liftN _))
theorem shows_opened (count : Nat) (low : count ≤ 1) (kind motive : Expr ζ ℓ n) (lifting : Lifting ζ ℓ n) (type : lifting.type = kind) (predicate : lifting.predicate = .app motive.wk (.var (Fin.last n))) (of : (more : Nat) → (Fin count → Expr ζ ℓ (n + more)) → Expr ζ ℓ (n + more)) :
    Ctx.pi (.app (motive.wkN (2 * count)) (of _ fun j => .var (Fin.natAdd n (⟨2 * j.val, by omega⟩ : Fin (2 * count))))) (Lifting.tele fun _ : Fin count => lifting) =
      if count = 1 then .forallE kind (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (of 2 fun _ => .var (Fin.last n).castSucc))) else .app motive (of 0 fun _ => .prop) := by
  subst type
  match count, low with
  | 0, _ => exact congrArg (Expr.app motive) (congrArg (of 0) none_is)
  | 1, _ =>
    simp only [Lifting.tele, Lifting.subst, predicate, ↓reduceIte]
    simp only [Ctx.pi, Tele.foldr, Expr.subst, Nat.mul_zero]
    rw [Expr.wk_subst_lift, Chain.subst_still, Chain.subst_still, show (Subst.wkN 0 : Subst ζ ℓ n (n + 0)).lift (Fin.last n) = .var (Fin.last n) from Subst.lift_last _]
    have same : (fun j : Fin 1 => (.var (Fin.natAdd n (⟨2 * j.val, by omega⟩ : Fin (2 * 1))) : Expr ζ ℓ (n + 2))) = fun _ => .var (Fin.last n).castSucc := funext fun i => by obtain rfl := Fin.eq_zero i; rfl
    exact congrArg (fun held : Fin 1 → Expr ζ ℓ (n + 2) => Expr.forallE lifting.type (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (of 2 held)))) same
theorem field_is (at_ : (E.get η).block = text.block) : Eliminator.field E (elimination η levels ps into motive minors) 0 case = fun _ => .ofEliminator ((elimination η levels ps into motive minors).subst (Subst.wkN _)) 0 nofun := by
  funext i
  rw [Eliminator.field, IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  exact congrArg _ none_is
theorem wkN_twice {e : Expr ζ ℓ n} {one two : Nat} : e.subst ((Subst.wkN one).comp (Subst.wkN two)) = (e.wkN one).wkN two := by rw [← Expr.subst_subst, Expr.wkN_eq_subst _ two, Expr.wkN_eq_subst _ one]; rfl
theorem leading_lifted {count : Nat} : leading (ps.liftN count) = fun p => (ps p).wkN count := funext fun p => Subst.liftN_castAdd ps p count
theorem asks_is (at_ : (E.get η).block = text.block) : (elimination η levels ps into motive minors).caseFnType E 0 case = asks text η levels ps motive case := by
  let of (more : Nat) (held : Fin (t.holds case).toNat → Expr ζ ℓ (n + t.fields case + more)) : Expr ζ ℓ (n + t.fields case + more) := (args η levels fun p => ((ps p).wkN _).wkN more).ctor 0 case (Expr.boundVars n _ more) held
  have := shows_opened (t.holds case).toNat (by cases t.holds case <;> simp) (kind η levels fun p => (ps p).wkN _) (motive.wkN (t.fields case)) (.ofEliminator ((elimination η levels ps into motive minors).subst (Subst.wkN _)) 0 nofun)
    (by change ((args η levels ps).subst (Subst.wkN _)).ind 0 _ = _; rw [args_subst, kind]; congr 2; funext p; exact (Expr.wkN_eq_subst _ _).symm)
    (by simp only [Lifting.ofEliminator, elimination, Eliminator.subst, Inductive.motiveResult]; rw [Expr.wkN_eq_subst]; rfl) of
  rw [Eliminator.caseFnType, Eliminator.caseTele, Ctx.pi, Tele.foldr_append, field_is at_, asks, Text.at]
  refine congrArg₂ Ctx.pi (Eq.trans ?_ (this.trans ?_)) ?_
  · refine congrArg (fun body => Ctx.pi body _) ?_
    simp only [Eliminator.caseType, Eliminator.iotaType, Inductive.motiveResult, elimination, Eliminator.subst, of]
    rw [args_subst]
    refine congrArg₂ Expr.app ?_ ?_
    · exact wkN_twice
    · refine congrArg (fun ps => IndArgs.ctor (args η levels ps) 0 case _ _) (funext fun p => wkN_twice)
  · by_cases holds : t.holds case = true
    · rw [ite_eq_left (show (t.holds case).toNat = 1 by rw [holds]; rfl), shows, ite_eq_left holds, leading_lifted, made]
      refine congrArg _ (congrArg _ (congrArg _ ?_))
      refine congrArg₂ (fun ps fds => IndArgs.ctor (args η levels ps) 0 case fds _) (funext fun p => ?_) (funext fun f => ?_)
      · rw [leading, Subst.liftN_castAdd]; rfl
      · rw [Subst.liftN_var, Chain.var_wk, Chain.var_wk]; rfl
    · rw [ite_eq_right (show ¬ (t.holds case).toNat = 1 by rw [Bool.eq_false_iff.mpr holds]; decide), shows, ite_eq_right holds, made, leading_lifted]
      refine congrArg _ (congrArg₂ (fun ps fds => IndArgs.ctor (args η levels ps) 0 case fds _) rfl (funext fun f => ?_))
      rw [Subst.liftN_var]; rfl
  · rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_]; rfl
theorem motive_is (at_ : (E.get η).block = text.block) {s} : (elimination η levels ps into motive minors).motiveType s E = .forallE (kind η levels ps) (.sort into) := by
  obtain rfl := Fin.eq_zero s
  rw [Eliminator.motiveType, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  change Expr.forallE (((args η levels ps).subst (Subst.wkN 0)).ind 0 _) _ = _
  rw [args_subst, kind]
  refine congrArg₂ (fun ps is => Expr.forallE (IndArgs.ind (args η levels ps) _ is) _) (funext fun p => ?_) none_is
  exact Chain.subst_still
theorem choices_same (at_ : (E.get η).block = text.block) (s c j) :
    E[Γ ++ ((E.get (elimination η levels ps into motive minors).args.head).block.ctors s c).ordinaryFieldTele (elimination η levels ps into motive minors).args.levels (elimination η levels ps into motive minors).args.params] ⊢
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j ≡
      [(elimination η levels ps into motive minors).subst (Subst.wkN _); (elimination η levels ps into motive minors).args.posField E s c j] (elimination η levels ps into motive minors).choices s c j := by
  rw [IndArgs.posField, show (elimination η levels ps into motive minors).args.head = η from rfl, at_]
  exact .leaf
/-- What a value is taken apart with. -/
structure Takes (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (into : Metalean.Level ℓ) (motive : Expr ζ ℓ n) (minors : Fin t.cases → Expr ζ ℓ n) : Prop where
  allowed : text.block.RecAllowed E into
  params : E[Γ] ⊢ ps ⊣ text.params{levels}
  what : E[Γ] ⊢ motive : .forallE (kind η levels ps) (.sort into)
  minors : ∀ case, E[Γ] ⊢ minors case : asks text η levels ps motive case
theorem taken_typed (at_ : (E.get η).block = text.block) (takes : Takes E Γ text η levels ps into motive minors) (of_ : E[Γ] ⊢ of : kind η levels ps) : E[Γ] ⊢ taken η levels ps into motive minors of : .app motive of := by
  rw [show taken η levels ps into motive minors of = (elimination η levels ps into motive minors).apply 0 (fun i => i.elim0) of from congrArg (fun is => Eliminator.apply _ _ is _) none_is]
  exact Defeq.recr (F₁ := elimination η levels ps into motive minors) (F₂ := elimination η levels ps into motive minors) (s := 0) (is₁ := fun i => i.elim0) (is₂ := fun i => i.elim0) (args_same at_ takes.params) rfl (fun i => i.elim0) (fun i => i.elim0) rfl (by rw [show (elimination η levels ps into motive minors).args.head = η from rfl, at_]; exact takes.allowed)
    (fun _ => by rw [motive_is at_]; exact takes.what) (fun s c => by obtain rfl := Fin.eq_zero s; rw [asks_is at_]; exact takes.minors c) (choices_same at_) (fun i => i.elim0) (by convert of_ using 1; exact congrArg _ none_is)
/-- A function given a case's fields, and what the case holds with what is shown of that, where it holds one. -/
def fed (case : Fin t.cases) (f : Expr ζ ℓ n) (xs : Subst ζ ℓ (t.params + t.fields case) n) (held shown : Expr ζ ℓ n) : Expr ζ ℓ n :=
  if t.holds case then .app (.app (f.apps fun p => xs (p.natAdd t.params)) held) shown else f.apps fun p => xs (p.natAdd t.params)
/-- It computes at each case to what shows it there, given what the case holds and that taken apart. -/
theorem taken_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (takes : Takes E Γ text η levels (leading xs) into motive minors) (fit : E[Γ] ⊢ xs ⊣ (text.whole case){levels}) (each : Holds E Γ case held held (kind η levels (leading xs))) :
    E[Γ] ⊢ taken η levels (leading xs) into motive minors (made η levels case xs held) ≡ fed case (minors case) xs held (taken η levels (leading xs) into motive minors held) : .app motive (made η levels case xs held) := by
  let F := elimination η levels (leading xs) into motive minors
  have head : F.args.head = η := rfl
  have params := (args_same (η := η) at_ takes.params).params
  have fields := fields_same at_ fit
  have a := fun s => (motive_is at_ (s := s) (into := into) (motive := motive) (minors := minors)) ▸ takes.what
  have b : ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c := fun s c => by obtain rfl := Fin.eq_zero s; rw [asks_is at_]; exact takes.minors c
  have c : ∀ i, E[Γ] ⊢ (fun _ => held) i : ((E.get F.args.head).block.ctors 0 case).positiveFieldExpr F.args (fun f => xs (f.natAdd _)) i := fun i => (holds_is (ps := leading xs) (fds := fun f => xs (f.natAdd _)) (i := i) at_).symm ▸ each (count_holds i)
  have allowed : (E.get F.args.head).block.RecAllowed E into := by rw [head, at_]; exact takes.allowed
  have left := Eliminator.iotaLhs_hasType (F := F) (s := 0) (c := case) sane (.id good) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have right := Eliminator.iotaRhs_hasType (F := F) (s := 0) (c := case) sane good params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) allowed a b (choices_same at_) fields c
  have type_is : F.iotaType E 0 case (fun f => xs (f.natAdd _)) (fun _ => held) = .app motive (made η levels case xs held) := rfl
  have left_is : F.iotaLhs E 0 case (fun f => xs (f.natAdd _)) (fun _ => held) = taken η levels (leading xs) into motive minors (made η levels case xs held) := congrArg (fun is => Eliminator.apply _ _ is _) none_is
  have right_is : F.iotaRhs E 0 case (fun f => xs (f.natAdd _)) (fun _ => held) = fed case (minors case) xs held (taken η levels (leading xs) into motive minors held) := by
    have shown : F.iotaIH E 0 case (fun f => xs (f.natAdd _)) (fun _ => held) = fun _ => taken η levels (leading xs) into motive minors held := by
      funext i
      rw [Eliminator.iotaIH, field_is at_]
      change ((Lifting.ofEliminator _ _ _).subst _).value.inst held = _
      rw [Lifting.ofEliminator_subst, Eliminator.subst_subst, Subst.wkN_comp_append, Eliminator.subst_id]
      simp only [Lifting.ofEliminator, Expr.inst]
      rw [Eliminator.apply_subst, Eliminator.subst_subst, Subst.wk_comp_extend, Eliminator.subst_id]
      exact congrArg₂ (fun is x => Eliminator.apply F 0 is x) none_is (Subst.extend_last _ _)
    rw [Eliminator.iotaRhs, shown, fed]
    have general : ∀ {count : Nat} (f : Expr ζ ℓ n) (y : Expr ζ ℓ n), count ≤ 1 → f.apps (Fin.interleave (fun _ : Fin count => held) fun _ => y) = if count = 1 then (f.app held).app y else f := by
      intro count f y low
      match count, low with
      | 0, _ => rfl
      | 1, _ => rfl
    refine (general _ _ (Bool.toNat_le _)).trans ?_
    by_cases holds : t.holds case = true
    · rw [ite_eq_left (show (t.holds case).toNat = 1 by rw [holds]; rfl), ite_eq_left holds]; rfl
    · rw [ite_eq_right (show ¬ (t.holds case).toNat = 1 by rw [Bool.eq_false_iff.mpr holds]; decide), ite_eq_right holds]; rfl
  have shown := takes.what.app (made_same at_ sane good fit each)
  rw [type_is, left_is] at left
  rw [type_is, right_is] at right
  rcases takes.allowed with large | rfl
  · have := Defeq.iota (F := F) (s := 0) (c := case) (by rw [head, at_]; exact large) params (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) a b (choices_same at_) fields c (by rw [type_is]; exact shown) (by rw [type_is, left_is]; exact left) (by rw [type_is, right_is]; exact right)
    rwa [type_is, left_is, right_is] at this
  · exact .proofIrrel shown left right

/-! ### A type of one case is no more than its fields -/

theorem projectible (lone : t.lone = true) (case : Fin t.cases) : IsStructure t.sig 0 case where
  ctor_unique := fun d => Fin.ext (by have := (of_decide_eq_true lone).1; have := d.isLt; have := case.isLt; simp only at *; omega)
  no_indices := Fin.isEmpty
  enabled := lone
  no_recursive := fun j => (Text.lone_empty lone case).elim j
  eta := lone
/-- The type of a field of a value: the type the case gives it, the fields before it each taken of the value. -/
def Text.taken_of (text : t.Text ζ) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (case : Fin t.cases) (place : Fin (t.fields case)) (of : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (text.field case place){levels}.subst (Fin.append ps fun before : Fin place => .proj before of)
theorem kind_at (lone : t.lone = true) (case : Fin t.cases) : (args η levels ps).ind 0 (projectible lone case).indices = kind η levels ps := congrArg _ none_is
theorem field_congruent (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (lone : t.lone = true) (case : Fin t.cases) (place : Fin (t.fields case)) {of of' : Expr ζ ℓ n} (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (same : E[Γ] ⊢ of ≡ of' : kind η levels ps) :
    E[Γ] ⊢ .proj place of ≡ .proj place of' : text.taken_of levels ps case place of := by
  have := (projectible lone case).projTerm_congr sane place (args_same (η := η) at_ params) (maj₁ := of) (maj₂ := of') (by rw [kind_at lone]; exact same)
  rw [Projectible.projType, show (args η levels ps : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
  exact this
theorem field_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lone : t.lone = true) (place : Fin (t.fields case)) (fit : E[Γ] ⊢ xs ⊣ (text.whole case){levels}) :
    E[Γ] ⊢ .proj place (made η levels case xs held) ≡ xs (place.natAdd _) : text.taken_of levels (leading xs) case place (made η levels case xs held) := by
  have h := (projectible lone case).toProjectible
  have := h.projection_ctor sane (.id good) (.inl place) (a := args η levels (leading xs)) (fs := fun f => xs (f.natAdd _)) (xs := fun _ => held) (args_same (η := η) at_ (leading_same fit)).params (fun i => i.elim0) (fields_same at_ fit) fun i => (Text.lone_empty lone case).elim i
  change E[Γ] ⊢ _ ≡ _ : h.projType _ _ _ _ at this
  rw [Projectible.projType, show (args η levels (leading xs) : IndArgs ζ ℓ n t.sig).head = η from rfl, at_] at this
  exact this
theorem eta (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (lone : t.lone = true) (case : Fin t.cases) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind η levels ps) :
    E[Γ] ⊢ of ≡ made η levels case (Fin.append ps fun place => .proj place of) held : kind η levels ps := by
  have h := projectible lone case
  have never : t.holds case = false := (of_decide_eq_true lone).2.1 case
  have lead : leading (Fin.append ps fun place : Fin (t.fields case) => .proj place of) = ps := funext fun p => Fin.append_left _ _ p
  have fit : E[Γ] ⊢ (Fin.append ps fun place : Fin (t.fields case) => .proj place of) ⊣ (text.whole case){levels} :=
    Ctor.forall_ordinarySubst (I := text.block) (ctor := text.block.ctors 0 case) (Nat.le_refl _) (motive := Defeq E Γ) ((Inductive.forall_paramSubst text.block levels (Defeq E Γ)).mp params) fun place => field_congruent at_ sane lone case place params of_
  have made_ := made_same (held := held) (held' := held) (η := η) at_ sane good fit fun holds => by rw [never] at holds; cases holds
  rw [lead] at made_
  have is : h.rebuildTerm (args η levels ps) of = made η levels case (Fin.append ps fun place => .proj place of) held := by
    rw [made, lead]
    exact congrArg₂ (fun f g => IndArgs.ctor (args η levels ps) 0 case f g) (funext fun f => (Fin.append_right ps (fun place : Fin (t.fields case) => .proj place of) f).symm) (funext fun i => (Text.lone_empty lone case).elim i)
  have type_is := kind_at (η := η) (levels := levels) (ps := ps) lone case
  have := Defeq.etaStruct (E := E) (Γ := Γ) (maj := of) (a := args η levels ps) (is := h.indices) h ((args_same (η := η) at_ params).params) (fun i => i.elim0) (type_is.symm ▸ of_) (by rw [is, type_is]; exact made_)
  rw [is, type_is] at this; exact this.symm
/-- The type is no function's. -/
theorem kind_never (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : ¬ E[Γ] ⊢ kind η levels ps ≡ .forallE domain body typ := fun same => by
  have e := congrArg unpack (typeValue_eq sane good same)
  simp [value, kind, IndArgs.ind, eval_eq E Γ (.ind ..), eval_pi, pi, evaluate, inductiveCode] at e

/-! ### Its words as closed functions of all they take -/

variable (text η levels) in
/-- The type, a function of its parameters. -/
def type_word : Expr ζ ℓ 0 := text.params{levels}.lam (kind η levels .var)
/-- The type given parameters. -/
def called (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Expr ζ ℓ n := (type_word text η levels).wkClosed.apps ps
/-- A case, a function of its parameters and fields, and of the value it holds. -/
def case_word (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 :=
  (text.whole case){levels}.lam (if t.holds case then .lam (called text η levels (leading .var)) (made η levels case (fun v => (Expr.var v).wk) (.var (Fin.last _))) else made η levels case .var .prop)
/-- Its type. -/
def case_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 :=
  (text.whole case){levels}.pi (if t.holds case then .forallE (called text η levels (leading .var)) (called text η levels (leading .var)).wk else called text η levels (leading .var))
/-- A case given these. -/
def cased (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (case : Fin t.cases) (xs : Subst ζ ℓ (t.params + t.fields case) n) (held : Expr ζ ℓ n) : Expr ζ ℓ n :=
  if t.holds case then .app ((case_word text η levels case).wkClosed.apps xs) held else (case_word text η levels case).wkClosed.apps xs
@[simp] theorem called_subst : (called text η levels ps).subst σ = called text η levels (ps.comp σ) := by rw [called, Expr.subst_apps, Expr.wkClosed_subst]; rfl
@[simp] theorem cased_subst : (cased text η levels case xs held).subst σ = cased text η levels case (xs.comp σ) (held.subst σ) := by
  unfold cased; split <;> simp only [Expr.subst, Expr.subst_apps, Expr.wkClosed_subst]
theorem params_right (right : text.Right E) : E[text.params{levels}] ⊢ ok := right.params.instLevel levels
theorem whole_right (right : text.Right E) (case : Fin t.cases) : E[(text.whole case){levels}] ⊢ ok := by
  have := ((Text.block_right right).ctors 0 case).ordinaryTele levels
  rw [Text.whole, Ctx.instL_append]
  exact this.appendCtxWF (params_right right)
theorem var_fits {k : Nat} {Δ : Ctx ζ ℓ 0 k} (whole : E[Δ] ⊢ ok) : E[Δ] ⊢ Expr.var ⊣ Δ := .id whole
theorem type_typed (at_ : (E.get η).block = text.block) (right : text.Right E) : E[.nil] ⊢ type_word text η levels : text.params{levels}.pi (.sort t.level{levels}) :=
  closed_typed (params_right right) (kind_same at_ (var_fits (params_right right)))
theorem called_is (at_ : (E.get η).block = text.block) (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) : E[Γ] ⊢ called text η levels ps ≡ kind η levels ps : .sort t.level{levels} := by
  have := closed_applied (params_right right) (kind_same (η := η) at_ (var_fits (params_right right))) fit
  rwa [kind_subst] at this
theorem case_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : Fin t.cases) : E[(text.whole case){levels}] ⊢ (if t.holds case then .lam (called text η levels (leading .var)) (made η levels case (fun v => (Expr.var v).wk) (.var (Fin.last _))) else made η levels case .var .prop) :
    if t.holds case then .forallE (called text η levels (leading .var)) (called text η levels (leading .var)).wk else called text η levels (leading .var) := by
  have good := whole_right (levels := levels) right case
  have fit := var_fits good
  have is := called_is at_ right (leading_same fit)
  split
  · next holds =>
    have good' := good.snoc ⟨_, is.left⟩
    have same : (called text η levels (leading Expr.var)).wk = called text η levels (leading fun v => (Expr.var v : Expr ζ ℓ (t.params + t.fields case)).wk) := by rw [← Expr.subst_wk, called_subst, comp_wk]; rfl
    have fit' : E[((text.whole case){levels}).snoc (called text η levels (leading .var))] ⊢ (fun v => (Expr.var v).wk) ⊣ (text.whole case){levels} := fun v => by
      have := (fit v).wk (called text η levels (leading .var))
      rwa [← Expr.subst_wk _, ← Expr.subst_wk ((Ctx.get _ _).subst _), Expr.subst_subst, Expr.subst_wk, comp_wk] at this
    have is' := called_is at_ right (leading_same fit')
    have last := is.left.varLast
    rw [same] at last
    have inner := made_same (held := .var (Fin.last _)) (held' := .var (Fin.last _)) at_ sane good' fit' fun _ => .defeqDF is' last
    have := Defeq.defeqDF is'.symm inner
    rw [← same] at this
    exact .lamDF is.left (is.left.wk _) (is.left.wk _) this this
  · next holds => exact .defeqDF is.symm (made_same at_ sane good fit fun is => absurd is holds)
theorem case_word_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (case : Fin t.cases) : E[.nil] ⊢ case_word text η levels case : case_type text η levels case := closed_typed (whole_right right case) (case_typed at_ sane right case)
theorem cased_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (right : text.Right E) (fit : E[Γ] ⊢ xs ⊣ (text.whole case){levels}) (each : Holds E Γ case held held (kind η levels (leading xs))) : E[Γ] ⊢ cased text η levels case xs held ≡ made η levels case xs held : kind η levels (leading xs) := by
  have is := called_is at_ right (leading_same fit)
  have := closed_applied (whole_right right case) (case_typed (η := η) at_ sane right case) fit
  unfold cased case_word
  by_cases holds : t.holds case = true
  · rw [ite_eq_left holds] at this
    rw [ite_eq_left holds] at this ⊢
    have lead : (leading (Expr.var : Subst ζ ℓ _ _)).comp xs = leading xs := rfl
    simp only [Expr.subst, called_subst, made_subst, Expr.wk_subst_lift, lead] at this
    have given_ := this.app (.defeqDF is.symm (each holds))
    have last := given_.trans (Chain.lambda_applied sane good given_.right)
    rw [Expr.inst, made_subst, Expr.inst_wk] at last
    have still : Subst.comp (Subst.comp (fun v => (Expr.var v).wk) xs.lift) (Subst.id.extend held) = xs := funext fun v => by
      simp only [Subst.comp, Expr.wk_subst_lift, Expr.subst, Expr.wk_subst_extend, Expr.subst_id]
    rw [still] at last
    simp only [Expr.subst, Subst.lift_last, Subst.extend_last] at last
    rw [ite_eq_left holds]
    exact .defeqDF is last
  · rw [ite_eq_right holds, ite_eq_right holds] at this
    rw [ite_eq_right holds, ite_eq_right holds]
    rw [called_subst, made_subst] at this
    have := (Defeq.defeqDF is this)
    refine this.trans (made_same at_ sane good fit fun is => absurd is holds)

/-- A value of a type of one case is the case, given its fields. -/
theorem eta_cased (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (right : text.Right E) (lone : t.lone = true) (case : Fin t.cases) (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (of_ : E[Γ] ⊢ of : kind η levels ps) :
    E[Γ] ⊢ of ≡ cased text η levels case (Fin.append ps fun place => .proj place of) .prop : kind η levels ps := by
  have never : t.holds case = false := (of_decide_eq_true lone).2.1 case
  have eta_ := eta (held := .prop) at_ sane good lone case params of_
  have lead : leading (Fin.append ps fun place : Fin (t.fields case) => .proj place of) = ps := funext fun p => Fin.append_left _ _ p
  have cased_ := cased_is (held := .prop) at_ sane good right (made_inverted at_ sane good eta_.right).1 fun is => absurd (never.symm.trans is) nofun
  rw [lead] at cased_
  exact eta_.trans cased_.symm
theorem Text.taken_of_is (case : Fin t.cases) (place : Fin (t.fields case)) : text.taken_of levels ps case place of = ((text.field case place){levels}).subst (Fin.append ps fun before : Fin place => .proj before of) := rfl

/-! ### Its recursor, a function of its parameters, of what is to be shown, of what shows it at each case, and of a value -/

/-- What shows it at a case given these fields, the type and the case as functions of what they take. -/
def tells (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (motive : Expr ζ ℓ n) (case : Fin t.cases) (xs : Subst ζ ℓ (t.params + t.fields case) n) : Expr ζ ℓ n :=
  if t.holds case then .forallE (called text η levels (leading xs)) (.forallE (.app motive.wk (.var (Fin.last n))) (.app motive.wk.wk (cased text η levels case (fun v => (xs v).wk.wk) (.var (Fin.last n).castSucc)))) else .app motive (cased text η levels case xs .prop)
def asked (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) (motive : Expr ζ ℓ n) (case : Fin t.cases) : Expr ζ ℓ n :=
  (text.at case levels ps).pi (tells text η levels (motive.wkN _) case (ps.liftN _))
theorem wk_wk {e : Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (e.wk.wk).subst σ.lift.lift = (e.subst σ).wk.wk := by rw [Expr.wk_subst_lift, Expr.wk_subst_lift]
theorem tells_subst : (tells text η levels motive case xs).subst σ = tells text η levels (motive.subst σ) case (xs.comp σ) := by
  unfold tells
  split
  · simp only [Expr.subst, called_subst, cased_subst, Expr.wk_subst_lift, Subst.lift_last, Subst.lift_castSucc, Chain.var_wk]
    rw [show Subst.comp (fun v => (xs v).wk.wk) σ.lift.lift = fun v => (xs.comp σ v).wk.wk from funext fun v => wk_wk]; rfl
  · simp only [Expr.subst, cased_subst]
theorem at_subst : (text.at case levels ps).substN σ (t.fields case) = text.at case levels (ps.comp σ) := Ctx.substN_substN ..
theorem asked_subst : (asked text η levels ps motive case).subst σ = asked text η levels (ps.comp σ) (motive.subst σ) case := by
  rw [asked, Ctx.pi_subst, at_subst, tells_subst, asked, Expr.wkN_subst]
  refine congrArg (fun xs => Ctx.pi (tells text η levels _ case xs) _) ?_
  exact Subst.liftN_comp ..
theorem at_right (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) (case : Fin t.cases) : E[Γ] ⊢ (text.at case levels ps) ctx := (((Text.block_right right).ctors 0 case).ordinaryTele levels).substitution fit
theorem lifted_fits (right : text.Right E) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) (case : Fin t.cases) : E[Γ ++ text.at case levels ps] ⊢ ps.liftN (t.fields case) ⊣ (text.whole case){levels} := by
  rw [Text.whole, Ctx.instL_append]
  exact fit.liftN (((Text.block_right right).ctors 0 case).ordinaryTele levels)
theorem fits_wk (fit : E[Γ] ⊢ xs ⊣ (text.whole case){levels}) {type : Expr ζ ℓ n} : E[Γ.snoc type] ⊢ (fun v => (xs v).wk) ⊣ (text.whole case){levels} := fun v => by
  have := (fit v).wk type
  rwa [← Expr.subst_wk ((Ctx.get _ _).subst _), Expr.subst_subst, comp_wk] at this
theorem function_wk' {type : Expr ζ ℓ n} : (Expr.forallE type (.sort into)).wk = .forallE type.wk (.sort into) := Chain.function_wk
theorem tells_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ xs ⊣ (text.whole case){levels}) (what : E[Γ] ⊢ motive : .forallE (kind η levels (leading xs)) (.sort into)) : ∃ u, E[Γ] ⊢ tells text η levels motive case xs ≡ shows η levels motive case xs : .sort u := by
  unfold tells shows
  split
  · next holds =>
    have k_ := called_is at_ right (leading_same fit)
    have good_ := good.snoc ⟨_, k_.left⟩
    have fit_ := fits_wk fit (type := called text η levels (leading xs))
    have what_ := what.wk (called text η levels (leading xs))
    rw [function_wk', kind_wk] at what_
    have last_ : E[Γ.snoc (called text η levels (leading xs))] ⊢ .var (Fin.last n) : kind η levels (leading fun v => (xs v).wk) := by
      have := Defeq.defeqDF (k_.wk _) k_.left.varLast
      rwa [kind_wk] at this
    have one := what_.app last_
    have good__ := good_.snoc ⟨_, one⟩
    have fit__ := fits_wk fit_ (type := .app motive.wk (.var (Fin.last n)))
    have what__ := what_.wk (.app motive.wk (.var (Fin.last n)))
    rw [function_wk', kind_wk] at what__
    have last__ := last_.wk (.app motive.wk (.var (Fin.last n)))
    rw [kind_wk, Chain.var_wk] at last__
    have two := what__.app (cased_is at_ sane good__ right fit__ (held := .var (Fin.last n).castSucc) fun _ => last__)
    have snoc_ := fun {e e' : Expr ζ ℓ (n + 1)} {l} (h : E[Γ.snoc (called text η levels (leading xs))] ⊢ e ≡ e' : .sort l) => k_.snocConv h
    have inner := Defeq.forallEDF one two two
    exact ⟨_, .forallEDF k_ inner (snoc_ inner)⟩
  · next holds => exact ⟨_, what.app (cased_is at_ sane good right fit fun is => absurd is holds)⟩
theorem kind_wkN {count : Nat} : (kind η levels ps).wkN count = kind η levels (leading (ps.liftN count)) := by rw [leading_lifted, Expr.wkN_eq_subst, kind_subst]; congr 1; funext p; exact (Expr.wkN_eq_subst _ _).symm
theorem asked_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) (what : E[Γ] ⊢ motive : .forallE (kind η levels ps) (.sort into)) (case : Fin t.cases) :
    ∃ u, E[Γ] ⊢ asked text η levels ps motive case ≡ asks text η levels ps motive case : .sort u := by
  have good_ := (at_right right fit case).appendCtxWF good
  have what_ := what.wkN (Δ := text.at case levels ps)
  have type_is : (Expr.forallE (kind η levels ps) (.sort into)).wkN (t.fields case) = .forallE (kind η levels (leading (ps.liftN (t.fields case)))) (.sort into) := by
    rw [← kind_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst]; rfl
  rw [type_is] at what_
  obtain ⟨_, same⟩ := tells_is at_ sane right good_ (lifted_fits right fit case) what_
  exact pi_same good_ same
/-- What a type's recursor and its rules share, as one: the parameters, what is to be shown, and what shows it at each case. -/
abbrev Shares (t : Template) (ζ : Sigs) (ℓ n : Nat) := Subst ζ ℓ (t.params + 1 + t.cases) n
namespace Shares
def leads (xs : Shares t ζ ℓ n) : Subst ζ ℓ t.params n := fun p => xs (p.castSucc.castAdd t.cases)
def goal (xs : Shares t ζ ℓ n) : Expr ζ ℓ n := xs ((Fin.last t.params).castAdd t.cases)
def shown (xs : Shares t ζ ℓ n) : Fin t.cases → Expr ζ ℓ n := fun case => xs (case.natAdd (t.params + 1))
end Shares
/-- What they are, as binders. -/
def shared (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Ctx ζ ℓ 0 (t.params + 1 + t.cases) :=
  (text.params{levels}.snoc (.forallE (called text η levels .var) (.sort into))) ++ Ctx.ofTypes fun case => asked text η levels (fun p : Fin t.params => .var p.castSucc) (.var (Fin.last t.params)) case
variable {all : Shares t ζ ℓ n}
theorem shared_fits : E[Γ] ⊢ all ⊣ shared text η levels into ↔ E[Γ] ⊢ all.leads ⊣ text.params{levels} ∧ E[Γ] ⊢ all.goal : .forallE (called text η levels all.leads) (.sort into) ∧ ∀ case, E[Γ] ⊢ all.shown case : asked text η levels all.leads all.goal case := by
  have early : ∀ {e : Expr ζ ℓ (t.params + 1)}, (e.wkN t.cases).subst all = e.subst fun p => all (p.castAdd t.cases) := fun {e} => by rw [Expr.wkN_eq_subst, Expr.subst_subst]; rfl
  have asks_ : ∀ case, (asked text η levels (fun p : Fin t.params => (.var p.castSucc : Expr ζ ℓ (t.params + 1))) (.var (Fin.last t.params)) case).subst (fun p => all (p.castAdd t.cases)) = asked text η levels all.leads all.goal case := fun case => by rw [asked_subst]; rfl
  have what_ : (Expr.forallE (called text η levels .var) (.sort into)).subst (Fin.init fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) = .forallE (called text η levels all.leads) (.sort into) := by rw [Expr.subst, called_subst]; rfl
  constructor
  · intro fit
    have first : E[Γ] ⊢ (fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) ⊣ (text.params{levels}.snoc (.forallE (called text η levels .var) (.sort into))) := fun p => by
      have := fit (p.castAdd t.cases)
      rwa [shared, Ctx.get_append, early] at this
    obtain ⟨params, what⟩ := fits_more.mp first
    rw [what_] at what
    refine ⟨params, what, fun case => ?_⟩
    have := fit (case.natAdd (t.params + 1))
    rwa [shared, Ctx.get_append_ofTypes, early, asks_] at this
  · rintro ⟨params, what, minors⟩ p
    induction p using Fin.addCases with
    | left p =>
      have first := (fits_more (xs := fun p : Fin (t.params + 1) => all (p.castAdd t.cases)) (t := .forallE (called text η levels .var) (.sort into))).mpr ⟨params, by rw [what_]; exact what⟩ p
      rw [shared, Ctx.get_append, early]; exact first
    | right case => rw [shared, Ctx.get_append_ofTypes, early, asks_]; exact minors case
theorem shared_takes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : Takes E Γ text η levels all.leads into all.goal all.shown := by
  obtain ⟨params, what, minors⟩ := shared_fits.mp fit
  have is := called_is (η := η) at_ right params
  have what_ : E[Γ] ⊢ all.goal : .forallE (kind η levels all.leads) (.sort into) := .defeqDF (.forallEDF is .sortDF .sortDF) what
  exact ⟨allowed, params, what_, fun case => .defeqDF (asked_is at_ sane right good params what_ case).choose_spec (minors case)⟩
theorem shared_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[shared text η levels into] ⊢ ok := by
  have params := params_right (levels := levels) right
  have k_ := called_is (η := η) at_ right (var_fits params)
  have f_ : E[text.params{levels}] ⊢ .forallE (called text η levels .var) (.sort into) : .sort _ := .forallEDF k_.left .sortDF .sortDF
  have good := params.snoc ⟨_, f_⟩
  have both := fits_more.mp (var_fits good)
  have still : ∀ {type : Expr ζ ℓ t.params}, type.subst (Fin.init Expr.var) = type.wk := fun {type} => by rw [← Expr.subst_wk]; rfl
  refine TeleWF.appendCtxWF (P := fun _ => True) (.ofTypes fun case => ?_) good
  have first := both.1
  have is := called_is (η := η) at_ right first
  have what := both.2
  rw [Expr.subst, called_subst] at what
  obtain ⟨u, same⟩ := asked_is (motive := .var (Fin.last t.params)) at_ sane right good first (into := into) (.defeqDF (.forallEDF is .sortDF .sortDF) what) case
  exact ⟨u, trivial, same.left⟩
/-- What every function of the shared takes, seen from under more binders. -/
def Shares.wk (all : Shares t ζ ℓ n) : Shares t ζ ℓ (n + 1) := fun p => (all p).wk
theorem shared_wk {type : Expr ζ ℓ n} (fit : E[Γ] ⊢ all ⊣ shared text η levels into) : E[Γ.snoc type] ⊢ all.wk ⊣ shared text η levels into := fun v => by
  have := (fit v).wk type
  rwa [← Expr.subst_wk ((Ctx.get _ _).subst _), Expr.subst_subst, comp_wk] at this
/-- The recursor: a value taken apart. -/
def recursor (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Expr.var
  (shared text η levels into).lam (.lam (called text η levels all.leads) (taken η levels all.wk.leads into all.wk.goal all.wk.shown (.var (Fin.last _))))
def recursor_type (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) : Expr ζ ℓ 0 :=
  let all : Shares t ζ ℓ _ := Expr.var
  (shared text η levels into).pi (.forallE (called text η levels all.leads) (.app all.wk.goal (.var (Fin.last _))))
theorem recursor_body (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) :
    E[shared text η levels into] ⊢ .lam (called text η levels (Shares.leads (t := t) .var)) (taken η levels (Shares.wk (t := t) .var).leads into (Shares.wk (t := t) .var).goal (Shares.wk (t := t) .var).shown (.var (Fin.last _))) :
      .forallE (called text η levels (Shares.leads (t := t) .var)) (.app (Shares.wk (t := t) .var).goal (.var (Fin.last _))) := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  have fit := var_fits good
  have k_ := called_is (η := η) at_ right (shared_fits.mp fit).1
  have good_ := good.snoc ⟨_, k_.left⟩
  have last := Defeq.defeqDF (k_.wk _) k_.left.varLast
  rw [kind_wk] at last
  have inner := taken_typed at_ (shared_takes at_ sane right good_ allowed (shared_wk fit)) last
  obtain ⟨_, t_⟩ := inner.regular
  exact .lamDF k_.left t_ t_ inner inner
theorem recursor_typed (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (allowed : text.block.RecAllowed E into) : E[.nil] ⊢ recursor text η levels into : recursor_type text η levels into :=
  closed_typed (shared_right at_ sane right) (recursor_body at_ sane right allowed)
/-- Whatever of such a type is given to the recursor is taken apart. -/
theorem recursor_applied (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (of_ : E[Γ] ⊢ of : kind η levels all.leads) :
    E[Γ] ⊢ ((recursor text η levels into).wkClosed.apps all).app of ≡ taken η levels all.leads into all.goal all.shown of : .app all.goal of := by
  have first := closed_applied (shared_right at_ sane right) (recursor_body (levels := levels) at_ sane right allowed) fit
  have k_ := called_is (η := η) at_ right (shared_fits.mp fit).1
  simp only [Expr.subst] at first
  rw [called_subst] at first
  have whole := first.app (.defeqDF k_.symm of_)
  have last := whole.trans (Chain.lambda_applied sane good whole.right)
  simp only [Expr.inst, taken_subst, Expr.subst, Subst.lift_last, Subst.extend_last] at last
  have still : ∀ p, (((Expr.var p : Expr ζ ℓ (t.params + 1 + t.cases)).wk).subst (Subst.lift all)).subst (Subst.id.extend of) = all p := fun p => by rw [Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.subst_id]; rfl
  rw [show ((Shares.wk (t := t) (.var : Shares t ζ ℓ _)).leads.comp (Subst.lift all)).comp (Subst.id.extend of) = all.leads from funext fun p => still _] at last
  simp only [Shares.goal, Shares.shown, Shares.wk, still] at last ⊢
  exact last

/-! ### What the recursor computes to, as a function of the same and of the fields -/

/-- The parameters and fields of a case, where the shared and the fields are given. -/
def joined (case : Fin t.cases) (all : Shares t ζ ℓ n) (fds : Subst ζ ℓ (t.fields case) n) : Subst ζ ℓ (t.params + t.fields case) n := Fin.append all.leads fds
theorem joined_leading {fds : Subst ζ ℓ (t.fields case) n} : leading (joined case all fds) = all.leads := funext fun p => Fin.append_left _ _ p
theorem joined_field {fds : Subst ζ ℓ (t.fields case) n} (f : Fin (t.fields case)) : joined case all fds (f.natAdd _) = fds f := Fin.append_right _ _ f
/-- The recursor given the shared and a value. -/
def again (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (all : Shares t ζ ℓ n) (of : Expr ζ ℓ n) : Expr ζ ℓ n := ((recursor text η levels into).wkClosed.apps all).app of
theorem again_subst : (again text η levels into all of).subst σ = again text η levels into (all.comp σ) (of.subst σ) := by rw [again, Expr.subst, Expr.subst_apps, Expr.wkClosed_subst]; rfl
theorem fed_subst {f : Expr ζ ℓ n} {held shown : Expr ζ ℓ n} : (fed case f xs held shown).subst σ = fed case (f.subst σ) (xs.comp σ) (held.subst σ) (shown.subst σ) := by
  unfold fed; split <;> simp only [Expr.subst, Expr.subst_apps]
/-- What the rule at a case is in: the shared, and the case's fields. -/
def beside (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : Fin t.cases) : Ctx ζ ℓ 0 (t.params + 1 + t.cases + t.fields case) := shared text η levels into ++ text.at case levels (Shares.leads (t := t) .var)
/-- The shared and the fields among these. -/
def before {count : Nat} (xs : Subst ζ ℓ (t.params + 1 + t.cases + count) n) : Shares t ζ ℓ n := fun p => xs (p.castAdd count)
def fields_of (case : Fin t.cases) (xs : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) n) : Subst ζ ℓ (t.fields case) n := fun f => xs (f.natAdd _)
/-- What the recursor computes to at a case. -/
def rule (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : Fin t.cases) : Expr ζ ℓ 0 :=
  let xs : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) _ := Expr.var
  (beside text η levels into case).lam
    (if t.holds case then .lam (called text η levels (before xs).leads) (fed case ((before xs).shown case).wk (fun v => (joined case (before xs) (fields_of case xs) v).wk) (.var (Fin.last _)) (again text η levels into (before xs).wk (.var (Fin.last _))))
      else fed case ((before xs).shown case) (joined case (before xs) (fields_of case xs)) .prop .prop)
/-- The rule given these. -/
def ruled (text : t.Text ζ) (η : Head ζ (.inductive t.sig)) (levels : Fin t.levels → Metalean.Level ℓ) (into : Metalean.Level ℓ) (case : Fin t.cases) (xs : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) n) (held : Expr ζ ℓ n) : Expr ζ ℓ n :=
  if t.holds case then .app ((rule text η levels into case).wkClosed.apps xs) held else (rule text η levels into case).wkClosed.apps xs
theorem beside_fits {xs : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) n} : E[Γ] ⊢ xs ⊣ beside text η levels into case ↔ E[Γ] ⊢ before xs ⊣ shared text η levels into ∧ E[Γ] ⊢ joined case (before xs) (fields_of case xs) ⊣ (text.whole case){levels} := by
  have xs_is : xs = Fin.append (before xs) (fields_of case xs) := (Fin.append_castAdd_natAdd (f := xs)).symm
  have first : ∀ p, (Ctx.get (p.castAdd (t.fields case)) (beside text η levels into case)).subst xs = (Ctx.get p (shared text η levels into)).subst (before xs) := fun p => by
    rw [beside, Ctx.get_append, Expr.wkN_eq_subst, Expr.subst_subst]; rfl
  have at_field : ∀ f : Fin (t.fields case), (Ctx.get (f.natAdd _) (beside text η levels into case)).subst xs = (Ctx.get (f.natAdd _) (text.whole case){levels}).subst (joined case (before xs) (fields_of case xs)) := fun f => by
    rw [Text.whole, Ctx.instL_append, joined, Ctx.get_subst_append_right]
    have := Ctx.get_subst_append_right (shared text η levels into) (text.at case levels (Shares.leads (t := t) .var)) (before xs) (fields_of case xs) f
    rw [← xs_is] at this
    rw [beside, this, Text.at, Ctx.proj_substN, Expr.subst_subst, Subst.liftN_comp_append]; rfl
  constructor
  · intro fit
    have early : E[Γ] ⊢ before xs ⊣ shared text η levels into := fun p => first p ▸ fit (p.castAdd _)
    refine ⟨early, fun p => ?_⟩
    induction p using Fin.addCases with
    | left p =>
      have := (shared_fits.mp early).1 p
      rw [Text.whole, Ctx.instL_append, Ctx.get_append, Expr.wkN_eq_subst, Expr.subst_subst]
      change Defeq E Γ _ _ ((Ctx.get p text.params{levels}).subst (leading (joined case (before xs) (fields_of case xs))))
      rw [joined_leading]
      rw [show joined case (before xs) (fields_of case xs) (p.castAdd _) = (before xs).leads p from Fin.append_left _ _ p]; exact this
    | right f =>
      rw [← at_field, show joined case (before xs) (fields_of case xs) (f.natAdd _) = xs (f.natAdd _) from Fin.append_right _ _ f]; exact fit _
  · rintro ⟨early, late⟩ p
    induction p using Fin.addCases with
    | left p => rw [first]; exact early p
    | right f =>
      have := late (f.natAdd _)
      rw [show joined case (before xs) (fields_of case xs) (f.natAdd _) = xs (f.natAdd _) from Fin.append_right _ _ f] at this
      rw [at_field]; exact this
theorem beside_right (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) : E[beside text η levels into case] ⊢ ok := by
  have good := shared_right (levels := levels) (into := into) at_ sane right
  exact (at_right right (shared_fits.mp (var_fits good)).1 case).appendCtxWF good
/-- What a rule is, given these: what shows it at the case, at the fields, what the case holds and the recursor at that. -/
theorem fed_again (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) (fit : E[Γ] ⊢ all ⊣ shared text η levels into) (lead : leading xs = all.leads) (fits : E[Γ] ⊢ xs ⊣ (text.whole case){levels}) (each : Holds E Γ case held held (kind η levels all.leads)) :
    E[Γ] ⊢ taken η levels all.leads into all.goal all.shown (made η levels case xs held) ≡ fed case (all.shown case) xs held (again text η levels into all held) : .app all.goal (made η levels case xs held) := by
  have takes := shared_takes at_ sane right good allowed fit
  have first := taken_computes (held := held) at_ sane good (lead ▸ takes) fits (lead ▸ each)
  rw [lead] at first
  refine first.trans ?_
  have late := first.right
  unfold fed at late ⊢
  by_cases holds : t.holds case = true
  · rw [ite_eq_left holds] at late ⊢
    rw [ite_eq_left holds]
    obtain ⟨_, _, f_, x_, same⟩ := Defeq.app_inv late
    have again_ := recursor_applied at_ sane right good allowed fit (each holds)
    exact (late.uniqTy sane good (f_.app x_)).symm.conv (f_.app ((again_.right.uniqTy sane good x_).conv again_.symm))
  · rw [ite_eq_right holds] at late ⊢
    rw [ite_eq_right holds]; exact late
theorem ruled_is (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) {xs : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) n} (fit : E[Γ] ⊢ xs ⊣ beside text η levels into case) (each : Holds E Γ case held held (kind η levels (before xs).leads)) :
    ∃ A, E[Γ] ⊢ ruled text η levels into case xs held ≡ fed case ((before xs).shown case) (joined case (before xs) (fields_of case xs)) held (again text η levels into (before xs) held) : A := by
  have good_ := beside_right (levels := levels) (into := into) (case := case) at_ sane right
  obtain ⟨early, late⟩ := beside_fits.mp (var_fits good_)
  by_cases holds : t.holds case = true
  · have k_ := called_is (η := η) at_ right (shared_fits.mp early).1
    have good__ := good_.snoc ⟨_, k_.left⟩
    have last := Defeq.defeqDF (k_.wk _) k_.left.varLast
    rw [kind_wk] at last
    have inner := (fed_again (held := .var (Fin.last _)) at_ sane right good__ allowed (shared_wk early) (xs := fun v => (joined case (before .var) (fields_of case .var) v).wk) (by funext p; exact congrArg Expr.wk (congrFun joined_leading p)) (fits_wk late) fun _ => last).right
    obtain ⟨_, t_⟩ := inner.regular
    have first := closed_applied good_ (.lamDF k_.left t_ t_ inner inner) fit
    simp only [Expr.subst] at first
    rw [called_subst] at first
    have is := called_is (η := η) at_ right (shared_fits.mp (beside_fits.mp fit).1).1
    have whole := first.app (.defeqDF is.symm (each holds))
    have both := whole.trans (Chain.lambda_applied sane good whole.right)
    rw [Expr.inst, fed_subst, fed_subst, again_subst, again_subst] at both
    have still : ∀ e : Expr ζ ℓ (t.params + 1 + t.cases + t.fields case), (e.wk.subst xs.lift).subst (Subst.id.extend held) = e.subst xs := fun e => by rw [Expr.wk_subst_lift, Expr.wk_subst_extend, Expr.subst_id]
    have joined_ : Subst.comp (Subst.comp (fun v => (joined case (before .var) (fields_of case (.var : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) _)) v).wk) xs.lift) (Subst.id.extend held) = joined case (before xs) (fields_of case xs) := funext fun v => by
      simp only [Subst.comp, still]
      induction v using Fin.addCases with
      | left p => simp only [joined, Fin.append_left]; rfl
      | right f => simp only [joined, Fin.append_right]; rfl
    have shares_ : Subst.comp (Subst.comp (Shares.wk (t := t) (before (.var : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) _))) xs.lift) (Subst.id.extend held) = before xs := funext fun v => still _
    rw [joined_, shares_, show Expr.subst (Subst.id.extend held) (Expr.subst xs.lift ((before (.var : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) _)).wk.shown case)) = (before xs).shown case from still _] at both
    simp only [Expr.subst, Subst.lift_last, Subst.extend_last] at both
    exact ⟨_, by simp only [ruled, rule, holds, ↓reduceIte]; exact both⟩
  · have inner := (fed_again (held := .prop) at_ sane right good_ allowed early joined_leading late fun is => absurd is holds).right
    have none_ : ∀ {n : Nat} {f held held' shown shown' : Expr ζ ℓ n} {xs : Subst ζ ℓ (t.params + t.fields case) n}, fed case f xs held shown = fed case f xs held' shown' := fun {_ _ _ _ _ _ _} => by unfold fed; rw [ite_eq_right holds, ite_eq_right holds]
    rw [none_ (held' := .prop) (shown' := .prop)] at inner
    have first := closed_applied good_ inner fit
    rw [fed_subst] at first
    have joined_ : Subst.comp (joined case (before .var) (fields_of case (.var : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) _))) xs = joined case (before xs) (fields_of case xs) := funext fun v => by
      simp only [Subst.comp]
      induction v using Fin.addCases with
      | left p => simp only [joined, Fin.append_left]; rfl
      | right f => simp only [joined, Fin.append_right]; rfl
    rw [joined_] at first
    exact ⟨_, by simp only [ruled, rule, holds, Bool.false_eq_true, ↓reduceIte]; rw [none_ (held := held) (held' := .prop) (shown' := .prop)]; exact first⟩
/-- The recursor computes at each case as its rule does, both given the shared, and the fields and what the case holds. -/
theorem recursor_computes (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) {xs : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) n} (fit : E[Γ] ⊢ xs ⊣ beside text η levels into case) (each : Holds E Γ case held held (kind η levels (before xs).leads)) :
    ∃ A, E[Γ] ⊢ again text η levels into (before xs) (cased text η levels case (joined case (before xs) (fields_of case xs)) held) ≡ ruled text η levels into case xs held : A := by
  obtain ⟨early, late⟩ := beside_fits.mp fit
  have each_ := joined_leading (all := before xs) (fds := fields_of case xs) ▸ each
  have major := cased_is (held := held) at_ sane good right late each_
  rw [joined_leading] at major
  have one := recursor_applied at_ sane right good allowed early major.left
  have two := recursor_applied at_ sane right good allowed early major.right
  obtain ⟨_, _, f_, m_, _⟩ := Defeq.app_inv one.left
  have same := f_.app ((major.left.uniqTy sane good m_).conv major)
  have three := fed_again (held := held) at_ sane right good allowed early joined_leading late each
  obtain ⟨_, four⟩ := ruled_is (held := held) at_ sane right good allowed fit each
  have join {a b c : Expr ζ ℓ n} {A B : Expr ζ ℓ n} (first : E[Γ] ⊢ a ≡ b : A) (next : E[Γ] ⊢ b ≡ c : B) : E[Γ] ⊢ a ≡ c : A := first.trans ((next.left.uniqTy sane good first.right).conv next)
  exact ⟨_, join same (join two (join three four.symm))⟩
#print axioms recursor_computes
/-! ### Its words given lists, as terms are -/

theorem called_never (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (fit : E[Γ] ⊢ ps ⊣ text.params{levels}) (domain body) : ¬ E[Γ] ⊢ called text η levels ps ≡ .forallE domain body typ := fun same =>
  kind_never sane good ((TypeEq.ofDefEq (called_is at_ right fit).symm).trans same)
/-- A case given what makes no function of it is given all its parameters and fields and what it holds, and these fit. -/
theorem case_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) {arguments : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (never : ∀ domain body, ¬ E[Γ] ⊢ A ≡ .forallE domain body typ) (typed : E[Γ] ⊢ (case_word text η levels case).wkClosed.appList arguments : A) :
    arguments.length = t.params + t.fields case + (t.holds case).toNat ∧
      let xs : Subst ζ ℓ (t.params + t.fields case) n := listed arguments
      let held := arguments[t.params + t.fields case]?.getD .prop
      (case_word text η levels case).wkClosed.appList arguments = cased text η levels case xs held ∧ E[Γ] ⊢ xs ⊣ (text.whole case){levels} ∧ Holds E Γ case held held (kind η levels (leading xs)) := by
  have function_ := closed_anywhere (Γ := Γ) (case_word_typed (η := η) (levels := levels) at_ sane right case)
  unfold case_type at function_
  by_cases holds : t.holds case = true
  · rw [ite_eq_left holds] at function_
    have gives : ∀ xs : Subst ζ ℓ (t.params + t.fields case + 1) n, (called text η levels (leading (count := t.fields case) .var)).wk.subst xs = called text η levels (leading (count := t.fields case) (Fin.init xs)) := fun xs => by
      rw [← Expr.subst_wk, Expr.subst_subst, called_subst]; rfl
    obtain ⟨all, _, fit, _⟩ := closed_given (Δ := ((text.whole case){levels}).snoc (called text η levels (leading .var))) sane good function_ never (fun xs fit => by rw [gives]; exact called_never at_ sane right good (leading_same (fits_more.mp fit).1)) typed
    obtain ⟨early, last⟩ := fits_more.mp fit
    have all' : arguments.length = t.params + t.fields case + (t.holds case).toNat := by rw [holds]; exact all
    rw [called_subst] at last
    exact ⟨all', listed_held all', early, fun _ => .defeqDF (called_is at_ right (leading_same early)) last⟩
  · rw [ite_eq_right holds] at function_
    obtain ⟨all, _, fit, _⟩ := closed_given sane good function_ never (fun xs fit => by rw [called_subst]; exact called_never at_ sane right good (leading_same fit)) typed
    have all' : arguments.length = t.params + t.fields case + (t.holds case).toNat := by rw [Bool.eq_false_iff.mpr holds]; exact all
    exact ⟨all', listed_held all', fit, fun is => absurd is holds⟩
/-- The recursor given a case computes as its rule does, given the shared and what the case holds. The levels and parameters the case is given are those the recursor is. -/
theorem recursor_given (at_ : (E.get η).block = text.block) (sane : E ⊢ ok) (right : text.Right E) (good : E[Γ] ⊢ ok) (allowed : text.block.RecAllowed E into) {others : Fin t.levels → Metalean.Level ℓ} {before_ parameters fields : List (Expr ζ ℓ n)} {A : Expr ζ ℓ n} (long : before_.length = t.params + 1 + t.cases) (count : fields.length = t.fields case + (t.holds case).toNat)
    (typed : E[Γ] ⊢ (recursor text η levels into).wkClosed.appList (before_ ++ [(case_word text η others case).wkClosed.appList (parameters ++ fields)]) : A) :
    E[Γ] ⊢ (recursor text η levels into).wkClosed.appList (before_ ++ [(case_word text η others case).wkClosed.appList (parameters ++ fields)]) ≡ (rule text η levels into case).wkClosed.appList (before_ ++ fields) : A := by
  rw [appList_snoc, listed_fits long] at typed ⊢
  obtain ⟨_, _, f_, major_, _⟩ := Defeq.app_inv typed
  have function_ := closed_anywhere (Γ := Γ) (recursor_typed (η := η) (levels := levels) at_ sane right allowed)
  obtain ⟨fit, f_'⟩ := closed_inverted sane good function_ f_
  rw [Expr.subst, called_subst] at f_'
  have major := (((f_.uniqTy sane good f_').forallE_inj sane good).1).conv major_
  let all : Shares t ζ ℓ n := listed before_
  change E[Γ] ⊢ _ : called text η levels all.leads at major
  have leads := (shared_fits.mp fit).1
  obtain ⟨all_long, major_is, fits, each⟩ := case_given (levels := others) at_ sane right good (called_never at_ sane right good leads) major
  have params_long : parameters.length = t.params := by rw [List.length_append] at all_long; omega
  revert major_is fits each
  generalize held_is : (parameters ++ fields)[t.params + t.fields case]?.getD .prop = held
  generalize xs_is : (listed (parameters ++ fields) : Subst ζ ℓ (t.params + t.fields case) n) = xs
  intro major_is fits each
  rw [major_is] at major typed ⊢
  have cased_ := cased_is at_ sane good right fits each
  have kinds := (cased_.left.uniqTy sane good major).trans (.ofDefEq (called_is (η := η) at_ right leads))
  obtain ⟨levels_, same, _⟩ := kinds.ind_inj sane good
  have levels_ : others = levels := levels_
  subst levels_
  have params_ := (params_are at_).mp same
  have whole := whole_right (levels := others) right case
  let fds : Subst ζ ℓ (t.fields case) n := fun f => xs (f.natAdd _)
  have both : E[Γ] ⊢ xs ≡ joined case all fds ⊣ (text.whole case){others} := by
    have := Ctor.forall_ordinarySubst (I := text.block) (ctor := text.block.ctors 0 case) (Nat.le_refl _) (motive := Defeq E Γ) (ps₁ := leading xs) (ps₂ := all.leads) (fds₁ := fds) (fds₂ := fds) ((Inductive.forall_paramSubst text.block others (Defeq E Γ)).mp params_) fun f => by
      have := fields_same (η := η) at_ fits f
      rw [at_] at this; exact this
    rw [show Fin.append (leading xs) fds = xs from Fin.append_castAdd_natAdd (f := xs)] at this
    exact this
  have fits' := (both.symm whole).left
  have each' : Holds E Γ case held held (kind η others all.leads) := fun is => .defeqDF (kind_same at_ params_) (each is)
  have cased_' := cased_is (held := held) at_ sane good right fits' (by rw [joined_leading]; exact each')
  rw [joined_leading] at cased_'
  have moved := cased_.trans ((made_same at_ sane good both each).trans (.defeqDF (kind_same at_ params_).symm cased_'.symm))
  -- the rule is given the same
  have args_long : (before_ ++ fields).length = t.params + 1 + t.cases + t.fields case + (t.holds case).toNat := by rw [List.length_append]; omega
  let ys : Subst ζ ℓ (t.params + 1 + t.cases + t.fields case) n := listed (before_ ++ fields)
  have before_is : before ys = all := funext fun p => by
    change (before_ ++ fields)[p.val]?.getD .prop = before_[p.val]?.getD .prop
    rw [List.getElem?_append_left (by omega)]
  have fields_is : fields_of case ys = fds := funext fun f => by
    change (before_ ++ fields)[t.params + 1 + t.cases + f.val]?.getD .prop = xs (f.natAdd _)
    rw [← xs_is]
    change _ = (parameters ++ fields)[t.params + f.val]?.getD .prop
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), long, params_long, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have held_is' : (before_ ++ fields)[t.params + 1 + t.cases + t.fields case]?.getD .prop = held := by
    rw [← held_is, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), long, params_long, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have ruled_ : (rule text η others into case).wkClosed.appList (before_ ++ fields) = ruled text η others into case ys held := (listed_held args_long).trans (by rw [held_is']; rfl)
  obtain ⟨_, computes⟩ := recursor_computes (held := held) (xs := ys) at_ sane right good allowed (beside_fits.mpr ⟨by rw [before_is]; exact fit, by rw [before_is, fields_is]; exact fits'⟩) (by rw [before_is]; exact each')
  rw [before_is, fields_is] at computes
  rw [ruled_]
  have first := f_'.app (.defeqDF (called_is at_ right leads).symm (.defeqDF (kind_same at_ params_) moved))
  exact (first.left.uniqTy sane good typed).conv (first.trans ((computes.left.uniqTy sane good first.right).conv computes))
#print axioms recursor_given

/-! ### The same, type by type -/

theorem Text.fields_is (case : Fin t.cases) : (text.fields case _ (Nat.le_refl _)){levels} = .ofEntries fun place => (text.field case place){levels} := by rw [Text.fields, Ctx.ofEntries_instL]; rfl
theorem Text.at_is (case : Fin t.cases) : text.at case levels ps = .ofEntries fun place => ((text.field case place){levels}).subst (ps.liftN place) := by rw [Text.at, Text.fields_is, Ctx.ofEntries_substN]
theorem case_type_is (case : Fin t.cases) : case_type text η levels case = text.params{levels}.pi ((text.fields case _ (Nat.le_refl _)){levels}.pi (if t.holds case then .forallE (called text η levels (leading .var)) (called text η levels (leading .var)).wk else called text η levels (leading .var))) := by
  rw [case_type, Text.whole, Ctx.instL_append, Ctx.pi, Tele.foldr_append]
/-- What it says, said in every environment alike, as it names no other type. -/
structure Everywhere (t : Template) where
  text (ζ : Sigs) : t.Text ζ
  right : ∀ {ζ : Sigs} (E : Env ζ), E ⊢ ok → (text ζ).Right E
  still : ∀ {ζ ζ' : Sigs} (within : ζ ≤ ζ'), (text ζ).block.map within = (text ζ').block
def Everywhere.declarable (every : t.Everywhere) : Declarable := ⟨t.sig, fun ζ => (every.text ζ).block, fun E sane => Text.block_right (every.right E sane), every.still⟩
end Template
end Language.Kernel
