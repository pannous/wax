/- A type of a block that is another block's at arguments, as a list of trees is beside the tree: what stands for the other stands for it. What a case is given fits there exactly where it fits here, place by place, whether a place holds a value of the block's own types here and one of an opened parameter there. So the types are one where they are given the same, and so are their cases; and where two of the types are one, so are the parameters, once the arguments tell them. -/
import own_types
namespace Language.Kernel
open Metalean
namespace Branching
variable {t : Branching} {ζ : Sigs} {text : t.Text ζ} {η : Realised t ζ} {E : Env ζ} {ℓ n m : Nat} {s : Fin t.sorts}

/-- Which type of which other block, at which levels and arguments over this block's parameters, and what of that stands where: its indices, its cases, and what each of these holds, in the same order. -/
structure Contained (t : Branching) (ζ : Sigs) (s : Fin t.sorts) where
  of : Branching
  words : of.Text ζ
  stand : Realised of ζ
  levels : Fin of.levels → Metalean.Level t.levels
  args : Subst ζ t.levels of.params t.params
  sort : Fin of.sorts
  index : Fin (of.indices sort) ≃ Fin (t.indices s)
  case : Fin (t.cases s) ≃ Fin (of.cases sort)
  place (one : Fin (t.cases s)) : Fin (of.size ⟨sort, case one⟩) ≃ Fin (t.size ⟨s, one⟩)
  place_is : ∀ one place_, (place one place_).val = place_.val
namespace Contained
variable (c : Contained t ζ s)
/-- The levels and the arguments, given this block's levels and parameters. -/
def at_levels (levels : Fin t.levels → Metalean.Level ℓ) : Fin c.of.levels → Metalean.Level ℓ := fun p => (c.levels p){levels}
def given (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ ℓ t.params n) : Subst ζ ℓ c.of.params n := Subst.comp (fun p => (c.args p){levels}) ps
/-- What stands at each index and each place, in the other's numbers. -/
def spots {X : Type} (is : Fin (t.indices s) → X) : Fin (c.of.indices c.sort) → X := fun i => is (c.index i)
def holding {X : Type} {one : Fin (t.cases s)} (held : Fin (t.size ⟨s, one⟩) → X) : Fin (c.of.size ⟨c.sort, c.case one⟩) → X := fun place => held (c.place one place)
abbrev other (one : Fin (t.cases s)) : c.of.Case := ⟨c.sort, c.case one⟩
/-- What stands before a place of a case, over the parameters. -/
def before (text : t.Text ζ) (η : Realised t ζ) (case : t.Case) (count : Nat) (low : count ≤ t.size case) : Ctx ζ t.levels t.params (t.params + count) := .ofEntries fun earlier : Fin count => text.entry η Metalean.Level.param case (earlier.castLE low)
/-- The type is the other's at these arguments, by their words: the arguments are such as the other takes, and the indices are of the same types. -/
structure Stated (c : Contained t ζ s) (E : Env ζ) (text : t.Text ζ) (η : Realised t ζ) : Prop where
  made : c.stand.Made E c.words
  right : c.words.Right E
  kind_is {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ (t.indices s) n} : kind η levels ps s is = kind c.stand (c.at_levels levels) (c.given levels ps) c.sort (c.spots is)
  made_is {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} : Branching.made η levels ps ⟨s, one⟩ held = Branching.made c.stand (c.at_levels levels) (c.given levels ps) (c.other one) (c.holding held)
  level : c.of.level{c.levels} = t.level
  args : E[text.params] ⊢ c.args ⊣ c.words.params{c.levels}
  spots : E[text.all s] ⊢ Fin.append (fun p => (c.args p).wkN _) (fun i => .var ((c.index i).natAdd _)) ⊣ (c.words.all c.sort){c.levels}
  spots_back : E[text.params ++ Ctx.substN c.args _ (c.words.indices c.sort){c.levels}] ⊢ Fin.append (fun p => .var (p.castAdd _)) (fun i => .var ((c.index.symm i).natAdd _)) ⊣ text.all s
/-- Its cases are the other's too, over all that stands before: at each place of a case stands a value of the same type, and each case ends in the same type. -/
structure Right (c : Contained t ζ s) (E : Env ζ) (text : t.Text ζ) (η : Realised t ζ) : Prop extends c.Stated E text η where
  places : ∀ one place, E[text.params ++ before text η ⟨s, one⟩ _ (c.place one place).isLt.le] ⊢ text.entry η Metalean.Level.param ⟨s, one⟩ (c.place one place) ≡
    (c.words.entry c.stand c.levels (c.other one) place).subst (Fin.append (fun p => (c.args p).wkN _) fun earlier => .var (Fin.natAdd _ ⟨earlier.val, by rw [c.place_is]; exact earlier.isLt⟩)) typ
  ends : ∀ one, E[text.whole η Metalean.Level.param ⟨s, one⟩] ⊢ kind η Metalean.Level.param (fun p => .var (p.castAdd _)) s (text.targets Metalean.Level.param (fun p => .var (p.castAdd _)) ⟨s, one⟩ (others fun place => .var (place.natAdd _))) ≡
    kind c.stand c.levels (fun p => (c.args p).wkN _) c.sort (c.words.targets c.levels (fun p => (c.args p).wkN _) (c.other one) (others fun place => .var ((c.place one place).natAdd _))) typ
/-- The arguments tell the levels and parameters they are at: where these are one, so are those. -/
def Tells (c : Contained t ζ s) (E : Env ζ) (text : t.Text ζ) : Prop := ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels levels' : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n}, E[Γ] ⊢ ok → c.at_levels levels = c.at_levels levels' → E[Γ] ⊢ c.given levels ps ≡ c.given levels' ps' ⊣ c.words.params{c.at_levels levels} → levels = levels' ∧ E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}
theorem _root_.Metalean.TypeEq.instLevel {ℓ' : Nat} {Γ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n} (put_ : Param ℓ → Metalean.Level ℓ') (same : E[Γ] ⊢ A ≡ B typ) : E[Γ{put_}] ⊢ A{put_} ≡ B{put_} typ := by
  induction same using Relation.TransGen.trans_induction_on with
  | single is => exact have ⟨_, is⟩ := is; .ofDefEq (is.instLevel put_)
  | trans _ _ one other => exact one.trans other
theorem _root_.Metalean.SubstEq.instLevel {k ℓ' : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 k} {σ τ : Subst ζ ℓ k n} (put_ : Param ℓ → Metalean.Level ℓ') (same : E[Γ] ⊢ σ ≡ τ ⊣ Δ) : E[Γ{put_}] ⊢ σ{put_} ≡ τ{put_} ⊣ Δ{put_} := fun v => by
  have := (same v).instLevel put_; rwa [Expr.instL_subst, Ctx.get_instL] at this
theorem _root_.Language.Kernel.Branching.given_at_levels {k ℓ' m : Nat} {σ : Subst ζ ℓ k n} {put_ : Param ℓ → Metalean.Level ℓ'} {τ : Subst ζ ℓ' n m} (v : Fin k) : Subst.comp (σ{put_}) τ v = ((σ v){put_}).subst τ := rfl
/-- What fits a context and more over it fits both, each of what is more at the type it has once those before it are given. -/
theorem _root_.Language.Kernel.Branching.append_fits {k count : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 k} {Ξ : Ctx ζ ℓ k (k + count)} {lead lead' : Subst ζ ℓ k n} {xs xs' : Subst ζ ℓ count n} :
    E[Γ] ⊢ Fin.append lead xs ≡ Fin.append lead' xs' ⊣ Δ ++ Ξ ↔ E[Γ] ⊢ lead ≡ lead' ⊣ Δ ∧ ∀ f, E[Γ] ⊢ xs f ≡ xs' f : (Ξ.proj f).subst (Fin.append lead fun earlier : Fin f => xs (earlier.castLE f.isLt.le)) := by
  have first : ∀ p, (Ctx.get (p.castAdd count) (Δ ++ Ξ)).subst (Fin.append lead xs) = (Ctx.get p Δ).subst lead := fun p => by
    rw [Ctx.get_append, Expr.wkN_eq_subst, Expr.subst_subst]; congr 1; funext v; exact Fin.append_left _ _ v
  constructor
  · refine fun fit => ⟨fun p => ?_, fun f => ?_⟩
    · have := fit (p.castAdd _); rwa [first, Fin.append_left, Fin.append_left] at this
    · have := fit (f.natAdd k); rwa [Ctx.get_subst_append_right, Fin.append_right, Fin.append_right] at this
  · rintro ⟨early, late⟩ v
    induction v using Fin.addCases with
    | left p => rw [first, Fin.append_left, Fin.append_left]; exact early p
    | right f => rw [Ctx.get_subst_append_right, Fin.append_right, Fin.append_right]; exact late f
namespace Stated
variable {c : Contained t ζ s} (right : c.Stated E text η) {Γ : Ctx ζ ℓ 0 n} {levels levels' : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {is is' : Subst ζ ℓ (t.indices s) n} {one : Fin (t.cases s)} {held held' : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n}
include right
theorem given_fits (said : text.Right E) (params : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) : E[Γ] ⊢ c.given levels ps ≡ c.given levels ps' ⊣ c.words.params{c.at_levels levels} := by
  have := SubstEq.comp (Γ₁ := (c.words.params{c.levels}){levels}) (params_right (levels := levels) said) (right.args.instLevel levels) params
  rwa [Ctx.instL_instL] at this
theorem spots_fit (said : text.Right E) (fit : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels}) : E[Γ] ⊢ Fin.append (c.given levels ps) (c.spots is) ≡ Fin.append (c.given levels ps') (c.spots is') ⊣ (c.words.all c.sort){c.at_levels levels} := by
  have := SubstEq.comp (Γ₁ := ((c.words.all c.sort){c.levels}){levels}) (all_right (levels := levels) said) (right.spots.instLevel levels) fit
  rw [Ctx.instL_instL] at this
  have is_ : ∀ {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ (t.indices s) n}, Subst.comp ((Fin.append (fun p => (c.args p).wkN (t.indices s)) fun i => .var ((c.index i).natAdd t.params)){levels}) (Fin.append ps is) = Fin.append (c.given levels ps) (c.spots is) := fun {ps is} => funext fun v => by
    rw [given_at_levels]
    induction v using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left, Expr.wkN_instL]; exact wkN_append
    | right i => rw [Fin.append_right, Fin.append_right]; exact Fin.append_right _ _ _
  rwa [is_, is_] at this
/-- And back, where the parameters are the same. -/
theorem spots_back_fit (said : text.Right E) (params : E[Γ] ⊢ ps ≡ ps' ⊣ text.params{levels}) (fit : E[Γ] ⊢ Fin.append (c.given levels ps) (c.spots is) ≡ Fin.append (c.given levels ps') (c.spots is') ⊣ (c.words.all c.sort){c.at_levels levels}) : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels} := by
  have good : E[text.params ++ Ctx.substN c.args _ (c.words.indices c.sort){c.levels}] ⊢ ok := by
    have := (right.right.indices c.sort).instLevel (Q := fun _ => True) c.levels fun _ => trivial
    exact (this.substitution right.args).appendCtxWF said.params
  have middle : E[Γ] ⊢ Fin.append ps (c.spots is) ≡ Fin.append ps' (c.spots is') ⊣ (text.params ++ Ctx.substN c.args _ (c.words.indices c.sort){c.levels}){levels} := by
    rw [Ctx.instL_append]
    refine append_fits.mpr ⟨params, fun i => ?_⟩
    rw [Text.all, Ctx.instL_append] at fit
    have := (append_fits.mp fit).2 i
    rw [Ctx.proj_instL] at this
    rw [Ctx.proj_instL, Ctx.proj_substN, Ctx.proj_instL, Expr.instL_subst, Expr.instL_instL, Expr.subst_subst, Subst.instL_liftN, Subst.liftN_comp_append]
    exact this
  have := SubstEq.comp (good.instLevel levels) (right.spots_back.instLevel levels) middle
  have is_ : ∀ {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ (t.indices s) n}, Subst.comp ((Fin.append (fun p => (.var (p.castAdd (c.of.indices c.sort)) : Expr ζ t.levels _)) fun i => .var ((c.index.symm i).natAdd t.params)){levels}) (Fin.append ps (c.spots is)) = Fin.append ps is := fun {ps is} => funext fun v => by
    rw [given_at_levels]
    induction v using Fin.addCases with
    | left p => rw [Fin.append_left, Fin.append_left]; exact Fin.append_left _ _ _
    | right i => rw [Fin.append_right, Fin.append_right]; exact (Fin.append_right _ _ _).trans (congrArg is (c.index.apply_symm_apply i))
  rwa [is_, is_] at this
/-- It is one where it is given the same. -/
theorem kind_same (said : text.Right E) (fit : E[Γ] ⊢ Fin.append ps is ≡ Fin.append ps' is' ⊣ (text.all s){levels}) : E[Γ] ⊢ kind η levels ps s is ≡ kind η levels ps' s is' : .sort t.level{levels} := by
  rw [right.kind_is, right.kind_is, ← right.level, Metalean.Level.inst_inst]
  exact right.made.kind_same (right.spots_fit said fit)
end Stated
namespace Right
variable {c : Contained t ζ s} (right : c.Right E text η) {Γ : Ctx ζ ℓ 0 n} {levels levels' : Fin t.levels → Metalean.Level ℓ} {ps ps' : Subst ζ ℓ t.params n} {is is' : Subst ζ ℓ (t.indices s) n} {one : Fin (t.cases s)} {held held' : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n}
include right
omit right in
theorem targets_at {t : Branching} {text : t.Text ζ} {k ℓ' : Nat} {case : t.Case} {own : Fin t.levels → Metalean.Level ℓ'} {lead : Subst ζ ℓ' t.params k} {xs : Subst ζ ℓ' (t.fields case) k} {put_ : Param ℓ' → Metalean.Level ℓ} {σ : Subst ζ ℓ k n} : Subst.comp (fun i => (text.targets own lead case xs i){put_}) σ = text.targets (fun p => (own p){put_}) (Subst.comp (fun p => (lead p){put_}) σ) case (Subst.comp (fun f => (xs f){put_}) σ) := by
  rw [targets_instL, targets_subst]
omit right in
theorem entry_instL {case : t.Case} {place : Fin (t.size case)} : (text.entry η Metalean.Level.param case place){levels} = text.entry η levels case place := by
  rw [Text.entry, lying_instL, seen_instL]; simp [Text.entry]
omit right in
/-- What a case holds fits where each of it is of the type of its place, those before it given. -/
theorem _root_.Language.Kernel.Branching.fits_entries {case : t.Case} {held held' : Fin (t.size case) → Expr ζ ℓ n} : Fits E Γ text (calls text η levels) levels ps case held held' ↔ ∀ place, E[Γ] ⊢ held place ≡ held' place : (text.entry η levels case place).subst (Fin.append ps fun earlier => held (earlier.castLE place.isLt.le)) :=
  ⟨fun fits => Branching.places (fun field => by rw [entry_field]; exact fits.others field) (fun own => by rw [entry_own]; exact fits.owns own),
    fun each => ⟨fun field => by have := each (at_field field); rwa [entry_field] at this, fun own => by have := each (at_own own); rwa [entry_own] at this⟩⟩
/-- The type at a place is the same, wherever what stands before it fits. -/
theorem place_same (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (place : Fin (c.of.size (c.other one))) (early : ∀ before : Fin (t.size ⟨s, one⟩), before.val < place.val → E[Γ] ⊢ held before : (text.entry η levels ⟨s, one⟩ before).subst (Fin.append ps fun earlier => held (earlier.castLE before.isLt.le))) :
    E[Γ] ⊢ (text.entry η levels ⟨s, one⟩ (c.place one place)).subst (Fin.append ps fun earlier => held (earlier.castLE (c.place one place).isLt.le)) ≡ (c.words.entry c.stand (c.at_levels levels) (c.other one) place).subst (Fin.append (c.given levels ps) fun earlier => c.holding held (earlier.castLE place.isLt.le)) typ := by
  have fit : E[Γ] ⊢ Fin.append ps (fun earlier : Fin (c.place one place) => held (earlier.castLE (c.place one place).isLt.le)) ⊣ (text.params ++ before text η ⟨s, one⟩ _ (c.place one place).isLt.le){levels} := by
    rw [Ctx.instL_append]
    refine append_fits.mpr ⟨params, fun f => ?_⟩
    rw [Ctx.proj_instL, before, Ctx.proj_ofEntries, entry_instL]
    exact early _ (by have := f.isLt; have := c.place_is one place; simp only [Fin.val_castLE]; omega)
  have := ((right.places one place).instLevel levels).substitution fit
  rw [entry_instL, Expr.instL_subst, Expr.subst_subst] at this
  refine (congrArg (TypeEq E Γ _) ?_).mp this
  have type : (c.words.entry c.stand c.levels (c.other one) place){levels} = c.words.entry c.stand (c.at_levels levels) (c.other one) place := by
    rw [← entry_instL, Expr.instL_instL, entry_instL]; rfl
  rw [type]; congr 1; funext v
  induction v using Fin.addCases with
  | left p =>
    rw [given_at_levels, Fin.append_left, Fin.append_left, Expr.wkN_instL]; exact wkN_append
  | right f =>
    rw [given_at_levels, Fin.append_right, Fin.append_right]
    exact (Fin.append_right _ _ _).trans (congrArg held (Fin.ext ((c.place_is one (f.castLE place.isLt.le)).symm)))
/-- What a case is given fits there exactly where it fits here. -/
theorem fits_same (params : E[Γ] ⊢ ps ⊣ text.params{levels}) : Fits E Γ text (calls text η levels) levels ps ⟨s, one⟩ held held' ↔ Fits E Γ c.words (calls c.words c.stand (c.at_levels levels)) (c.at_levels levels) (c.given levels ps) (c.other one) (c.holding held) (c.holding held') := by
  rw [fits_entries, fits_entries]
  constructor
  · exact fun each place => (right.place_same params place fun before _ => (each before).left).conv (each (c.place one place))
  · intro each
    suffices ∀ count (place : Fin (c.of.size (c.other one))), place.val < count → E[Γ] ⊢ held (c.place one place) ≡ held' (c.place one place) : (text.entry η levels ⟨s, one⟩ (c.place one place)).subst (Fin.append ps fun earlier => held (earlier.castLE (c.place one place).isLt.le)) from fun place => by
      have := this _ ((c.place one).symm place) (Nat.lt_succ_self _); rwa [Equiv.apply_symm_apply] at this
    intro count
    induction count with
    | zero => exact fun _ less => absurd less (Nat.not_lt_zero _)
    | succ count ih =>
      refine fun place less => (right.place_same params place fun before earlier => ?_).symm.conv (each place)
      have there : before.val = ((c.place one).symm before).val := by rw [← c.place_is one, Equiv.apply_symm_apply]
      have := ih ((c.place one).symm before) (by omega)
      rw [Equiv.apply_symm_apply] at this; exact this.left
/-- A case ends in the same type. -/
theorem end_same (params : E[Γ] ⊢ ps ⊣ text.params{levels}) (fits : Fits E Γ text (calls text η levels) levels ps ⟨s, one⟩ held held) : E[Γ] ⊢ kind η levels ps s (text.targets levels ps ⟨s, one⟩ (others held)) ≡
    kind c.stand (c.at_levels levels) (c.given levels ps) c.sort (c.words.targets (c.at_levels levels) (c.given levels ps) (c.other one) (others (c.holding held))) typ := by
  have fit : E[Γ] ⊢ Fin.append ps held ⊣ (text.whole η Metalean.Level.param ⟨s, one⟩){levels} := by
    have whole : (text.whole η Metalean.Level.param ⟨s, one⟩){levels} = text.whole η levels ⟨s, one⟩ := by
      rw [Text.whole, Ctx.instL_append, held_at_instL, Ctx.instL_instL]; rfl
    rw [whole]; exact whole_fits.mpr ⟨params, fits⟩
  have := ((right.ends one).instLevel levels).substitution fit
  rw [kind_instL, kind_subst, kind_instL, kind_subst] at this
  have own : Subst.comp (fun place : Fin (t.size ⟨s, one⟩) => (.var (place.natAdd t.params) : Expr ζ ℓ _)) (Fin.append ps held) = held := funext fun p => Fin.append_right _ _ p
  have here : Subst.comp (fun f => (others (case := ⟨s, one⟩) (fun place => (.var (place.natAdd t.params) : Expr ζ t.levels _)) f){levels}) (Fin.append ps held) = others held := funext fun f => congrFun own (at_field f)
  have there : Subst.comp (fun f => (others (case := c.other one) (fun place => (.var ((c.place one place).natAdd t.params) : Expr ζ t.levels _)) f){levels}) (Fin.append ps held) = others (c.holding held) := funext fun f => congrFun own (c.place one (at_field f))
  have lead : Subst.comp (fun p => ((c.args p).wkN (t.size ⟨s, one⟩)){levels}) (Fin.append ps held) = c.given levels ps := funext fun p => by
    change (((c.args p).wkN _){levels}).subst _ = _; rw [Expr.wkN_instL]; exact wkN_append
  refine (congrArg₂ (TypeEq E Γ) (congrArg₂ (kind η levels · s ·) (lead_given (ps := ps) (xs := held)) ?_) (congrArg₂ (kind c.stand (c.at_levels levels) · c.sort ·) lead ?_)).mp this
  · exact (targets_at (text := text) (case := ⟨s, one⟩) (own := Metalean.Level.param) (lead := fun p => .var (p.castAdd _)) (xs := others fun place => .var (place.natAdd _)) (put_ := levels) (σ := Fin.append ps held)).trans (congrArg₂ (text.targets levels · ⟨s, one⟩ ·) (lead_given (ps := ps) (xs := held)) here)
  · exact (targets_at (text := c.words) (case := c.other one) (own := c.levels) (lead := fun p => (c.args p).wkN _) (xs := others fun place => .var ((c.place one place).natAdd _)) (put_ := levels) (σ := Fin.append ps held)).trans (congrArg₂ (c.words.targets (c.at_levels levels) · (c.other one) ·) lead there)
/-- What stands for the type and its cases there does so here, once all the types of the block are one where they are given the same and the arguments tell the parameters. -/
theorem made_at (tells : c.Tells E text) (said : text.Right E) (kinded : η.Kinded E text) : η.MadeAt E text s where
  made_same good params fits := by
    have params_ := params.left
    have fits := fits.called kinded said good params_
    have fits_ : Fits E _ text _ _ _ _ _ _ := ⟨fun f => (fits.others f).left, fun own => (fits.owns own).left⟩
    rw [right.made_is, right.made_is]
    exact (right.end_same params_ fits_).symm.conv (right.made.made_same good (right.given_fits said params) (((right.fits_same params_).mp fits).kind right.made.toKinded right.right good (right.given_fits said params_)))
  made_inverted good typed := by
    rw [right.made_is] at typed
    obtain ⟨params, fits⟩ := right.made.made_inverted good typed
    have params_ := (tells good rfl params).2
    exact ⟨params_, ((right.fits_same params_).mpr (fits.called right.made.toKinded right.right good params)).kind kinded said good params_⟩
  kind_inj good same := by
    rw [right.kind_is, right.kind_is] at same
    obtain ⟨levels_, fit⟩ := right.made.kind_inj good same
    have fit_ := fit; rw [Text.all, Ctx.instL_append] at fit_
    obtain ⟨rfl, params⟩ := tells good levels_ (append_fits.mp fit_).1
    exact ⟨rfl, right.spots_back_fit said params fit⟩
  kind_never good same := by
    rw [right.kind_is] at same; exact right.made.kind_never good same
#print axioms made_at
end Right
/-! ### What the arguments tell -/

/-- A type over the block's parameters and so many variables that is one of these types of the block, at those parameters, or a function giving such. -/
inductive Names (η : Realised t ζ) (known : Fin t.sorts → Prop) : {k : Nat} → Expr ζ t.levels (t.params + k) → Prop
  | type {k : Nat} (other : Fin t.sorts) (is_known : known other) (is : Subst ζ t.levels (t.indices other) (t.params + k)) : Names η known (kind η Metalean.Level.param (fun p => .var (p.castAdd k)) other is)
  | giving {k : Nat} (domain : Expr ζ t.levels (t.params + k)) {body : Expr ζ t.levels (t.params + (k + 1))} (gives : Names η known body) : Names η known (k := k) (.forallE domain body)
/-- Where two such are one, the levels and the parameters they are at are, as they are for those types. -/
theorem Names.tells {known : Fin t.sorts → Prop} {k : Nat} {type : Expr ζ t.levels (t.params + k)} (names : Names η known type) (sane : E ⊢ ok) (at_ : ∀ other, known other → η.MadeAt E text other) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {levels levels' : Fin t.levels → Metalean.Level ℓ} {xs xs' : Subst ζ ℓ (t.params + k) n}
    (good : E[Γ] ⊢ ok) (same : E[Γ] ⊢ (type{levels}).subst xs ≡ (type{levels'}).subst xs' typ) : levels = levels' ∧ E[Γ] ⊢ (fun p => xs (p.castAdd k)) ≡ (fun p => xs' (p.castAdd k)) ⊣ text.params{levels} := by
  induction names generalizing n with
  | type other is_known is =>
    rw [kind_instL, kind_subst, kind_instL, kind_subst] at same
    obtain ⟨same, fit⟩ := (at_ other is_known).kind_inj good same
    exact ⟨same, (all_are.mp fit).1⟩
  | @giving k domain _ gives ih =>
    obtain ⟨domains, same, _⟩ := TypeEq.forallE_inj sane good same
    have good_ : E[Γ.snoc ((domain{levels}).subst xs)] ⊢ ok := good.snoc domains.left
    obtain ⟨levels_, fit⟩ := ih good_ same
    refine ⟨levels_, fun p => .strengthen sane good_ ?_⟩
    have past : ∀ xs : Subst ζ ℓ (t.params + k) n, (fun p : Fin t.params => xs.lift (p.castAdd (k + 1))) = fun p => (xs (p.castAdd k)).wk := fun xs => funext fun p => Subst.lift_castSucc xs (p.castAdd k)
    have := fit p
    rw [past, past] at this
    refine (congrArg (Defeq E _ _ _) ?_).mp this
    rw [← Expr.subst_wk, Expr.subst_subst]
    exact congrArg (Expr.subst · _) (funext fun p => (Expr.subst_wk _).symm)
#print axioms Names.tells
/-- One of the arguments does so: it stands for a type, and is one of these types of the block or gives such. -/
structure Named (c : Contained t ζ s) (η : Realised t ζ) (known : Fin t.sorts → Prop) : Prop where
  names : ∃ (p : Fin c.of.params) (low : Metalean.Level c.of.levels), c.words.params.get p = .sort low ∧ Names (k := 0) η known (c.args p)
theorem Named.tells {c : Contained t ζ s} {known : Fin t.sorts → Prop} (named : c.Named η known) (sane : E ⊢ ok) (at_ : ∀ other, known other → η.MadeAt E text other) : c.Tells E text := fun good _ same => by
  obtain ⟨p, low, type, names⟩ := named.names
  have := same p
  rw [← Ctx.get_instL, type] at this
  exact names.tells sane at_ good (.ofDefEq this)
end Contained
/-- Each type is one where it is given the same. -/
theorem contained_kinded (said : text.Right E) (parts : ∀ s, ∃ c : Contained t ζ s, c.Stated E text η) : η.Kinded E text := ⟨fun {_ _ _ _ _ _ s _ _} fit => have ⟨_, right⟩ := parts s; right.kind_same said fit⟩
/-- What stands for a block each of whose types is one of another block at arguments, as those it declares itself are, and as each other one is, whose arguments then name a type before it: each type, and each case, is one where it is given the same, a case holds what it is given, and two types that are one are given the same. -/
theorem contained_made (sane : E ⊢ ok) (said : text.Right E) (order : Fin t.sorts → Nat) (parts : ∀ s, ∃ c : Contained t ζ s, c.Right E text η ∧ (c.Tells E text ∨ c.Named η fun other => order other < order s)) : η.Made E text := by
  have kinded := contained_kinded said fun s => let ⟨c, right, _⟩ := parts s; ⟨c, right.toStated⟩
  refine { kinded with each := fun s => ?_ }
  induction s using (measure order).wf.induction with
  | h s ih =>
    obtain ⟨_, right, tells⟩ := parts s
    exact right.made_at (match tells with | .inl tells => tells | .inr named => named.tells sane fun other before => ih other before) said kinded
#print axioms contained_made
/-! ### As one -/

/-- A way to take values of the types apart, the same wherever variables are given values, levels are, or the environment grows. -/
structure Apart (t : Branching) (ζ : Sigs) where
  takenIn {ζ' : Sigs} (within : ζ ≤ ζ') {ℓ n : Nat} (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) (into : Metalean.Level ℓ) (motive : Fin t.sorts → Expr ζ' ℓ n) (shown : t.Case → Expr ζ' ℓ n) (s : Fin t.sorts) (is : Subst ζ' ℓ (t.indices s) n) (of : Expr ζ' ℓ n) : Expr ζ' ℓ n
  taken_given {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ n m : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {of : Expr ζ' ℓ n} {σ : Subst ζ' ℓ n m} :
    (takenIn within levels ps into motive shown s is of).subst σ = takenIn within levels (ps.comp σ) into (fun s => (motive s).subst σ) (fun case => (shown case).subst σ) s (is.comp σ) (of.subst σ)
  taken_levels {ζ' : Sigs} {within : ζ ≤ ζ'} {ℓ ℓ' n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {of : Expr ζ' ℓ n} (put_ : Param ℓ → Metalean.Level ℓ') :
    (takenIn within levels ps into motive shown s is of){put_} = takenIn within (fun p => (levels p){put_}) (fun p => (ps p){put_}) (into{put_}) (fun s => (motive s){put_}) (fun case => (shown case){put_}) s (fun i => (is i){put_}) (of{put_})
  taken_within {ζ' ζ'' : Sigs} {within : ζ ≤ ζ'} (more : ζ' ≤ ζ'') {ℓ n : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n} {into : Metalean.Level ℓ} {motive : Fin t.sorts → Expr ζ' ℓ n} {shown : t.Case → Expr ζ' ℓ n} {s : Fin t.sorts} {is : Subst ζ' ℓ (t.indices s) n} {of : Expr ζ' ℓ n} :
    (takenIn within levels ps into motive shown s is of).map more = takenIn (within.trans more) levels (fun p => (ps p).map more) into (fun s => (motive s).map more) (fun case => (shown case).map more) s (fun i => (is i).map more) (of.map more)
/-- The arguments in a larger environment, given levels and parameters there. -/
def Contained.put (c : Contained t ζ s) {ζ' : Sigs} (within : ζ ≤ ζ') (levels : Fin t.levels → Metalean.Level ℓ) (ps : Subst ζ' ℓ t.params n) : Subst ζ' ℓ c.of.params n := fun p => (((c.args p).map within){levels}).subst ps
theorem Contained.put_here {c : Contained t ζ s} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} : c.put le_rfl levels ps = c.given levels ps := funext fun _ => by rw [put, Expr.map_refl]; rfl
section
variable {c : Contained t ζ s} {ζ' ζ'' : Sigs} {within : ζ ≤ ζ'} {ℓ' : Nat} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ' ℓ t.params n}
theorem Contained.put_subst {σ : Subst ζ' ℓ n m} : (c.put within levels ps).comp σ = c.put within levels (ps.comp σ) := funext fun _ => Expr.subst_subst ..
theorem Contained.put_instL (put_ : Param ℓ → Metalean.Level ℓ') : (fun p => (c.put within levels ps p){put_}) = c.put within (fun p => (levels p){put_}) fun p => (ps p){put_} := funext fun _ => by
  simp only [put, Expr.instL_subst, Expr.instL_instL]; rfl
theorem Contained.put_map (more : ζ' ≤ ζ'') : (fun p => (c.put within levels ps p).map more) = c.put (within.trans more) levels fun p => (ps p).map more := funext fun _ => by
  simp only [put, Expr.map_subst, Expr.map_instL, Expr.map_map]
end
/-- What stands for a block each of whose types is one of another block: the other's word at these arguments, for the type and for its cases. -/
def gathered (c : ∀ s, Contained t ζ s) (apart : Apart t ζ) : Realised t ζ where
  kindIn within _ _ levels ps s is := (c s).stand.kindIn within ((c s).at_levels levels) ((c s).put within levels ps) (c s).sort ((c s).spots is)
  madeIn within _ _ levels ps case held := (c case.1).stand.madeIn within ((c case.1).at_levels levels) ((c case.1).put within levels ps) ((c case.1).other case.2) ((c case.1).holding held)
  takenIn := apart.takenIn
  place case place := (c case.1).stand.place ((c case.1).other case.2) (((c case.1).place case.2).symm place)
  kind_given := by intros; rw [Realised.kind_given, Contained.put_subst]; rfl
  made_given := by intros; rw [Realised.made_given, Contained.put_subst]; rfl
  taken_given := apart.taken_given
  kind_levels put_ := by rw [Realised.kind_levels _ put_, Contained.put_instL]; simp only [Contained.at_levels, Metalean.Level.inst_inst]; rfl
  made_levels put_ := by rw [Realised.made_levels _ put_, Contained.put_instL]; simp only [Contained.at_levels, Metalean.Level.inst_inst]; rfl
  taken_levels := apart.taken_levels
  kind_within more := by intros; rw [Realised.kind_within _ more, Contained.put_map]; rfl
  made_within more := by intros; rw [Realised.made_within _ more, Contained.put_map]; rfl
  taken_within := apart.taken_within
theorem gathered_kind {c : ∀ s, Contained t ζ s} {apart : Apart t ζ} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {is : Subst ζ ℓ (t.indices s) n} : kind (gathered c apart) levels ps s is = kind (c s).stand ((c s).at_levels levels) ((c s).given levels ps) (c s).sort ((c s).spots is) := by
  rw [← Contained.put_here]; rfl
theorem gathered_made {c : ∀ s, Contained t ζ s} {apart : Apart t ζ} {levels : Fin t.levels → Metalean.Level ℓ} {ps : Subst ζ ℓ t.params n} {one : Fin (t.cases s)} {held : Fin (t.size ⟨s, one⟩) → Expr ζ ℓ n} : made (gathered c apart) levels ps ⟨s, one⟩ held = made (c s).stand ((c s).at_levels levels) ((c s).given levels ps) ((c s).other one) ((c s).holding held) := by
  rw [← Contained.put_here]; rfl
end Branching
end Language.Kernel
