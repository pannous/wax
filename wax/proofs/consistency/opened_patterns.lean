/- Which parameters of a type, as wax writes it, may hold values of the type they are given to: a list's, a tree's, those of a pair. -/
import patterns_laid
import patterns_example
namespace Language.Kernel
open Metalean

variable {ζ : Sigs} {ℓ n : Nat}
/-- One binder further in, the same binders. -/
def inner_binders (these : Nat → Prop) : Nat → Prop
  | 0 => False
  | index + 1 => these index
/-- The term names none of these binders. -/
def Term.Passes : (Nat → Prop) → Term → Prop
  | these, .bound index => ¬ these index
  | these, .apply a b => a.Passes these ∧ b.Passes these
  | these, .lambda a b | these, .pi a b => a.Passes these ∧ b.Passes (inner_binders these)
  | these, .letIn a b c => a.Passes these ∧ b.Passes these ∧ c.Passes (inner_binders these)
  | these, .projection _ _ of => of.Passes these
  | _, _ => True
/-- The reading rests on the binders that the term names alone. -/
theorem Term.meant_passes {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {t : Term} : ∀ {n : Nat} {these : Nat → Prop} {free : Int → Expr ζ ℓ n} {bound bound' : Nat → Expr ζ ℓ n}, t.Passes these → (∀ index, index < t.loose → ¬ these index → bound index = bound' index) → t.meant M given_ free bound = t.meant M given_ free bound' := by
  have inner {n k : Nat} {these : Nat → Prop} {bound bound' : Nat → Expr ζ ℓ n} (same : ∀ index, index < k - 1 → ¬ these index → bound index = bound' index) : ∀ index, index < k → ¬ inner_binders these index → inward bound index = inward bound' index := by
    intro index low; cases index with
    | zero => exact fun _ => rfl
    | succ index => exact fun no => by simp only [inward]; rw [same index (by omega) no]
  induction t with
  | bound index => intro _ _ _ _ _ passes same; exact same index (by simp [Term.loose]) passes
  | lambda _ _ ih jh | pi _ _ ih jh => intro _ _ _ _ _ passes same; simp only [Term.loose] at same; simp only [Term.meant]; rw [ih passes.1 fun index low => same index (by omega), jh passes.2 (inner fun index low => same index (by omega))]
  | letIn _ _ _ ih jh kh => intro _ _ _ _ _ passes same; simp only [Term.loose] at same; simp only [Term.meant]; rw [ih passes.1 fun index low => same index (by omega), jh passes.2.1 fun index low => same index (by omega), kh passes.2.2 (inner fun index low => same index (by omega))]
  | apply _ _ ih jh => intro _ _ _ _ _ passes same; simp only [Term.loose] at same; simp only [Term.meant]; rw [ih passes.1 fun index low => same index (by omega), jh passes.2 fun index low => same index (by omega)]
  | projection _ _ _ ih => intro _ _ _ _ _ passes same; simp only [Term.meant]; rw [ih passes same]
  | _ => intros; rfl
/-- What passes some binders is read as what spares whatever only these name. -/
theorem Term.meant_spares {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {t : Term} {these : Nat → Prop} {those : Fin n → Prop} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} (passes : t.Passes these) (bare : t.frees = []) (bounds : ∀ index, index < t.loose → ¬ these index → Spares those (bound index)) : Spares those (t.meant M given_ free bound) := by
  rw [Spares, Term.meant_subst]
  refine (Term.meant_congr (free' := free) (by simp [bare]) fun _ _ => rfl).trans ?_
  exact Term.meant_passes passes bounds
namespace Pattern
variable {pattern : Pattern} {M : Meanings ζ}
/-- Of the binders seen from past so many fields, those of one of these parameters and those of one of these fields. -/
def hidden (params count : Nat) (these fields : Nat → Prop) (index : Nat) : Prop := if index < count then fields (count - 1 - index) else these (params - 1 - (index - count))
/-- Of the binders seen from so many further in, the same. -/
def hidden_in (params count more : Nat) (these fields : Nat → Prop) (index : Nat) : Prop := ¬ index < more ∧ hidden params count these fields (index - more)
/-- The field is of one of these parameters. -/
def OfOne (pattern : Pattern) (these : Nat → Prop) (shape : Shape) (field : Nat) : Prop := ∃ p, p < pattern.params ∧ these p ∧ shape.field field = .bound (field + (pattern.params - 1 - p))
/-- These parameters of the types may hold values of the types they are given to: each is a type, stands only as the type of a field, and is named by nothing else, nor is a field that is of it; and where a type has one case, such fields are its last. -/
structure Opens (pattern : Pattern) (these : Nat → Prop) : Prop where
  param : ∀ p, p < pattern.params → (these p → ∃ level, pattern.param p = .sort level) ∧ (pattern.param p).Passes (hidden 0 p these these)
  index : ∀ kin ∈ pattern.kinds, ∀ i, i < kin.indices → (kin.index i).Passes (hidden pattern.params i these fun _ => False)
  field : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ f, f < shape.fields → (∃ p, p < pattern.params ∧ these p ∧ shape.field f = .bound (f + (pattern.params - 1 - p)) ∧ pattern.param p = .sort (shape.rank f)) ∨ (shape.field f).Passes (hidden pattern.params f these (pattern.OfOne these shape))
  arm : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ place, place < shape.arms own → (shape.arm own place).Passes (hidden_in pattern.params (shape.before false (shape.own_at own)) place these (pattern.OfOne these shape))
  aim : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ i, i < (pattern.kin (shape.kin own)).indices → (shape.aim own i).Passes (hidden_in pattern.params (shape.before false (shape.own_at own)) (shape.arms own) these (pattern.OfOne these shape))
  target : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ i, i < kin.indices → (shape.target i).Passes (hidden pattern.params shape.fields these (pattern.OfOne these shape))
  last : ∀ kin ∈ pattern.kinds, ∀ shape, kin.cases = [shape] → ∀ one other, one < other → other < shape.fields → pattern.OfOne these shape one → pattern.OfOne these shape other
/-- The binders within the parameters and so many values more are the variables of these. -/
theorem told_binder {params count index : Nat} (low : index < count + params) : (∃ f : Fin count, index = count - 1 - f ∧ Links.deeper (inside ζ ℓ params) count index = .var (f.natAdd _)) ∨ ∃ p : Fin params, index = count + (params - 1 - p) ∧ Links.deeper (inside ζ ℓ params) count index = .var ((p.natAdd 0).castAdd count) := by
  by_cases early : index < count
  · refine .inl ⟨⟨count - 1 - index, by omega⟩, by simp only; omega, ?_⟩
    rw [← Links.deeper_at]; congr 1; simp only; omega
  · refine .inr ⟨⟨params - 1 - (index - count), by omega⟩, by simp only; omega, ?_⟩
    have : index = count + (0 + (params - 1 - (params - 1 - (index - count)))) := by omega
    conv_lhs => rw [this]
    rw [Links.deeper_past]
    exact (congrArg (Expr.wkN · count) ((congrArg (inside ζ ℓ params) (Nat.zero_add _)).trans (Links.deeper_at (⟨params - 1 - (index - count), by omega⟩ : Fin params)))).trans (Expr.var_wkN _ _)
theorem _root_.Language.Kernel.Spares.var {those : Fin n → Prop} {v : Fin n} (no : ¬ those v) : Spares those (.var v : Expr ζ ℓ n) := ite_eq_right no
/-- What passes these binders spares the variables of the same. -/
theorem told_spares {count : Nat} {t : Term} {these fields : Nat → Prop} (within : pattern.Within (count + pattern.params) t) (passes : t.Passes (hidden pattern.params count these fields)) : Spares (Fin.addCases (motive := fun _ => Prop) (fun p : Fin (0 + pattern.params) => these p) fun f : Fin count => fields f) (pattern.told M count t) :=
  Term.meant_spares passes within.2.1 fun index low no => by
    have low := Nat.lt_of_lt_of_le low within.1
    rcases told_binder low with ⟨f, is, at_⟩ | ⟨p, is, at_⟩
    · rw [at_]; refine .var ?_
      rw [Fin.addCases_right]; have := f.isLt
      rwa [hidden, ite_eq_left (by omega), show count - 1 - index = f by omega] at no
    · rw [at_]; refine .var ?_
      rw [Fin.addCases_left]; have := p.isLt
      rwa [hidden, ite_eq_right (by omega), show pattern.params - 1 - (index - count) = (p.natAdd 0).val by simp; omega] at no
theorem told_in_spares {count more all : Nat} {t : Term} {these fields : Nat → Prop} (within : pattern.Within (count + pattern.params + more) t) (passes : t.Passes (hidden_in pattern.params count more these fields)) (low : count ≤ all) :
    Spares (Fin.addCases (motive := fun _ => Prop) (Fin.addCases (motive := fun _ => Prop) (fun p : Fin (0 + pattern.params) => these p) fun f : Fin all => fields f) fun _ : Fin more => False) ((pattern.told_in M count more t).subst (Subst.liftN (Branching.given (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) low) more)) := by
  have field_ : ∀ f : Fin count, (Expr.var (f.natAdd (0 + pattern.params)) : Expr ζ pattern.names.length _).subst (Branching.given (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) low) = .var ((f.castLE low).natAdd _) := fun f => by rw [Expr.subst, Branching.given, Fin.append_right]
  have param_ : ∀ p : Fin (0 + pattern.params), (Expr.var (p.castAdd count) : Expr ζ pattern.names.length _).subst (Branching.given (fun p => .var (p.castAdd _)) (fun field => .var (field.natAdd _)) low) = .var (p.castAdd _) := fun p => by rw [Expr.subst, Branching.given, Fin.append_left]
  rw [told_in, Term.meant_subst]
  refine Term.meant_spares passes within.2.1 fun index low_ no => ?_
  have low_ := Nat.lt_of_lt_of_le low_ within.1
  by_cases early : index < more
  · have : index = more - 1 - (⟨more - 1 - index, by omega⟩ : Fin more).val := by simp only; omega
    rw [this, Links.deeper_at, show ∀ {a b : Nat} {σ : Subst ζ pattern.names.length a b} {v : Fin more}, (Expr.var (v.natAdd a)).subst (σ.liftN more) = .var (v.natAdd b) from Subst.liftN_var ..]
    exact .var (by rw [Fin.addCases_right]; exact id)
  · obtain ⟨index, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp early)
    have no : ¬ hidden pattern.params count these fields index := fun is => no ⟨early, by rwa [Nat.add_sub_cancel_left]⟩
    rw [Links.deeper_past, Branching.away]
    rcases told_binder (ζ := ζ) (ℓ := pattern.names.length) (params := pattern.params) (count := count) (index := index) (by omega) with ⟨f, is, at_⟩ | ⟨p, is, at_⟩
    · rw [at_, field_, Expr.var_wkN]; refine .var ?_
      have := f.isLt
      rw [Fin.addCases_left, Fin.addCases_right]
      rwa [hidden, ite_eq_left (by omega), show count - 1 - index = f by omega] at no
    · rw [at_, param_, Expr.var_wkN]; refine .var ?_
      have := p.isLt
      rw [Fin.addCases_left, Fin.addCases_left]
      rwa [hidden, ite_eq_right (by omega), show pattern.params - 1 - (index - count) = (p.natAdd 0).val by simp; omega] at no
/-- Such parameters are opened where the types are declared. -/
theorem Opens.frees {these : Nat → Prop} (said : pattern.Says) (opens : pattern.Opens these) : (pattern.text M).Frees fun p => these p := by
  -- a field that is of one of these as it is written is so as it is read, and no other
  have var_ : ∀ {count : Nat} (p : Fin pattern.params), pattern.told M count (.bound (count + (pattern.params - 1 - p))) = .var ((p.natAdd 0).castAdd count) := fun {count} p => by
    rw [told, Term.meant]
    have := p.isLt
    rcases told_binder (ζ := ζ) (ℓ := pattern.names.length) (params := pattern.params) (count := count) (index := count + (pattern.params - 1 - p)) (by omega) with ⟨f, is, _⟩ | ⟨q, is, at_⟩
    · have := f.isLt; omega
    · rw [at_, show q = p from Fin.ext (by have := q.isLt; omega)]
  have one_ : ∀ {case : pattern.Case} {f : Fin (pattern.shape case).fields}, pattern.OfOne these (pattern.shape case) f ↔ (pattern.text M).OfOne (fun p => these p) case f := by
    intro case f
    constructor
    · rintro ⟨p, low, is, at_⟩
      exact ⟨(⟨p, low⟩ : Fin pattern.params).natAdd 0, by simpa using is, (congrArg (pattern.told M f) at_).trans (var_ ⟨p, low⟩)⟩
    · rintro ⟨p, is, at_⟩
      rcases opens.field _ (kin_among case.1) _ (shape_among case) f f.isLt with ⟨p, low, is, at_, _⟩ | passes
      · exact ⟨p, low, is, at_⟩
      · have spares := told_spares (M := M) (said.fields _ (kin_among case.1) _ (shape_among case) f f.isLt) passes
        change pattern.told M f _ = _ at at_
        rw [at_] at spares
        have := (ite_eq_left (show _ from (Fin.addCases_left (motive := fun _ => Prop) p).mpr is)).symm.trans spares
        cases this
  have held {case : pattern.Case} {count : Nat} (low : count ≤ (pattern.shape case).fields) : ∀ v, (pattern.text M).Held (fun p => these p) case count low v → Fin.addCases (motive := fun _ => Prop) (fun p : Fin (0 + pattern.params) => these p) (fun f : Fin count => pattern.OfOne these (pattern.shape case) f) v := fun v is => by
    induction v using Fin.addCases with
    | left p => rw [Fin.addCases_left]; exact (Fin.addCases_left (motive := fun _ => Prop) p).mp is
    | right f => rw [Fin.addCases_right]; exact one_.mpr ((Fin.addCases_right (motive := fun _ => Prop) f).mp is)
  have reached {case : pattern.Case} {more : Nat} : ∀ v, (pattern.text M).Reached (fun p => these p) case more v → Fin.addCases (motive := fun _ => Prop) (Fin.addCases (motive := fun _ => Prop) (fun p : Fin (0 + pattern.params) => these p) fun f : Fin (pattern.shape case).fields => pattern.OfOne these (pattern.shape case) f) (fun _ : Fin more => False) v := fun v is => by
    induction v using Fin.addCases with
    | left v => rw [Fin.addCases_left]; exact held (Nat.le_refl _) v ((Fin.addCases_left (motive := fun _ => Prop) v).mp is)
    | right v => exact ((Fin.addCases_right (motive := fun _ => Prop) v).mp is).elim
  have param_ (p : Fin pattern.params) : (pattern.text M).params.get (p.natAdd 0) = (pattern.param p).meant M (own_level pattern.names) (fun _ => .prop) fun index => (Links.deeper (fun _ => (.prop : Expr ζ _ 0)) p index).subst (_root_.Language.Kernel.into (abreast id fun w : Fin p => w.castLE p.isLt.le)) := by
    have := row_get (Γ := .nil) (A := fun place : Fin pattern.params => (pattern.param place).meant M (own_level pattern.names) (fun _ => (.prop : Expr ζ pattern.names.length 0).wkN place) (Links.deeper (fun _ => .prop) place)) p
    rw [Tele.nil_append, Term.meant_subst] at this
    exact this.trans (Term.meant_congr (by simp [(said.params p p.isLt).2.1]) fun _ _ => rfl)
  have place_ : ∀ p : Fin (0 + pattern.params), ∃ q : Fin pattern.params, p = q.natAdd 0 := none_before
  exact {
    type := fun p is => by
      obtain ⟨q, rfl⟩ := place_ p
      obtain ⟨level, at_⟩ := (opens.param q q.isLt).1 (by simpa using is)
      exact ⟨_, by rw [param_, at_, Term.meant]⟩
    param := fun p => by
      obtain ⟨q, rfl⟩ := place_ p
      rw [param_]
      refine Term.meant_spares (opens.param q q.isLt).2 (said.params q q.isLt).2.1 fun index low no => ?_
      have low := Nat.lt_of_lt_of_le low (said.params q q.isLt).1
      rw [hidden, ite_eq_left low] at no
      have := q.isLt
      rw [show index = q.val - 1 - (⟨q - 1 - index, by omega⟩ : Fin q.val).val by simp only; omega, Links.deeper_at]
      refine .var ?_
      rw [abreast_right]; simpa using no
    index := fun s i => by
      refine (congrArg (Spares _) (Ctx.proj_ofEntries _ i)).mpr ?_
      exact told_spares (fields := fun _ => False) (said.indices _ (kin_among s) i i.isLt) (opens.index _ (kin_among s) i i.isLt)
    field := fun case f => by
      refine (opens.field _ (kin_among case.1) _ (shape_among case) f f.isLt).imp (fun ⟨p, low, is, at_, rank⟩ => ⟨(⟨p, low⟩ : Fin pattern.params).natAdd 0, by simpa using is, (congrArg (pattern.told M f) at_).trans (var_ ⟨p, low⟩), by rw [param_]; simp only [rank]; rfl⟩) fun passes => ?_
      exact (told_spares (said.fields _ (kin_among case.1) _ (shape_among case) f f.isLt) passes).fewer (held _)
    arm := fun case own place => (told_in_spares (said.arms _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt) (opens.arm _ (kin_among case.1) _ (shape_among case) own own.isLt place place.isLt) _).fewer reached
    aim := fun case own i => by
      have low : i.val < _ := i.isLt
      simp only [of_is said] at low
      rw [Branching.Text.seen_aim, Fin.append_right]
      exact (told_in_spares (said.aims _ (kin_among case.1) _ (shape_among case) own own.isLt i low) (opens.aim _ (kin_among case.1) _ (shape_among case) own own.isLt i low) _).fewer reached
    target := fun case i => (told_spares (said.targets _ (kin_among case.1) _ (shape_among case) i i.isLt) (opens.target _ (kin_among case.1) _ (shape_among case) i i.isLt)).fewer (held _)
    last := fun case single one other less is => by
      have alone := (of_decide_eq_true single).1
      obtain ⟨shape, only⟩ := List.length_eq_one_iff.mp (show (pattern.kin case.1).cases.length = 1 from alone)
      have shape_ : pattern.shape case = shape := by have := shape_among case; rw [only] at this; exact List.mem_singleton.mp this
      exact one_.mp (opens.last _ (kin_among case.1) _ (only.trans (by rw [shape_])) one other less other.isLt (one_.mpr is)) }
/-- So each of them is opened where the types are declared. -/
theorem Opens.freed {these : Nat → Prop} (said : pattern.Says) (opens : pattern.Opens these) (p : Fin pattern.params) (is : these p) : (pattern.text M).Freed (p.natAdd 0) := ⟨_, opens.frees said, by simpa using is⟩
#print axioms Opens.freed
end Pattern

/-! ### A list, a tree and a pair -/

/-- Where each parameter is a type and each field is of one of them, all are opened. -/
theorem Pattern.Opens.bare {names : List String} {level : Level} {type recursor : Int} {params : Nat} {param : Nat → Term} {cases : List Shape} {anywhere plain above : Bool} (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0 ∧ shape.arms own = 0) (types : ∀ p, p < params → ∃ level, param p = .sort level)
    (fields : ∀ shape ∈ cases, ∀ f, f < shape.fields → ∃ p, p < params ∧ shape.field f = .bound (f + (params - 1 - p)) ∧ param p = .sort (shape.rank f)) : (bare_type names level type params param cases recursor anywhere plain above).Opens fun _ => True where
  param p low := by obtain ⟨level, is⟩ := types p low; exact ⟨fun _ => ⟨level, is⟩, by change (param p).Passes _; rw [is]; trivial⟩
  index := only fun _ => nofun
  field := only fun shape among f low => let ⟨p, low, is, rank⟩ := fields shape among f low; .inl ⟨p, low, trivial, is, rank⟩
  arm := only fun shape among one low => by rw [(own shape among one low).2]; exact fun _ => nofun
  aim := only fun shape among one low => by rw [(own shape among one low).1]; exact fun _ => nofun
  target := only fun _ _ _ => nofun
  last := only fun shape is _ other _ low _ => let ⟨p, low, is, _⟩ := fields shape (by rw [show cases = [shape] from is]; exact List.mem_singleton_self shape) other low; ⟨p, low, trivial, is⟩
theorem list_opens : list.Opens fun _ => True := .bare (by decide) (fun _ _ => ⟨_, rfl⟩) (by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro shape (rfl | rfl) f low
  · exact absurd low (Nat.not_lt_zero f)
  · obtain rfl : f = 0 := Nat.lt_one_iff.mp low; exact ⟨0, Nat.one_pos, rfl, rfl⟩)
theorem tree_opens : tree.Opens fun _ => True := .bare (by decide) (fun _ _ => ⟨_, rfl⟩) (by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro shape (rfl | rfl) f low
  · exact absurd low (Nat.not_lt_zero f)
  · obtain rfl : f = 0 := Nat.lt_one_iff.mp low; exact ⟨0, Nat.one_pos, rfl, rfl⟩)
theorem pair_opens : pair.Opens fun _ => True := .bare (by decide) (fun _ _ => ⟨_, rfl⟩) (by
  simp only [List.mem_singleton]
  rintro shape rfl f low
  exact ⟨f, low, congrArg Term.bound (show 1 = f + (2 - 1 - f) by have : f < 2 := low; omega), rfl⟩)
#print axioms list_opens
end Language.Kernel
