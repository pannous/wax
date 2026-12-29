/- A term of wax read as an expression of MetaLean. A free variable is read as whatever is given for it, so hypotheses need no order; what the
   rules give no type here (a number, a text, a projection) is read as `Prop`, which nothing says of them. -/
import rules_taken
import Metalean.SetSemantics.Consistency
import Metalean.Injectivity.Inversion
namespace Language.Kernel
open Metalean

/-! ### Levels -/

/-- A level, given one for each parameter. -/
def Level.meant (given_ : String → Metalean.Level ℓ) : Level → Metalean.Level ℓ
  | .zero => .zero
  | .successor of => (of.meant given_).succ
  | .max a b => (a.meant given_).max (b.meant given_)
  | .imax a b => (a.meant given_).imax (b.meant given_)
  | .parameter name => given_ name
theorem Level.meant_value {given_ : String → Metalean.Level ℓ} {ν : Fin ℓ → Nat} {l : Level} : (l.meant given_).eval ν = l.value fun name => (given_ name).eval ν := by
  induction l <;> simp_all [Level.meant, Level.value, Nat.imax]
/-- Levels worth the same are read as one. -/
theorem Level.Same.meant {one other : Level} (same : one.Same other) (given_ : String → Metalean.Level ℓ) : one.meant given_ = other.meant given_ :=
  Metalean.Level.ext fun ν => by rw [Level.meant_value, Level.meant_value, same]
/-- The parameters a level names. -/
def Level.parameters : Level → List String
  | .zero => []
  | .successor of => of.parameters
  | .max a b | .imax a b => a.parameters ++ b.parameters
  | .parameter name => [name]
/-- What a declaration's parameters are read as where it is given these levels. -/
def passed (names : List String) (levels : List Level) (given_ : String → Metalean.Level ℓ) : String → Metalean.Level ℓ := fun name => (levels[names.idxOf name]?.getD .zero).meant given_
theorem Level.given_meant {names : List String} {levels : List Level} {given_ : String → Metalean.Level ℓ} {l : Level} (own : ∀ name ∈ l.parameters, name ∈ names) (long : levels.length = names.length) :
    (l.given names levels).meant given_ = l.meant (passed names levels given_) := by
  induction l with
  | zero => rfl
  | successor _ ih => simp only [Level.given, Level.meant, ih own]
  | max _ _ ih jh | imax _ _ ih jh => simp only [Level.given, Level.meant, ih fun _ is => own _ (List.mem_append_left _ is), jh fun _ is => own _ (List.mem_append_right _ is)]
  | parameter name =>
    have among := own name (by simp [Level.parameters])
    have low : names.idxOf name < levels.length := long ▸ List.idxOf_lt_length_of_mem among
    simp [Level.given, Level.meant, passed, among, List.getElem?_eq_getElem low]

/-! ### Terms -/

/-- What a constant is read as, at levels for its parameters by their places. -/
abbrev Meanings (ζ : Sigs) := Int → {ℓ : Nat} → (Nat → Metalean.Level ℓ) → Expr ζ ℓ 0
/-- What the binders gone into are read as, one binder further in. -/
def inward (bound : Nat → Expr ζ ℓ n) : Nat → Expr ζ ℓ (n + 1)
  | 0 => .var (Fin.last n)
  | index + 1 => (bound index).wk
variable {ζ : Sigs} {ℓ n : Nat} (M : Meanings ζ) (given_ : String → Metalean.Level ℓ)
def Term.meant : Term → {n : Nat} → (Int → Expr ζ ℓ n) → (Nat → Expr ζ ℓ n) → Expr ζ ℓ n
  | .bound index, _, _, inner => inner index
  | .free id, _, held, _ => held id
  | .sort level, _, _, _ => .sort (level.meant given_)
  | .constant id levels, _, _, _ => (M id fun place => (levels[place]?.getD .zero).meant given_).wkClosed
  | .apply a b, _, held, inner => .app (a.meant held inner) (b.meant held inner)
  | .lambda a b, _, held, inner => .lam (a.meant held inner) (b.meant (fun id => (held id).wk) (inward inner))
  | .pi a b, _, held, inner => .forallE (a.meant held inner) (b.meant (fun id => (held id).wk) (inward inner))
  | .letIn a b c, _, held, inner => .letE (a.meant held inner) (b.meant held inner) (c.meant (fun id => (held id).wk) (inward inner))
  | _, _, _, _ => .prop
/-- A term no binder is open in. -/
def Term.means (t : Term) (free : Int → Expr ζ ℓ n) : Expr ζ ℓ n := t.meant M given_ free fun _ => .prop

variable {M given_}
theorem Term.meant_subst {t : Term} {n m : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} :
    (t.meant M given_ free bound).subst σ = t.meant M given_ (fun id => (free id).subst σ) (fun index => (bound index).subst σ) := by
  have inner {n m : Nat} {bound : Nat → Expr ζ ℓ n} {σ : Subst ζ ℓ n m} : (fun index => (inward bound index).subst σ.lift) = inward fun index => (bound index).subst σ := by
    funext index; cases index <;> simp [inward]
  induction t generalizing n m with
  | lambda _ _ ih jh | pi _ _ ih jh => simp [Term.meant, ih, jh, inner]
  | letIn _ _ _ ih jh kh => simp [Term.meant, ih, jh, kh, inner]
  | apply _ _ ih jh => simp [Term.meant, ih, jh]
  | _ => simp [Term.meant]
theorem Term.meant_wk {t : Term} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} : (t.meant M given_ free bound).wk = t.meant M given_ (fun id => (free id).wk) (fun index => (bound index).wk) := by
  simp only [← Expr.subst_wk, Term.meant_subst]
/-- The reading rests on the variables the term has alone. -/
theorem Term.meant_congr {t : Term} {n : Nat} {free free' : Int → Expr ζ ℓ n} {bound bound' : Nat → Expr ζ ℓ n} (frees : ∀ id ∈ t.frees, free id = free' id) (bounds : ∀ index, index < t.loose → bound index = bound' index) :
    t.meant M given_ free bound = t.meant M given_ free' bound' := by
  have inner {n k : Nat} {bound bound' : Nat → Expr ζ ℓ n} (same : ∀ index, index < k - 1 → bound index = bound' index) : ∀ index, index < k → inward bound index = inward bound' index := by
    intro index low; cases index with
    | zero => rfl
    | succ index => simp only [inward]; rw [same index (by omega)]
  induction t generalizing n with
  | bound index => exact bounds index (by simp [Term.loose])
  | free id => exact frees id (by simp [Term.frees])
  | lambda _ _ ih jh | pi _ _ ih jh =>
    simp only [Term.frees, List.mem_append] at frees; simp only [Term.loose] at bounds
    simp only [Term.meant]
    rw [ih (fun id is => frees id (.inl is)) fun index low => bounds index (by omega), jh (fun id is => by rw [frees id (.inr is)]) (inner fun index low => bounds index (by omega))]
  | letIn _ _ _ ih jh kh =>
    simp only [Term.frees, List.mem_append] at frees; simp only [Term.loose] at bounds
    simp only [Term.meant]
    rw [ih (fun id is => frees id (.inl (.inl is))) fun index low => bounds index (by omega), jh (fun id is => frees id (.inl (.inr is))) fun index low => bounds index (by omega),
      kh (fun id is => by rw [frees id (.inr is)]) (inner fun index low => bounds index (by omega))]
  | apply _ _ ih jh =>
    simp only [Term.frees, List.mem_append] at frees; simp only [Term.loose] at bounds
    simp only [Term.meant]
    rw [ih (fun id is => frees id (.inl is)) fun index low => bounds index (by omega), jh (fun id is => frees id (.inr is)) fun index low => bounds index (by omega)]
  | _ => rfl
/-- A closed term is read as a closed expression. -/
theorem Term.meant_closed {t : Term} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} (bare : t.frees = []) (whole : t.loose = 0) {free' bound'} : t.meant M given_ free bound = (t.meant M given_ (n := 0) free' bound').wkClosed := by
  rw [← Expr.subst_closed _ (fun v => v.elim0), Term.meant_subst]
  exact Term.meant_congr (by simp [bare]) (by omega)

/-- What is read for a binder's place, with this put at it. -/
def put (depth : Nat) (value : Expr ζ ℓ n) (bound : Nat → Expr ζ ℓ n) (index : Nat) : Expr ζ ℓ n := if index < depth then bound index else if index = depth then value else bound (index - 1)
theorem inward_put {depth : Nat} {value : Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} : inward (put depth value bound) = put (depth + 1) value.wk (inward bound) := by
  funext index
  cases index with
  | zero => simp [inward, put]
  | succ index =>
    simp only [inward, put, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, Nat.add_sub_cancel]
    split
    · rfl
    · split
      · rfl
      · rename_i above apart
        obtain ⟨index, rfl⟩ : ∃ less, index = less + 1 := ⟨index - 1, by omega⟩
        rfl
theorem Term.placed_meant {v : Term} (whole : v.loose = 0) {t : Term} : ∀ {n depth : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, (t.placed [v] depth).meant M given_ free bound = t.meant M given_ free (put depth (v.means M given_ free) bound) := by
  have inner {n : Nat} {free : Int → Expr ζ ℓ n} : v.means M given_ (fun id => (free id).wk) = (v.means M given_ free).wk := by
    rw [Term.means, Term.means, Term.meant_wk]; exact Term.meant_congr (fun _ _ => rfl) (by omega)
  induction t with
  | bound index =>
    intro n depth free bound
    simp only [Term.placed, Term.meant, put, List.length_singleton]
    split
    · rfl
    · split
      · next above low => rw [ite_eq_left (by omega), show index - depth = 0 by omega]; exact Term.meant_congr (t := v) (fun _ _ => rfl) (by omega)
      · next above high => rw [ite_eq_right (by omega)]; rfl
  | lambda _ _ ih jh | pi _ _ ih jh => intro n depth free bound; simp only [Term.placed, Term.meant, ih, jh, inner, inward_put]
  | letIn _ _ _ ih jh kh => intro n depth free bound; simp only [Term.placed, Term.meant, ih, jh, kh, inner, inward_put]
  | apply _ _ ih jh => intro n depth free bound; simp only [Term.placed, Term.meant, ih, jh]
  | _ => intros; rfl
theorem inward_inst {e : Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} : (fun index => (inward bound index).inst e) = put 0 e bound := by
  funext index; cases index with
  | zero => simp [inward, put, Expr.inst]
  | succ index => exact Expr.inst_wk _ _
/-- A binder's body with a value put in is the reading of it with that value's put in. -/
theorem Term.placed_means {body v : Term} (whole : v.loose = 0) {free : Int → Expr ζ ℓ n} : (body.placed [v] 0).means M given_ free = (body.meant M given_ (fun id => (free id).wk) (inward fun _ => .prop)).inst (v.means M given_ free) := by
  rw [Term.means, Term.placed_meant whole, Expr.inst, Term.meant_subst]
  refine congrArg₂ (Term.meant M given_ body) (funext fun id => (Expr.inst_wk _ _).symm) ?_
  exact inward_inst.symm

/-- The variables read as before, one binder further in, and this one as the binder's. -/
def entering (free : Int → Expr ζ ℓ n) (key : Int) (id : Int) : Expr ζ ℓ (n + 1) := if id = key then .var (Fin.last n) else (free id).wk
/-- A binder's body read with a variable it does not have is the body. -/
theorem Term.read_means {body : Term} {key : Int} {free : Int → Expr ζ ℓ n} (apart : key ∉ body.frees) : (body.read key).means M given_ (entering free key) = body.meant M given_ (fun id => (free id).wk) (inward fun _ => .prop) := by
  rw [Term.means, Term.placed_meant rfl]
  refine Term.meant_congr (fun id is => by simp [entering, show id ≠ key from fun same => apart (same ▸ is)]) fun index _ => ?_
  cases index <;> simp [put, inward, Term.means, Term.meant, entering, Expr.wk, Expr.wkFrom, Expr.rename]
theorem Term.wk_means {t : Term} {key : Int} {free : Int → Expr ζ ℓ n} (apart : key ∉ t.frees) (whole : t.loose = 0) : t.means M given_ (entering free key) = (t.means M given_ free).wk := by
  rw [Term.means, Term.means, Term.meant_wk]
  exact Term.meant_congr (fun id is => by simp [entering, show id ≠ key from fun same => apart (same ▸ is)]) (by omega)
/-- What a variable stood for closed over again. -/
theorem Term.enclosed_meant {t : Term} {key : Int} : ∀ {n depth : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, (t.enclosed key false depth).meant M given_ free bound = t.meant M given_ (fun id => if id = key then bound depth else free id) bound := by
  have inner {n depth : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} : (fun id => (if id = key then bound depth else free id).wk) = fun id => if id = key then inward bound (depth + 1) else (free id).wk := by
    funext id; split <;> rfl
  induction t with
  | free id => intro n depth free bound; by_cases same : id = key <;> simp [Term.enclosed, Term.meant, same]
  | lambda _ _ ih jh | pi _ _ ih jh => intro n depth free bound; simp only [Term.enclosed, Term.meant, ih, jh, inner]
  | letIn _ _ _ ih jh kh => intro n depth free bound; simp only [Term.enclosed, Term.meant, ih, jh, kh, inner]
  | apply _ _ ih jh => intro n depth free bound; simp only [Term.enclosed, Term.meant, ih, jh]
  | _ => intros; simp [Term.enclosed, Term.meant]
theorem Term.enclosed_means {t : Term} {key : Int} {free : Int → Expr ζ ℓ n} (whole : t.loose = 0) : (t.enclosed key false 0).meant M given_ (fun id => (free id).wk) (inward fun _ => .prop) = t.means M given_ (entering free key) := by
  rw [Term.enclosed_meant]; exact Term.meant_congr (fun _ _ => rfl) (by omega)

/-- The level parameters a term names. -/
def Term.parameters : Term → List String
  | .sort level => level.parameters
  | .constant _ levels => levels.flatMap Level.parameters
  | .apply a b | .lambda a b | .pi a b => a.parameters ++ b.parameters
  | .letIn a b c => a.parameters ++ b.parameters ++ c.parameters
  | .projection _ _ of => of.parameters
  | _ => []
/-- A term at levels given for its parameters: all it names must be among them. -/
theorem Term.given_meant {names : List String} {levels : List Level} {t : Term} (own : ∀ name ∈ t.parameters, name ∈ names) (long : levels.length = names.length) :
    ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, (t.given names levels).meant M given_ free bound = t.meant M (passed names levels given_) free bound := by
  induction t with
  | sort level => intros; simp only [Term.given, Term.meant, Level.given_meant own long]
  | constant id held =>
    intros; simp only [Term.given, Term.meant]
    refine congrArg (fun levels => (M id levels).wkClosed) (funext fun place => ?_)
    rw [List.getElem?_map]
    cases is : held[place]? with
    | none => rfl
    | some level => exact Level.given_meant (fun name among => own name (List.mem_flatMap.mpr ⟨level, List.mem_of_getElem? is, among⟩)) long
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intros; simp only [Term.given, Term.meant, ih fun _ is => own _ (List.mem_append_left _ is), jh fun _ is => own _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh =>
    intros; simp only [Term.given, Term.meant, ih fun _ is => own _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => own _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => own _ (List.mem_append_right _ is)]
  | _ => intros; rfl

/-! ### Variables and binders of the terms the rules make -/

theorem Term.placed_loose {v : Term} (whole : v.loose = 0) {t : Term} : ∀ {depth : Nat}, t.loose ≤ depth + 1 → (t.placed [v] depth).loose ≤ depth := by
  induction t with
  | bound index =>
    intro depth low; simp only [Term.loose] at low; simp only [Term.placed, List.length_singleton]
    split
    · simp only [Term.loose]; omega
    · rw [ite_eq_left (by omega), show index - depth = 0 by omega]; simp [whole]
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.placed, Term.loose]
/-- Nothing is put in a term no binder is open in. -/
theorem Term.placed_same {v t : Term} : ∀ {depth : Nat}, t.loose ≤ depth → t.placed [v] depth = t := by
  induction t with
  | bound index => intro depth low; simp only [Term.loose] at low; simp only [Term.placed]; rw [ite_eq_left (by omega)]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth low; simp only [Term.loose] at low; simp only [Term.placed]; rw [ih (by omega), jh (by omega)]
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose] at low; simp only [Term.placed]; rw [ih (by omega), jh (by omega), kh (by omega)]
  | projection _ _ _ ih => intro depth low; simp only [Term.placed]; rw [ih low]
  | _ => intros; rfl
theorem Term.loose_placed {v t : Term} : ∀ {depth : Nat}, (t.placed [v] depth).loose ≤ depth → t.loose ≤ depth + 1 := by
  induction t with
  | bound index =>
    intro depth low; simp only [Term.placed, List.length_singleton] at low
    split at low
    · simp only [Term.loose] at low ⊢; omega
    · split at low
      · simp only [Term.loose]; omega
      · simp only [Term.loose] at low ⊢; omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.placed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.loose]
theorem Term.enclosed_loose {key : Int} {t : Term} : ∀ {depth : Nat}, t.loose ≤ depth → (t.enclosed key false depth).loose ≤ depth + 1 := by
  induction t with
  | free id => intro depth _; simp only [Term.enclosed]; split <;> simp [Term.loose]
  | bound index => intro depth low; simp only [Term.enclosed, Term.loose] at low ⊢; omega
  | lambda _ _ ih jh | pi _ _ ih jh => intro depth low; simp only [Term.loose, Term.enclosed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth + 1) (by omega); omega
  | letIn _ _ _ ih jh kh => intro depth low; simp only [Term.loose, Term.enclosed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); have := kh (depth := depth + 1) (by omega); omega
  | apply _ _ ih jh => intro depth low; simp only [Term.loose, Term.enclosed] at low ⊢; have := ih (depth := depth) (by omega); have := jh (depth := depth) (by omega); omega
  | projection _ _ _ ih => intro depth low; exact ih low
  | _ => intros; simp [Term.enclosed, Term.loose]
theorem Term.given_loose {names : List String} {levels : List Level} {t : Term} : (t.given names levels).loose = t.loose := by induction t <;> simp_all [Term.given, Term.loose]
theorem Term.given_frees {names : List String} {levels : List Level} {t : Term} : (t.given names levels).frees = t.frees := by induction t <;> simp_all [Term.given, Term.frees]
theorem Term.placed_frees {v t : Term} {id : Int} : ∀ {depth : Nat}, id ∈ (t.placed [v] depth).frees → id ∈ t.frees ∨ id ∈ v.frees := by
  induction t with
  | bound index =>
    intro depth is; simp only [Term.placed, List.length_singleton] at is
    split at is
    · simp [Term.frees] at is
    · split at is
      · next low => rw [show index - depth = 0 by omega] at is; exact .inr is
      · simp [Term.frees] at is
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth is; simp only [Term.placed, Term.frees, List.mem_append] at is ⊢; exact is.elim (fun is => (ih is).imp_left .inl) fun is => (jh is).imp_left .inr
  | letIn _ _ _ ih jh kh => intro depth is; simp only [Term.placed, Term.frees, List.mem_append] at is ⊢; exact is.elim (·.elim (fun is => (ih is).imp_left (.inl ∘ .inl)) fun is => (jh is).imp_left (.inl ∘ .inr)) fun is => (kh is).imp_left .inr
  | projection _ _ _ ih => intro depth is; exact ih is
  | _ => intro depth is; exact .inl is
theorem Term.enclosed_frees {key id : Int} {t : Term} : ∀ {depth : Nat}, id ∈ (t.enclosed key false depth).frees → id ∈ t.frees ∧ id ≠ key := by
  induction t with
  | free held => intro depth is; simp only [Term.enclosed] at is; split at is <;> simp_all [Term.frees]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth is; simp only [Term.enclosed, Term.frees, List.mem_append] at is ⊢; exact is.elim (fun is => (ih is).imp_left .inl) fun is => (jh is).imp_left .inr
  | letIn _ _ _ ih jh kh => intro depth is; simp only [Term.enclosed, Term.frees, List.mem_append] at is ⊢; exact is.elim (·.elim (fun is => (ih is).imp_left (.inl ∘ .inl)) fun is => (jh is).imp_left (.inl ∘ .inr)) fun is => (kh is).imp_left .inr
  | projection _ _ _ ih => intro depth is; exact ih is
  | _ => intro depth is; simp [Term.enclosed, Term.frees] at is
theorem Term.placed_uses {v t : Term} {id : Int} : ∀ {depth : Nat}, (t.placed [v] depth).uses id → t.uses id ∨ v.uses id := by
  induction t with
  | bound index =>
    intro depth is; simp only [Term.placed, List.length_singleton] at is
    split at is
    · exact is.elim
    · split at is
      · next low => rw [show index - depth = 0 by omega] at is; exact .inr is
      · exact is.elim
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth is; exact is.elim (fun is => (ih is).imp_left .inl) fun is => (jh is).imp_left .inr
  | letIn _ _ _ ih jh kh => intro depth is; exact is.elim (fun is => (ih is).imp_left .inl) (·.elim (fun is => (jh is).imp_left (.inr ∘ .inl)) fun is => (kh is).imp_left (.inr ∘ .inr))
  | projection _ _ _ ih => intro depth is; exact is.elim (.inl ∘ .inl) fun is => (ih is).imp_left .inr
  | _ => intro depth is; exact .inl is
theorem Term.enclosed_uses {key id : Int} {t : Term} : ∀ {depth : Nat}, (t.enclosed key false depth).uses id ↔ t.uses id := by
  induction t with
  | free held => intro depth; simp only [Term.enclosed]; split <;> simp [Term.uses]
  | _ => intros; simp_all [Term.enclosed, Term.uses]
theorem Term.given_uses {names : List String} {levels : List Level} {id : Int} {t : Term} : (t.given names levels).uses id ↔ t.uses id := by induction t <;> simp_all [Term.given, Term.uses]
end Language.Kernel
