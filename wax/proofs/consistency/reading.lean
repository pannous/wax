/- A term of wax read as an expression of MetaLean. A free variable is read as whatever is given for it, so hypotheses need no order; a literal
   that is no count, which has no type, is read as `Prop`. -/
import rules_taken
import Metalean.SetSemantics.Consistency
import Metalean.Injectivity.Inversion
namespace Language.Kernel
open Metalean
open scoped Metalean.Domain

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
/-- What a declaration's level parameters are read as, where these are given for them. -/
def by_name (names : List String) (levels : List (Metalean.Level ℓ)) : String → Metalean.Level ℓ := fun name => levels[names.idxOf name]?.getD .zero
theorem Level.given_meant {names : List String} {levels : List Level} {given_ : String → Metalean.Level ℓ} {l : Level} (own : ∀ name ∈ l.parameters, name ∈ names) (long : levels.length = names.length) :
    (l.given names levels).meant given_ = l.meant (by_name names (levels.map (·.meant given_))) := by
  induction l with
  | zero => rfl
  | successor _ ih => simp only [Level.given, Level.meant, ih own]
  | max _ _ ih jh | imax _ _ ih jh => simp only [Level.given, Level.meant, ih fun _ is => own _ (List.mem_append_left _ is), jh fun _ is => own _ (List.mem_append_right _ is)]
  | parameter name =>
    have among := own name (by simp [Level.parameters])
    have low : names.idxOf name < levels.length := long ▸ List.idxOf_lt_length_of_mem among
    simp [Level.given, Level.meant, by_name, among, List.getElem?_eq_getElem low]

/-! ### Terms -/

/-- What the words of a world are read as: a constant, given these levels; a count and a text; and a field of a value of this type. -/
structure Meanings (ζ : Sigs) where
  constant : Int → {ℓ : Nat} → List (Metalean.Level ℓ) → Expr ζ ℓ 0
  number : Nat → {ℓ : Nat} → Expr ζ ℓ 0
  text : String → {ℓ : Nat} → Expr ζ ℓ 0
  projection : (owner field : Int) → {ℓ n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n
  projection_subst : ∀ {owner field : Int} {ℓ n m : Nat} {e : Expr ζ ℓ n} {σ : Subst ζ ℓ n m}, (projection owner field e).subst σ = projection owner field (e.subst σ)
/-- What a literal is read as. -/
def Meanings.literal (M : Meanings ζ) (t : Term) : Expr ζ ℓ 0 := (t.count.map fun count => M.number count).getD .prop
/-- What the binders gone into are read as, one binder further in. -/
def inward (bound : Nat → Expr ζ ℓ n) : Nat → Expr ζ ℓ (n + 1)
  | 0 => .var (Fin.last n)
  | index + 1 => (bound index).wk
variable {ζ : Sigs} {ℓ n : Nat} (M : Meanings ζ) (given_ : String → Metalean.Level ℓ)
def Term.meant : Term → {n : Nat} → (Int → Expr ζ ℓ n) → (Nat → Expr ζ ℓ n) → Expr ζ ℓ n
  | .bound index, _, _, inner => inner index
  | .free id, _, held, _ => held id
  | .sort level, _, _, _ => .sort (level.meant given_)
  | .constant id levels, _, _, _ => (M.constant id (levels.map (·.meant given_))).wkClosed
  | .apply a b, _, held, inner => .app (a.meant held inner) (b.meant held inner)
  | .lambda a b, _, held, inner => .lam (a.meant held inner) (b.meant (fun id => (held id).wk) (inward inner))
  | .pi a b, _, held, inner => .forallE (a.meant held inner) (b.meant (fun id => (held id).wk) (inward inner))
  | .letIn a b c, _, held, inner => .letE (a.meant held inner) (b.meant held inner) (c.meant (fun id => (held id).wk) (inward inner))
  | .numeral value, _, _, _ => (M.literal (.numeral value)).wkClosed
  | .large limbs, _, _, _ => (M.literal (.large limbs)).wkClosed
  | .quoted value, _, _, _ => (M.text value).wkClosed
  | .projection owner field of, _, held, inner => M.projection owner field (of.meant held inner)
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
  | projection _ _ _ ih => simp [Term.meant, ih, M.projection_subst]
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
  | projection _ _ _ ih => simp only [Term.meant]; rw [ih frees bounds]
  | _ => rfl
/-- A closed term is read as a closed expression. -/
theorem Term.meant_closed {t : Term} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} (bare : t.frees = []) (whole : t.loose = 0) {free' bound'} : t.meant M given_ free bound = (t.meant M given_ (n := 0) free' bound').wkClosed := by
  rw [← Expr.subst_closed _ (fun v => v.elim0), Term.meant_subst]
  exact Term.meant_congr (by simp [bare]) (by omega)

/-- What is read for a binder's place, with these put at the ones from this depth on, the last at the innermost. -/
def put (depth : Nat) (values : List (Expr ζ ℓ n)) (bound : Nat → Expr ζ ℓ n) (index : Nat) : Expr ζ ℓ n :=
  if index < depth then bound index else if index - depth < values.length then values[values.length - 1 - (index - depth)]?.getD .prop else bound (index - values.length)
theorem inward_put {depth : Nat} {values : List (Expr ζ ℓ n)} {bound : Nat → Expr ζ ℓ n} : inward (put depth values bound) = put (depth + 1) (values.map Expr.wk) (inward bound) := by
  funext index
  cases index with
  | zero => simp [inward, put]
  | succ index =>
    simp only [inward, put, Nat.add_lt_add_iff_right, Nat.add_sub_add_right, List.length_map]
    split
    · rfl
    · split
      · next low => rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      · rename_i above apart
        obtain ⟨less, is⟩ : ∃ less, index + 1 - values.length = less + 1 := ⟨index - values.length, by omega⟩
        rw [is, show index - values.length = less by omega]
theorem Term.placed_meant {values : List Term} (whole : ∀ v ∈ values, v.loose = 0) {t : Term} : ∀ {n depth : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.placed values depth).meant M given_ free bound = t.meant M given_ free (put depth (values.map (·.means M given_ free)) bound) := by
  have inner {n : Nat} {free : Int → Expr ζ ℓ n} : values.map (·.means M given_ fun id => (free id).wk) = (values.map (·.means M given_ free)).map Expr.wk := by
    rw [List.map_map]
    exact List.map_congr_left fun v among => by rw [Function.comp, Term.means, Term.means, Term.meant_wk]; exact Term.meant_congr (fun _ _ => rfl) (by have := whole v among; omega)
  induction t with
  | bound index =>
    intro n depth free bound
    simp only [Term.placed, Term.meant, put, List.length_map]
    split
    · rfl
    · split
      · next above low =>
        have low : values.length - 1 - (index - depth) < values.length := by omega
        rw [List.getElem?_map, List.getElem?_eq_getElem low]
        exact Term.meant_congr (fun _ _ => rfl) (by have := whole _ (List.getElem_mem low); intro index is; simp only [Option.getD_some] at is; omega)
      · rfl
  | lambda _ _ ih jh | pi _ _ ih jh => intro n depth free bound; simp only [Term.placed, Term.meant, ih, jh, inner, inward_put]
  | letIn _ _ _ ih jh kh => intro n depth free bound; simp only [Term.placed, Term.meant, ih, jh, kh, inner, inward_put]
  | apply _ _ ih jh => intro n depth free bound; simp only [Term.placed, Term.meant, ih, jh]
  | projection _ _ _ ih => intro n depth free bound; simp only [Term.placed, Term.meant, ih]
  | _ => intros; rfl
theorem inward_inst {e : Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} : (fun index => (inward bound index).inst e) = put 0 [e] bound := by
  funext index; cases index with
  | zero => simp [inward, put, Expr.inst]
  | succ index => simp [inward, put]
/-- A binder's body with a value put in is the reading of it with that value's put in. -/
theorem Term.placed_means {body v : Term} (whole : v.loose = 0) {free : Int → Expr ζ ℓ n} : (body.placed [v] 0).means M given_ free = (body.meant M given_ (fun id => (free id).wk) (inward fun _ => .prop)).inst (v.means M given_ free) := by
  rw [Term.means, Term.placed_meant (by simpa using whole), Expr.inst, Term.meant_subst]
  refine congrArg₂ (Term.meant M given_ body) (funext fun id => (Expr.inst_wk _ _).symm) ?_
  exact inward_inst.symm

/-- The variables read as before, one binder further in, and this one as the binder's. -/
def entering (free : Int → Expr ζ ℓ n) (key : Int) (id : Int) : Expr ζ ℓ (n + 1) := if id = key then .var (Fin.last n) else (free id).wk
/-- A binder's body read with a variable it does not have is the body. -/
theorem Term.read_means {body : Term} {key : Int} {free : Int → Expr ζ ℓ n} (apart : key ∉ body.frees) : (body.read key).means M given_ (entering free key) = body.meant M given_ (fun id => (free id).wk) (inward fun _ => .prop) := by
  rw [Term.means, Term.placed_meant (by simp [Term.loose])]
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
  | projection _ _ _ ih => intro n depth free bound; simp only [Term.enclosed, Term.meant, ih]
  | _ => intros; simp [Term.enclosed, Term.meant]
theorem Term.enclosed_means {t : Term} {key : Int} {free : Int → Expr ζ ℓ n} (whole : t.loose = 0) : (t.enclosed key false 0).meant M given_ (fun id => (free id).wk) (inward fun _ => .prop) = t.means M given_ (entering free key) := by
  rw [Term.enclosed_meant]; exact Term.meant_congr (fun _ _ => rfl) (by omega)

/-- A term at levels given for its parameters: all it names must be among them. -/
theorem Term.given_meant {names : List String} {levels : List Level} {t : Term} (own : ∀ name ∈ t.parameters, name ∈ names) (long : levels.length = names.length) :
    ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, (t.given names levels).meant M given_ free bound = t.meant M (by_name names (levels.map (·.meant given_))) free bound := by
  induction t with
  | sort level => intros; simp only [Term.given, Term.meant, Level.given_meant own long]
  | constant id held =>
    intros; simp only [Term.given, Term.meant, List.map_map]
    exact congrArg (fun levels => (M.constant id levels).wkClosed) (List.map_congr_left fun level is => Level.given_meant (fun name among => own name (List.mem_flatMap.mpr ⟨level, is, among⟩)) long)
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intros; simp only [Term.given, Term.meant, ih fun _ is => own _ (List.mem_append_left _ is), jh fun _ is => own _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh =>
    intros; simp only [Term.given, Term.meant, ih fun _ is => own _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => own _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => own _ (List.mem_append_right _ is)]
  | projection _ _ _ ih => intros; simp only [Term.given, Term.meant, ih own]
  | _ => intros; rfl

/-! ### Terms given many -/

/-- What a constant given these is read as. -/
def Meanings.call (M : Meanings ζ) (id : Int) (levels : List (Metalean.Level ℓ)) (args : List (Expr ζ ℓ n)) : Expr ζ ℓ n := (M.constant id levels).wkClosed.appList args
theorem Term.applied_means {args : List Term} {free : Int → Expr ζ ℓ n} : ∀ {f : Term}, (f.applied args).means M given_ free = (f.means M given_ free).appList (args.map (·.means M given_ free)) := by
  induction args with
  | nil => intro f; rfl
  | cons one rest ih => intro f; exact ih
theorem Term.call_means {id : Int} {levels : List Level} {args : List Term} {free : Int → Expr ζ ℓ n} : ((Term.constant id levels).applied args).means M given_ free = M.call id (levels.map (·.meant given_)) (args.map (·.means M given_ free)) := Term.applied_means
theorem Term.applied_whole {args : List Term} : ∀ {f : Term}, (f.applied args).loose = 0 ↔ f.loose = 0 ∧ ∀ one ∈ args, one.loose = 0 := by
  induction args with
  | nil => intro f; simp [Term.applied]
  | cons one rest ih => intro f; rw [show f.applied (one :: rest) = (Term.apply f one).applied rest from rfl, ih]; simp [Term.loose, and_assoc]
theorem Term.applied_frees {args : List Term} {id : Int} : ∀ {f : Term}, id ∈ (f.applied args).frees ↔ id ∈ f.frees ∨ ∃ one ∈ args, id ∈ one.frees := by
  induction args with
  | nil => intro f; simp [Term.applied]
  | cons one rest ih => intro f; rw [show f.applied (one :: rest) = (Term.apply f one).applied rest from rfl, ih]; simp [Term.frees, or_assoc]
theorem Term.given_under {names : List String} {levels : List Level} {t : Term} : ∀ {count : Nat}, (t.given names levels).under count = (t.under count).given names levels := by
  induction t with
  | pi _ _ _ jh => intro count; cases count <;> simp [Term.given, Term.under, jh]
  | _ => intro count; cases count <;> rfl
theorem Term.under_loose {t : Term} : ∀ {count depth : Nat}, t.loose ≤ depth → (t.under count).loose ≤ depth + count := by
  induction t with
  | pi _ _ _ jh => intro count depth low; cases count with
    | zero => exact low
    | succ count => simp only [Term.loose] at low; have := jh (count := count) (depth := depth + 1) (by omega); simp only [Term.under]; omega
  | _ => intro count depth low; cases count <;> exact Nat.le_add_right_of_le low
theorem Term.under_frees {t : Term} {id : Int} : ∀ {count : Nat}, id ∈ (t.under count).frees → id ∈ t.frees := by
  induction t with
  | pi _ _ _ jh => intro count is; cases count with
    | zero => exact is
    | succ count => exact List.mem_append_right _ (jh is)
  | _ => intro count is; cases count <;> exact is
theorem Term.under_parameters {t : Term} {name : String} : ∀ {count : Nat}, name ∈ (t.under count).parameters → name ∈ t.parameters := by
  induction t with
  | pi _ _ _ jh => intro count is; cases count with
    | zero => exact is
    | succ count => exact List.mem_append_right _ (jh is)
  | _ => intro count is; cases count <;> exact is

/-! ### Variables and binders of the terms the rules make -/

theorem Term.placed_loose {values : List Term} (whole : ∀ v ∈ values, v.loose = 0) {t : Term} : ∀ {depth : Nat}, t.loose ≤ depth + values.length → (t.placed values depth).loose ≤ depth := by
  induction t with
  | bound index =>
    intro depth low; simp only [Term.loose] at low; simp only [Term.placed]
    split
    · simp only [Term.loose]; omega
    · have low : values.length - 1 - (index - depth) < values.length := by omega
      rw [ite_eq_left (by omega), List.getElem?_eq_getElem low]; have := whole _ (List.getElem_mem low); simp only [Option.getD_some]; omega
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
theorem Term.placed_frees {values : List Term} {t : Term} {id : Int} : ∀ {depth : Nat}, id ∈ (t.placed values depth).frees → id ∈ t.frees ∨ ∃ v ∈ values, id ∈ v.frees := by
  induction t with
  | bound index =>
    intro depth is; simp only [Term.placed] at is
    split at is
    · simp [Term.frees] at is
    · split at is
      · next low =>
        have low : values.length - 1 - (index - depth) < values.length := by omega
        rw [List.getElem?_eq_getElem low] at is; exact .inr ⟨_, List.getElem_mem low, is⟩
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

/-! ### What has no type -/

/-- What is given where no function is: nothing gives it a type. -/
def untyped {ζ : Sigs} {ℓ n : Nat} : Expr ζ ℓ n := .app .prop .prop
theorem untyped_is {ζ : Sigs} {E : Env ζ} (sane : E ⊢ ok) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} : ¬ E[Γ] ⊢ untyped : A := fun typed => by
  obtain ⟨_, _, function_, _⟩ := Defeq.app_inv typed
  have e := congrArg unpack (typeValue_eq sane good (Defeq.sort_inv function_))
  simp [value, eval_eq E Γ (.sort _), eval_pi, pi, evaluate] at e
end Language.Kernel
