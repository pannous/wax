/- What a type with parameters says as wax declares it is read as what MetaLean's says. -/
import links_stand
import grounded
import parametric
import templates
namespace Language.Kernel
open Metalean

variable {ζ ζ' : Sigs} {ℓ ℓ' n m : Nat}
/-! ### Terms under other levels, and in a larger environment -/

theorem inward_instL {bound : Nat → Expr ζ ℓ n} {put_ : Param ℓ → Metalean.Level ℓ'} : (fun index => (inward bound index){put_}) = inward fun index => (bound index){put_} := by
  funext index; cases index <;> simp [inward]
/-- What these constants are read as at some levels is, with others put for the parameters of these, what they are read as at what the levels become; so are literals and fields. -/
structure Meanings.Steady (M : Meanings ζ) (among : Int → Prop) : Prop where
  constant : ∀ id, among id → ∀ {ℓ ℓ' : Nat} (levels : List (Metalean.Level ℓ)) (put_ : Param ℓ → Metalean.Level ℓ'), (M.constant id levels){put_} = M.constant id (levels.map (·{put_}))
  number : ∀ count {ℓ ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ'), (M.number count : Expr ζ ℓ 0){put_} = M.number count
  text : ∀ value {ℓ ℓ' : Nat} (put_ : Param ℓ → Metalean.Level ℓ'), (M.text value : Expr ζ ℓ 0){put_} = M.text value
  projection : ∀ owner field {ℓ ℓ' n : Nat} (put_ : Param ℓ → Metalean.Level ℓ') (e : Expr ζ ℓ n), (M.projection owner field e){put_} = M.projection owner field (e{put_})
theorem Meanings.Steady.literal {M : Meanings ζ} {among : Int → Prop} (steady : M.Steady among) (put_ : Param ℓ → Metalean.Level ℓ') (t : Term) : (M.literal t : Expr ζ ℓ 0){put_} = M.literal t := by
  unfold Meanings.literal; cases t.count <;> simp [steady.number]
/-- A term that names no others keeps so. -/
theorem Term.meant_instL {M : Meanings ζ} {among : Int → Prop} (steady : M.Steady among) {t : Term} {given_ : String → Metalean.Level ℓ} {put_ : Param ℓ → Metalean.Level ℓ'} : (∀ id, t.uses id → among id) → ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.meant M given_ free bound){put_} = t.meant M (fun name => (given_ name){put_}) (fun id => (free id){put_}) fun index => (bound index){put_} := by
  induction t with
  | lambda _ _ ih jh | pi _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is), inward_instL]
  | letIn _ _ _ ih jh kh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr (.inl is)), kh fun id is => names id (.inr (.inr is)), inward_instL]
  | apply _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is)]
  | sort => intros; simp [Term.meant, Level.meant_given]
  | constant id levels => intro names; intros; simp [Term.meant, steady.constant id (names id rfl), List.map_map, Function.comp_def, Level.meant_given]
  | projection owner _ _ ih => intro names; intros; simp [Term.meant, steady.projection owner, ih fun id is => names id (.inr is)]
  | numeral | large => intros; simp [Term.meant, steady.literal]
  | quoted => intros; simp [Term.meant, steady.text]
  | bound | free => intros; rfl
theorem inward_map {bound : Nat → Expr ζ ℓ n} {within : ζ ≤ ζ'} : (fun index => (inward bound index).map within) = inward fun index => (bound index).map within := by
  funext index; cases index <;> simp [inward]
/-- These constants, literals and fields are read alike in both environments. -/
structure Meanings.Alike (within : ζ ≤ ζ') (M : Meanings ζ) (M' : Meanings ζ') (among : Int → Prop) : Prop where
  constant : ∀ id, among id → ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), (M.constant id levels).map within = M'.constant id levels
  number : ∀ count {ℓ : Nat}, (M.number count : Expr ζ ℓ 0).map within = M'.number count
  text : ∀ value {ℓ : Nat}, (M.text value : Expr ζ ℓ 0).map within = M'.text value
  projection : ∀ owner, among owner → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), (M.projection owner field e).map within = M'.projection owner field (e.map within)
theorem Term.meant_map {M : Meanings ζ} {M' : Meanings ζ'} {among : Int → Prop} {within : ζ ≤ ζ'} (alike : M.Alike within M' among) {t : Term} {given_ : String → Metalean.Level ℓ} : (∀ id, t.uses id → among id) → ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.meant M given_ free bound).map within = t.meant M' given_ (fun id => (free id).map within) fun index => (bound index).map within := by
  have literal : ∀ t : Term, (M.literal t : Expr ζ ℓ 0).map within = M'.literal t := fun t => by unfold Meanings.literal; cases t.count <;> simp [alike.number]
  induction t with
  | lambda _ _ ih jh | pi _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is), inward_map]
  | letIn _ _ _ ih jh kh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr (.inl is)), kh fun id is => names id (.inr (.inr is)), inward_map]
  | apply _ _ ih jh => intro names; intros; simp [Term.meant, ih fun id is => names id (.inl is), jh fun id is => names id (.inr is)]
  | sort => intros; simp [Term.meant]
  | constant id levels => intro names; intros; simp [Term.meant, alike.constant id (names id rfl)]
  | projection owner _ _ ih => intro names; intros; simp [Term.meant, alike.projection owner (names owner (.inl rfl)), ih fun id is => names id (.inr is)]
  | numeral | large => intros; simp [Term.meant, literal]
  | quoted => intros; simp [Term.meant, alike.text]
  | bound | free => intros; rfl
/-- The reading rests on the level parameters the term names alone. -/
theorem Level.meant_named {level : Level} {given_ given_' : String → Metalean.Level ℓ} (same : ∀ name ∈ level.parameters, given_ name = given_' name) : level.meant given_ = level.meant given_' := by
  induction level <;> simp_all [Level.meant, Level.parameters]
theorem Term.meant_levels {t : Term} {M : Meanings ζ} {given_ given_' : String → Metalean.Level ℓ} : (∀ name ∈ t.parameters, given_ name = given_' name) → ∀ {n : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n}, t.meant M given_ free bound = t.meant M given_' free bound := by
  induction t with
  | sort level => intro same; intros; simp only [Term.meant]; rw [Level.meant_named same]
  | constant id levels =>
    intro same; intros; simp only [Term.meant]
    rw [List.map_congr_left fun level among => Level.meant_named fun name is => same name (List.mem_flatMap.mpr ⟨level, among, is⟩)]
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro same; intros; simp only [Term.meant]; rw [ih fun _ is => same _ (List.mem_append_left _ is), jh fun _ is => same _ (List.mem_append_right _ is)]
  | letIn _ _ _ ih jh kh => intro same; intros; simp only [Term.meant]; rw [ih fun _ is => same _ (List.mem_append_left _ (List.mem_append_left _ is)), jh fun _ is => same _ (List.mem_append_left _ (List.mem_append_right _ is)), kh fun _ is => same _ (List.mem_append_right _ is)]
  | projection _ _ _ ih => intro same; intros; simp only [Term.meant]; rw [ih same]
  | _ => intros; rfl
/-- With more binders between it and what is outside, it is read past them. -/
theorem Term.raised_meant {t : Term} {by_ : Nat} {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} : ∀ {n depth : Nat} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n},
    (t.raised by_ depth).meant M given_ free bound = t.meant M given_ free fun index => bound (if index < depth then index else index + by_) := by
  have inner {n depth : Nat} {bound : Nat → Expr ζ ℓ n} : (fun index => inward bound (if index < depth + 1 then index else index + by_)) = inward fun index => bound (if index < depth then index else index + by_) := by
    funext index; cases index with
    | zero => simp [inward]
    | succ index => by_cases low : index < depth <;> simp [low, inward, Nat.add_right_comm]
  induction t <;> intros <;> first | rfl | simp_all [Term.raised, Term.meant]

/-- Where a term is read as one thing, whatever it mentions is given alike. -/
theorem Term.meant_mentions {t : Term} {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} : ∀ {n depth : Nat} {free free' : Int → Expr ζ ℓ n} {bound bound' : Nat → Expr ζ ℓ n}, t.Mentions depth → t.meant M given_ free bound = t.meant M given_ free' bound' → bound depth = bound' depth := by
  have deep {n depth : Nat} {bound bound' : Nat → Expr ζ ℓ n} (same : inward bound (depth + 1) = inward bound' (depth + 1)) : bound depth = bound' depth := by
    have := congrArg (fun e : Expr ζ ℓ (n + 1) => e.inst .prop) same
    simpa [inward] using this
  induction t with
  | bound index => intro _ _ _ _ _ _ is same; cases is; exact same
  | lambda _ _ ih jh | pi _ _ ih jh => intro _ _ _ _ _ _ is same; simp only [Term.meant] at same; injection same with _ a b; exact is.elim (ih · a) fun is => deep (jh is b)
  | apply _ _ ih jh => intro _ _ _ _ _ _ is same; simp only [Term.meant] at same; injection same with _ a b; exact is.elim (ih · a) (jh · b)
  | letIn _ _ _ ih jh kh => intro _ _ _ _ _ _ is same; simp only [Term.meant] at same; injection same with _ a b c; exact is.elim (ih · a) fun is => is.elim (jh · b) fun is => deep (kh is c)
  | _ => intro _ _ _ _ _ _ is; exact is.elim

/-! ### Many binders -/

/-- A telescope of these types. -/
def tele (M : Meanings ζ) (given_ : String → Metalean.Level ℓ) (free : Int → Expr ζ ℓ n) (bound : Nat → Expr ζ ℓ n) (types : Nat → Term) (count : Nat) : Ctx ζ ℓ n (n + count) :=
  .ofEntries fun place : Fin count => (types place).meant M given_ (fun id => (free id).wkN place) (Links.deeper bound place)
variable {M : Meanings ζ} {given_ : String → Metalean.Level ℓ} {free : Int → Expr ζ ℓ n} {bound : Nat → Expr ζ ℓ n} {types : Nat → Term}
theorem gathered_read {function : Bool} : ∀ {count : Nat} {body : Term}, (Term.gathered function count types body).meant M given_ free bound =
    (if function then Ctx.lam else Ctx.pi) (body.meant M given_ (fun id => (free id).wkN count) (Links.deeper bound count)) (tele M given_ free bound types count) := by
  intro count
  induction count with
  | zero => intro; cases function <;> rfl
  | succ count ih =>
    intro body
    rw [Term.gathered, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ← Term.gathered, ih]
    cases function <;> rfl
theorem deeper_binder {count depth : Nat} (place : Fin count) : Links.deeper (Links.deeper bound count) depth (depth + (count - 1 - place)) = (.var (Fin.natAdd n place) : Expr ζ ℓ (n + count)).wkN depth := by
  rw [Links.deeper_past, Links.deeper_at]
/-- The binders are read as the variables they are. -/
theorem binders_read {free : Int → Expr ζ ℓ m} {bound : Nat → Expr ζ ℓ m} {count depth : Nat} : (binders count depth).map (·.meant M given_ free bound) = (List.range count).map fun place => bound (depth + (count - 1 - place)) := by
  rw [binders, List.map_map]; rfl
theorem apps_range {f : Expr ζ ℓ n} {count : Nat} {g : Nat → Expr ζ ℓ n} {xs : Fin count → Expr ζ ℓ n} (same : ∀ place : Fin count, g place = xs place) : f.appList ((List.range count).map g) = f.apps xs := by
  rw [Links.appList_range]; exact congrArg _ (funext same)
/-- A function as it is written is typed as such where what is in it is. -/
theorem lam_inverted {E : Env ζ} (sane : E ⊢ ok) {Γ : Ctx ζ ℓ 0 n} (good : E[Γ] ⊢ ok) {Δ : Ctx ζ ℓ n m} : ∀ {e T : Expr ζ ℓ m}, E[Γ] ⊢ Δ.lam e : Δ.pi T → E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ e : T := by
  induction Δ with
  | nil => exact fun typed => ⟨good, typed⟩
  | snoc Δ t ih =>
    intro e T typed
    obtain ⟨whole, inner⟩ := ih typed
    obtain ⟨_, _, body, same⟩ := Defeq.lam_inv inner
    obtain ⟨t_, T_⟩ := same.forallE_inj sane whole
    exact ⟨whole.snoc t_.left, T_.1.symm.conv body⟩
/-- A place after none is a place. -/
theorem none_before {count : Nat} (place : Fin (0 + count)) : ∃ other : Fin count, place = Fin.natAdd 0 other := ⟨place.cast (Nat.zero_add _), Fin.ext (Nat.zero_add _).symm⟩
theorem binders_long {count depth : Nat} : (binders count depth).length = count := by simp [binders]

/-! ### What such a type says -/

theorem deeper_instL {levels : Param ℓ → Metalean.Level ℓ'} {count : Nat} : (fun index => (Links.deeper bound count index){levels}) = Links.deeper (fun index => (bound index){levels}) count := by
  induction count with
  | zero => rfl
  | succ count ih => exact inward_instL.trans (congrArg inward ih)
theorem deeper_map {within : ζ ≤ ζ'} {count : Nat} : (fun index => (Links.deeper bound count index).map within) = Links.deeper (fun index => (bound index).map within) count := by
  induction count with
  | zero => rfl
  | succ count ih => exact inward_map.trans (congrArg inward ih)
namespace Pattern
variable {pattern : Pattern}
/-- The type in MetaLean. -/
def template (pattern : Pattern) : Template := ⟨pattern.names.length, 0 + pattern.params, pattern.cases.length, fun case => pattern.cases[case].fields, fun case => pattern.cases[case].holds, pattern.level.meant (own_level pattern.names), pattern.above⟩
/-- What is read within the parameters. -/
def inside (ζ : Sigs) (ℓ params : Nat) : Nat → Expr ζ ℓ (0 + params) := Links.deeper (fun _ => .prop) params
def text (pattern : Pattern) (M : Meanings ζ) : pattern.template.Text ζ where
  params := tele M (own_level pattern.names) (fun _ => .prop) (fun _ => .prop) pattern.param pattern.params
  field case place := (pattern.cases[case].field place).meant M (own_level pattern.names) (fun _ => (((.prop : Expr ζ _ 0).wkN pattern.params).wkN place)) (Links.deeper (inside ζ _ pattern.params) place)
  rank case place := (pattern.cases[case].rank place).meant (own_level pattern.names)
/-- What it says names only what keeps under other levels. -/
structure Spoken (pattern : Pattern) (M : Meanings ζ) : Prop extends pattern.Says where
  steady : ∃ among, M.Steady among ∧ pattern.Names among
theorem tele_instL {among : Int → Prop} {names : List String} {levels : List (Metalean.Level ℓ)} (long : levels.length = names.length) {M : Meanings ζ} (steady : M.Steady among) {free : Int → Expr ζ names.length n} {bound : Nat → Expr ζ names.length n} {types : Nat → Term} {count : Nat} (known : ∀ place, place < count → ∀ id, (types place).uses id → among id) :
    (tele M (own_level names) free bound types count){by_place names.length levels} = tele M (by_name names levels) (fun id => (free id){by_place names.length levels}) (fun index => (bound index){by_place names.length levels}) types count := by
  rw [tele, Ctx.ofEntries_instL]
  refine congrArg Ctx.ofEntries (funext fun place => ?_)
  rw [Term.meant_instL steady (known place place.isLt), deeper_instL]
  rw [show (fun name => (own_level names name){by_place names.length levels}) = by_name names levels from funext fun _ => own_level_is long]
  congr 1; funext id; exact Expr.wkN_instL ..
theorem params_at (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) : (pattern.text M).params{by_place pattern.template.levels levels} = tele M (by_name pattern.names levels) (fun _ => .prop) (fun _ => .prop) pattern.param pattern.params :=
  let ⟨_, steady, names⟩ := spoken.steady; (tele_instL long steady names.params).trans rfl
theorem field_at (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : Fin pattern.cases.length) (place : Fin pattern.cases[case].fields) {free : Int → Expr ζ ℓ (0 + pattern.params + place)} :
    ((pattern.text M).field case place){by_place pattern.template.levels levels} = (pattern.cases[case].field place).meant M (by_name pattern.names levels) free (Links.deeper (inside ζ ℓ pattern.params) place) := by
  obtain ⟨_, bare, _⟩ := spoken.fields _ (List.getElem_mem case.isLt) place place.isLt
  obtain ⟨_, steady, names⟩ := spoken.steady
  refine (Term.meant_instL steady (names.fields _ (List.getElem_mem case.isLt) place place.isLt)).trans ?_
  refine (congrArg (fun given_ => Term.meant M given_ _ _ _) (funext fun _ => own_level_is long)).trans ?_
  exact Term.meant_congr (by simp [bare]) fun index _ => (congrFun (deeper_instL (levels := by_place pattern.names.length levels)) index).trans (congrArg (fun bound => Links.deeper bound place index) deeper_instL)
/-- The fields read within so many binders more: what the parameters are given is found past these. -/
theorem field_moved (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : Fin pattern.cases.length) (place : Fin pattern.cases[case].fields) {ps : Subst ζ ℓ (0 + pattern.params) n} {by_ : Nat} {bound : Nat → Expr ζ ℓ n}
    (are : ∀ p : Fin pattern.params, bound (pattern.params - 1 - p + by_) = ps (Fin.natAdd 0 p)) {free : Int → Expr ζ ℓ (n + place)} {given_ : String → Metalean.Level ℓ} (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) :
    (((pattern.text M).field case place){by_place pattern.template.levels levels}).subst (ps.liftN place) = ((pattern.cases[case].field place).raised by_ place).meant M given_ free (Links.deeper bound place) := by
  obtain ⟨low, bare, owns⟩ := spoken.fields _ (List.getElem_mem case.isLt) place place.isLt
  rw [field_at (M := M) spoken long case place (free := fun _ => .prop), Term.meant_subst, Term.raised_meant]
  refine Eq.trans ?_ (Term.meant_levels fun name is => (named name (owns name is)).symm)
  refine Term.meant_congr (by simp [bare]) fun index below => ?_
  have reach : index < place.val + pattern.params := Nat.lt_of_lt_of_le below low
  by_cases inner : index < place.val
  · rw [ite_eq_left inner]
    obtain ⟨at_, rfl⟩ : ∃ at_ : Fin place.val, index = place.val - 1 - at_ := ⟨⟨place.val - 1 - index, by omega⟩, by simp only; omega⟩
    rw [Links.deeper_at, Links.deeper_at]; exact Subst.liftN_var _ _
  · rw [ite_eq_right inner]
    obtain ⟨outer, rfl⟩ : ∃ outer, index = place.val + outer := ⟨index - place.val, by omega⟩
    obtain ⟨p, rfl⟩ : ∃ p : Fin pattern.params, outer = pattern.params - 1 - p := ⟨⟨pattern.params - 1 - outer, by omega⟩, by simp only; omega⟩
    rw [Links.deeper_past, inside, Links.deeper_at, Nat.add_assoc place.val, Links.deeper_past, are, Expr.var_wkN]
    exact Subst.liftN_castAdd ..

/-! ### Its words -/

variable {η : Head ζ (.inductive pattern.template.sig)}
/-- The levels of the type as its recursor is given them, and the level it is taken apart into. -/
def inner_levels (pattern : Pattern) (levels : List (Metalean.Level ℓ)) : List (Metalean.Level ℓ) := pattern.names.map (by_name pattern.levels levels)
def inner_into (pattern : Pattern) (levels : List (Metalean.Level ℓ)) : Metalean.Level ℓ := pattern.into.meant (by_name pattern.levels levels)
/-- Its constants are read as MetaLean's type, cases and recursor, and as nothing where they are not given as many levels as they have. A field is taken of a value where the type has one case and no more than its fields. -/
structure Read (pattern : Pattern) (M : Meanings ζ) (η : Head ζ (.inductive pattern.template.sig)) : Prop where
  type : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant pattern.type levels = if levels.length = pattern.names.length then Template.type_word (pattern.text M) η (by_place _ levels) else untyped
  case_ : ∀ (place : Fin pattern.cases.length) {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant pattern.cases[place].id levels = if levels.length = pattern.names.length then Template.case_word (pattern.text M) η (by_place _ levels) place else untyped
  recursor : ∀ {ℓ : Nat} (levels : List (Metalean.Level ℓ)), M.constant pattern.recursor levels = if levels.length = pattern.levels.length then Template.recursor (pattern.text M) η (by_place _ (pattern.inner_levels levels)) (pattern.inner_into levels) else untyped
/-- Its fields are read as MetaLean's where it has one case that holds nothing above it, and each other as nothing. -/
structure Fielded (pattern : Pattern) (M : Meanings ζ) : Prop where
  type : pattern.above = false → ∀ shape, pattern.cases = [shape] → ∀ place, place < shape.fields → ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection pattern.type (place + 1) e = .proj place e
  hidden : pattern.above = true → ∀ field {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection pattern.type field e = untyped
  part : ∀ id ∈ pattern.ids, ∀ field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e
/-- The levels a constant of its own is read at. -/
def own_levels (pattern : Pattern) (given_ : String → Metalean.Level ℓ) : List (Metalean.Level ℓ) := (pattern.names.map Level.parameter).map (·.meant given_)
theorem own_levels_long {given_ : String → Metalean.Level ℓ} : (pattern.own_levels given_).length = pattern.names.length := by simp [own_levels]
theorem at_type_read (read : pattern.Read M η) {ps : Subst ζ ℓ (0 + pattern.params) n} {depth : Nat} (are : ∀ p : Fin pattern.params, bound (depth + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) :
    (pattern.at_type depth).meant M given_ free bound = Template.called (pattern.text M) η (by_place _ (pattern.own_levels given_)) ps := by
  rw [at_type, Links.applied_meant, word, Term.meant, read.type, ite_eq_left (by simp)]
  refine appList_fits (by simp [binders_long, template]) fun place => ?_
  obtain ⟨p, rfl⟩ := none_before place
  rw [binders_read, ← are]
  simp
theorem at_case_read (read : pattern.Read M η) (case : Fin pattern.cases.length) {xs : Subst ζ ℓ (0 + pattern.params + pattern.cases[case].fields) n} {held : List Term} {what : Expr ζ ℓ n} {depth depth' : Nat} (are : ∀ p : Fin pattern.params, bound (depth + (pattern.params - 1 - p)) = xs ((Fin.natAdd 0 p).castAdd _))
    (fields : ∀ f : Fin pattern.cases[case].fields, bound (depth' + (pattern.cases[case].fields - 1 - f)) = xs (f.natAdd _)) (held_ : held.map (·.meant M given_ free bound) = if pattern.cases[case].holds then [what] else []) :
    (pattern.at_case pattern.cases[case] depth depth' held).meant M given_ free bound = Template.cased (pattern.text M) η (by_place _ (pattern.own_levels given_)) case xs what := by
  rw [at_case, Links.applied_meant, word, Term.meant, read.case_, ite_eq_left (by simp), List.map_append, held_, appList_append, List.map_append]
  have both : ∀ f : Expr ζ ℓ n, f.appList ((binders pattern.params depth).map (·.meant M given_ free bound) ++ (binders pattern.cases[case].fields depth').map (·.meant M given_ free bound)) = f.apps xs := fun f => by
    refine appList_fits (by simp [binders_long]) fun place => ?_
    rw [binders_read, binders_read]
    induction place using Fin.addCases with
    | left place =>
      obtain ⟨p, rfl⟩ := none_before place
      rw [← are, List.getElem?_append_left (by simp)]; simp
    | right f => rw [← fields, List.getElem?_append_right (by simp)]; simp
  rw [both]
  change _ = if pattern.cases[case].holds = true then _ else _
  split <;> rfl
/-- What the parameters are given, and the fields, seen from within the fields. -/
theorem lifted_params {ps : Subst ζ ℓ (0 + pattern.params) n} {by_ count : Nat} (are : ∀ p : Fin pattern.params, bound (by_ + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (p : Fin pattern.params) :
    Links.deeper bound count (count + by_ + (pattern.params - 1 - p)) = ps.liftN count ((Fin.natAdd 0 p).castAdd count) := by
  rw [Nat.add_assoc, Links.deeper_past, are]; exact (Subst.liftN_castAdd ..).symm
theorem lifted_fields {ps : Subst ζ ℓ (0 + pattern.params) n} {count : Nat} (f : Fin count) : Links.deeper bound count (0 + (count - 1 - f)) = ps.liftN count (f.natAdd _) := by
  rw [Nat.zero_add, Links.deeper_at]; exact (Subst.liftN_var _ _).symm
/-- The fields of a case, read within so many binders more. -/
theorem at_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (case : Fin pattern.cases.length) {ps : Subst ζ ℓ (0 + pattern.params) n} {by_ : Nat} (are : ∀ p : Fin pattern.params, bound (by_ + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) :
    tele M given_ free bound (fun field => (pattern.cases[case].field field).raised by_ field) pattern.cases[case].fields = (pattern.text M).at case (by_place pattern.template.levels levels) ps := by
  refine Eq.trans ?_ (Template.Text.at_is (text := pattern.text M) (t := pattern.template) case).symm
  exact congrArg Ctx.ofEntries (funext fun place => (field_moved spoken long case place (fun p => (congrArg bound (Nat.add_comm _ _)).trans (are p)) named).symm)
/-- What shows it at a case for its fields. -/
theorem tells_read (read : pattern.Read M η) (case : Fin pattern.cases.length) {ps : Subst ζ ℓ (0 + pattern.params) n} {goal : Expr ζ ℓ n} {past : Nat} (are : ∀ p : Fin pattern.params, bound (past + 1 + (pattern.params - 1 - p)) = ps (Fin.natAdd 0 p)) (goal_ : bound past = goal) {free : Int → Expr ζ ℓ (n + pattern.cases[case].fields)} :
    (if pattern.cases[case].holds then Term.pi (pattern.at_type (pattern.cases[case].fields + (past + 1))) (.pi (.apply (.bound (pattern.cases[case].fields + past + 1)) (.bound 0)) (.apply (.bound (pattern.cases[case].fields + past + 2)) (pattern.at_case pattern.cases[case] (pattern.cases[case].fields + (past + 1) + 2) 2 [.bound 1])))
        else .apply (.bound (pattern.cases[case].fields + past)) (pattern.at_case pattern.cases[case] (pattern.cases[case].fields + (past + 1)) 0 [])).meant M given_ free (Links.deeper bound pattern.cases[case].fields) =
      Template.tells (pattern.text M) η (by_place _ (pattern.own_levels given_)) (goal.wkN _) case (ps.liftN _) := by
  have goal' : Links.deeper bound pattern.cases[case].fields (pattern.cases[case].fields + past) = goal.wkN _ := by rw [Links.deeper_past, goal_]
  have params := fun p => lifted_params (count := pattern.cases[case].fields) are p
  have fields := fun f : Fin pattern.cases[case].fields => lifted_fields (bound := bound) (ps := ps) f
  unfold Template.tells
  by_cases holds : pattern.cases[case].holds = true
  · rw [ite_eq_left holds, ite_eq_left (c := pattern.template.holds case = true) holds]
    refine congrArg₂ Expr.forallE (at_type_read read params) (congrArg₂ Expr.forallE ?_ (congrArg₂ Expr.app ?_ (at_case_read read case (fun p => ?_) (fun f => ?_) ?_)))
    · exact congrArg₂ Expr.app (congrArg Expr.wk goal') rfl
    · exact congrArg (fun e => Expr.wk (Expr.wk e)) goal'
    · rw [Nat.add_right_comm _ 2]; exact congrArg (fun e => Expr.wk (Expr.wk e)) (params p)
    · rw [Nat.add_comm 2]; exact congrArg (fun e => Expr.wk (Expr.wk e)) ((congrArg (Links.deeper bound _) (Nat.zero_add _).symm).trans (fields f))
    · rw [ite_eq_left holds]; exact congrArg (fun e => [e]) Chain.var_wk
  · rw [ite_eq_right holds, ite_eq_right (c := pattern.template.holds case = true) holds]
    exact congrArg₂ Expr.app goal' (at_case_read read case params fields (by rw [ite_eq_right holds]; rfl))
theorem at_type_wk {free' : Int → Expr ζ ℓ (n + 1)} {depth : Nat} {free : Int → Expr ζ ℓ (n + 1)} : (pattern.at_type (depth + 1)).meant M given_ free (inward bound) = (pattern.at_type depth).meant M given_ free' fun index => (bound index).wk := by
  rw [at_type, at_type, Links.applied_meant, Links.applied_meant, binders_read, binders_read]
  refine congrArg₂ Expr.appList rfl (List.map_congr_left fun place _ => ?_)
  rw [Nat.add_right_comm]; rfl
theorem header_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) : pattern.header.means M (by_name pattern.names levels) (fun _ => (.prop : Expr ζ ℓ 0)) = ((pattern.text M).params{by_place pattern.template.levels levels}).pi (.sort pattern.template.level{by_place pattern.template.levels levels}) := by
  rw [params_at (M := M) spoken long, Term.means, header, gathered_read]
  refine congrArg (fun l => Ctx.pi (.sort l) _) ?_
  refine Eq.symm ((Level.meant_given (level := pattern.level) (given_ := own_level pattern.names) (levels := by_place pattern.names.length levels)).trans ?_)
  exact congrArg (Level.meant · pattern.level) (funext fun _ => own_level_is long)
theorem own_levels_is {levels : List (Metalean.Level ℓ)} (distinct : pattern.names.Nodup) (long : levels.length = pattern.names.length) : pattern.own_levels (by_name pattern.names levels) = levels := names_read distinct long
theorem inside_is (p : Fin pattern.params) : inside ζ ℓ pattern.params (0 + (pattern.params - 1 - p)) = .var (Fin.natAdd 0 p) := (congrArg (inside ζ ℓ pattern.params) (Nat.zero_add _)).trans (Links.deeper_at p)
theorem var_lifted {count : Nat} : Subst.liftN (Expr.var : Subst ζ ℓ n n) count = Expr.var := Subst.liftN_id ..
theorem case_type_read (spoken : pattern.Spoken M) (read : pattern.Read M η) (distinct : pattern.names.Nodup) (case : Fin pattern.cases.length) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) :
    (pattern.case_type pattern.cases[case]).means M (by_name pattern.names levels) (fun _ => (.prop : Expr ζ ℓ 0)) = Template.case_type (pattern.text M) η (by_place pattern.template.levels levels) case := by
  have fields : tele M (by_name pattern.names levels) (fun _ => (.prop : Expr ζ ℓ 0).wkN pattern.params) (inside ζ ℓ pattern.params) pattern.cases[case].field pattern.cases[case].fields = ((pattern.text M).fields case _ (Nat.le_refl _)){by_place pattern.template.levels levels} := by
    refine Eq.trans ?_ (Template.Text.fields_is (text := pattern.text M) (t := pattern.template) case).symm
    exact congrArg Ctx.ofEntries (funext fun place => (field_at spoken long case place).symm)
  rw [Term.means, case_type, gathered_read, gathered_read]
  refine Eq.trans ?_ (Template.case_type_is (text := pattern.text M) (t := pattern.template) case).symm
  rw [params_at (M := M) spoken long]
  refine congrArg (fun body => Ctx.pi body _) (Eq.trans (congrArg (Ctx.pi _) fields) (congrArg (fun body => Ctx.pi body _) ?_))
  have type_ : ∀ {free : Int → Expr ζ ℓ _}, (pattern.at_type pattern.cases[case].fields).meant M (by_name pattern.names levels) free (Links.deeper (inside ζ ℓ pattern.params) pattern.cases[case].fields) = Template.called (pattern.text M) η (by_place pattern.template.levels levels) (Template.leading .var) := fun {_} => by
    refine (at_type_read read fun p => ?_).trans (congrArg (fun levels => Template.called (pattern.text M) η (by_place _ levels) _) (own_levels_is distinct long))
    have := lifted_params (count := pattern.cases[case].fields) (by_ := 0) (ps := (.var : Subst ζ ℓ _ _)) inside_is p
    rw [var_lifted] at this; exact this
  by_cases holds : pattern.cases[case].holds = true
  · rw [ite_eq_left holds, ite_eq_left (c := pattern.template.holds case = true) holds]
    refine congrArg₂ Expr.forallE type_ ?_
    refine Eq.trans ?_ (congrArg Expr.wk (type_ (free := fun _ => .prop)))
    refine Eq.trans ?_ (Term.meant_wk (n := 0 + pattern.params + pattern.cases[case].fields)).symm
    exact at_type_wk
  · rw [ite_eq_right holds, ite_eq_right (c := pattern.template.holds case = true) holds]; exact type_
/-- The level parameters of its recursor hold those of the type. -/
theorem names_levels {name : String} (is : name ∈ pattern.names) : name ∈ pattern.levels := by unfold Pattern.levels; split <;> simp [is]
theorem inner_named {levels : List (Metalean.Level ℓ)} : ∀ name ∈ pattern.names, by_name pattern.levels levels name = by_name pattern.names (pattern.inner_levels levels) name := fun name is => by
  have low := List.idxOf_lt_length_of_mem is
  rw [by_name.eq_1 pattern.names, inner_levels, List.getElem?_map, List.getElem?_eq_getElem low]; simp
theorem own_levels_inner {levels : List (Metalean.Level ℓ)} : pattern.own_levels (by_name pattern.levels levels) = pattern.inner_levels levels := by simp [own_levels, inner_levels, Level.meant]
theorem inner_long {levels : List (Metalean.Level ℓ)} : (pattern.inner_levels levels).length = pattern.names.length := by simp [inner_levels]
theorem params_read (spoken : pattern.Spoken M) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) {free : Int → Expr ζ ℓ 0} : tele M given_ free (fun _ => .prop) pattern.param pattern.params = (pattern.text M).params{by_place pattern.template.levels levels} := by
  rw [params_at (M := M) spoken long]
  refine congrArg Ctx.ofEntries (funext fun place => ?_)
  obtain ⟨_, bare, owns⟩ := spoken.params place place.isLt
  exact (Term.meant_levels fun name is => named name (owns name is)).trans (Term.meant_congr (by simp [bare]) fun _ _ => rfl)
/-- What stands before the first case: the parameters and what is to be shown. -/
def outer (ζ : Sigs) (ℓ params : Nat) : Nat → Expr ζ ℓ (0 + params + 1) := inward (inside ζ ℓ params)
theorem outer_is (p : Fin pattern.params) : outer ζ ℓ pattern.params (1 + (pattern.params - 1 - p)) = .var (Fin.natAdd 0 p).castSucc := by
  refine (congrArg (outer ζ ℓ pattern.params) (Nat.add_comm _ _)).trans ?_
  exact (congrArg Expr.wk ((congrArg (inside ζ ℓ pattern.params) (Nat.zero_add _).symm).trans (inside_is p))).trans Chain.var_wk
theorem minor_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (long : levels.length = pattern.names.length) (named : ∀ name ∈ pattern.names, given_ name = by_name pattern.names levels name) (own : pattern.own_levels given_ = levels) (place : Fin pattern.cases.length) {free : Int → Expr ζ ℓ _} :
    (pattern.minor place).meant M given_ free (Links.deeper (outer ζ ℓ pattern.params) place) = (Template.asked (pattern.text M) η (by_place pattern.template.levels levels) (fun p : Fin (0 + pattern.params) => .var p.castSucc) (.var (Fin.last _)) place).wkN place := by
  have found : pattern.cases[place.val]? = some pattern.cases[place] := List.getElem?_eq_getElem place.isLt
  have are : ∀ p : Fin pattern.params, Links.deeper (outer ζ ℓ pattern.params) place (place + 1 + (pattern.params - 1 - p)) = Subst.comp (fun p : Fin (0 + pattern.params) => .var p.castSucc) (Subst.wkN place.val) (Fin.natAdd 0 p) := fun p => by
    refine (congrArg (Links.deeper (outer ζ ℓ pattern.params) place) (Nat.add_assoc _ _ _)).trans (Links.deeper_past.trans ?_)
    exact (congrArg (Expr.wkN · place.val) (outer_is p)).trans (Expr.wkN_eq_subst _ _)
  have goal_ : Links.deeper (outer ζ ℓ pattern.params) place place = (Expr.var (Fin.last (0 + pattern.params))).subst (Subst.wkN place.val) := by
    exact Links.deeper_here.trans (Expr.wkN_eq_subst _ _)
  refine Eq.trans ?_ ((Expr.wkN_eq_subst _ _).trans (Template.asked_subst (t := pattern.template) (case := place) (σ := Subst.wkN place.val))).symm
  rw [minor, found]
  refine gathered_read.trans ((congrArg (Ctx.pi _) (at_read spoken long place are named)).trans (congrArg (fun body => Ctx.pi body _) ?_))
  refine (tells_read read place are goal_).trans ?_
  rw [own]; rfl
/-- A function of all it takes, or the type of one, is read as such in MetaLean. -/
theorem over_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} (function : Bool) (body : Term) : (pattern.over function body).means M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0)) =
    (if function then Ctx.lam else Ctx.pi) (body.meant M (by_name pattern.levels levels) (fun _ => (((.prop : Expr ζ ℓ 0).wkN pattern.params).wk).wkN pattern.cases.length) (Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length)) (Template.shared (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels)) := by
  have params := params_read (M := M) spoken inner_long (inner_named (levels := levels)) (free := fun _ => .prop)
  have motive_ : pattern.motive.meant M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0).wkN pattern.params) (inside ζ ℓ pattern.params) = .forallE (Template.called (pattern.text M) η (by_place _ (pattern.inner_levels levels)) .var) (.sort (pattern.inner_into levels)) := by
    refine congrArg₂ Expr.forallE ((at_type_read read inside_is).trans ?_) rfl
    rw [own_levels_inner]; rfl
  have minors : tele M (by_name pattern.levels levels) (fun _ => ((.prop : Expr ζ ℓ 0).wkN pattern.params).wk) (outer ζ ℓ pattern.params) pattern.minor pattern.cases.length = Ctx.ofTypes fun case => Template.asked (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (fun p : Fin pattern.template.params => .var p.castSucc) (.var (Fin.last pattern.template.params)) case :=
    congrArg Ctx.ofEntries (funext fun place => minor_read spoken read inner_long inner_named own_levels_inner place)
  rw [Term.means, over, gathered_read]
  cases function with
  | true =>
    refine Eq.trans ?_ (Tele.foldr_append Expr.lam _ _ _).symm
    refine (congrArg (Ctx.lam _) params).trans (congrArg (fun body => Ctx.lam body _) ?_)
    exact congrArg₂ Expr.lam motive_ (gathered_read.trans (congrArg (Ctx.lam _) minors))
  | false =>
    refine Eq.trans ?_ (Tele.foldr_append Expr.forallE _ _ _).symm
    refine (congrArg (Ctx.pi _) params).trans (congrArg (fun body => Ctx.pi body _) ?_)
    exact congrArg₂ Expr.forallE motive_ (gathered_read.trans (congrArg (Ctx.pi _) minors))
/-- The parameters, seen from within all the shared. -/
theorem shared_params (p : Fin pattern.params) : Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length (pattern.cases.length + 1 + (pattern.params - 1 - p)) = .var ((Fin.natAdd 0 p).castSucc.castAdd _) :=
  (congrArg (Links.deeper (outer ζ ℓ pattern.params) _) (Nat.add_assoc _ _ _)).trans (Links.deeper_past.trans ((congrArg (Expr.wkN · _) (outer_is p)).trans (Expr.var_wkN _ _)))
theorem recursor_type_read (spoken : pattern.Spoken M) (read : pattern.Read M η) {levels : List (Metalean.Level ℓ)} : pattern.recursor_type.means M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0)) = Template.recursor_type (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels) := by
  refine (over_read spoken read false _).trans (congrArg (fun body => Ctx.pi body _) ?_)
  have goal_ : Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length pattern.cases.length = Expr.var ((Fin.last (0 + pattern.params)).castAdd pattern.cases.length) := Links.deeper_here.trans (Expr.var_wkN _ _)
  refine congrArg₂ Expr.forallE ((at_type_read (ps := (Template.Shares.leads (t := pattern.template) .var)) read shared_params).trans ?_) (congrArg₂ Expr.app (congrArg Expr.wk goal_) rfl)
  rw [own_levels_inner]
/-- Each of the shared, seen from within them all. -/
theorem shares_is (v : Fin (0 + pattern.params + 1 + pattern.cases.length)) : Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length (pattern.shared - 1 - v) = .var v := by
  induction v using Fin.addCases with
  | right case => exact (congrArg (Links.deeper (outer ζ ℓ pattern.params) _) (by simp only [shared, Fin.val_natAdd]; omega)).trans (Links.deeper_at case)
  | left v =>
    induction v using Fin.lastCases with
    | last => exact (congrArg (Links.deeper (outer ζ ℓ pattern.params) _) (by simp only [shared, Fin.val_castAdd, Fin.val_last]; omega)).trans (Links.deeper_here.trans (Expr.var_wkN _ _))
    | cast v =>
      obtain ⟨p, rfl⟩ := none_before v
      exact (congrArg (Links.deeper (outer ζ ℓ pattern.params) _) (by simp only [shared, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]; omega)).trans (shared_params p)
theorem names_again {levels : List (Metalean.Level ℓ)} : pattern.inner_levels ((pattern.levels.map Level.parameter).map (·.meant (by_name pattern.levels levels))) = pattern.inner_levels levels ∧ pattern.inner_into ((pattern.levels.map Level.parameter).map (·.meant (by_name pattern.levels levels))) = pattern.inner_into levels := by
  refine ⟨List.map_congr_left fun name among => Links.names_again (names_levels among), ?_⟩
  cases anywhere : pattern.anywhere with
  | false => simp [inner_into, Pattern.into, anywhere, Level.meant]
  | true => simpa [inner_into, Pattern.into, anywhere, Level.meant] using Links.names_again (name := "motive level") (by simp [Pattern.levels, anywhere])
/-- What the recursor computes to at a case is read as MetaLean's. -/
theorem rule_read (spoken : pattern.Spoken M) (read : pattern.Read M η) (case : Fin pattern.cases.length) {levels : List (Metalean.Level ℓ)} : (pattern.rule case pattern.cases[case]).means M (by_name pattern.levels levels) (fun _ => (.prop : Expr ζ ℓ 0)) = Template.rule (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (pattern.inner_into levels) case := by
  refine (over_read spoken read true _).trans (Eq.trans ?_ (Tele.foldr_append Expr.lam _ _ _).symm)
  refine congrArg (fun body => Ctx.lam body _) ?_
  have params := shared_params (ζ := ζ) (ℓ := ℓ) (pattern := pattern)
  refine gathered_read.trans ((congrArg (Ctx.lam _) (at_read spoken inner_long case params inner_named)).trans (congrArg (fun body => Ctx.lam body _) ?_))
  have further : ∀ v : Fin (0 + pattern.params + 1 + pattern.cases.length), Links.deeper (Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length) pattern.cases[case].fields (pattern.cases[case].fields + (pattern.shared - 1 - v)) = .var (v.castAdd _) := fun v =>
    Links.deeper_past.trans ((congrArg (Expr.wkN · _) (shares_is v)).trans (Expr.var_wkN _ _))
  have minor_ : Links.deeper (Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length) pattern.cases[case].fields (pattern.cases[case].fields + (pattern.cases.length - 1 - case)) = .var ((case.natAdd (0 + pattern.params + 1)).castAdd _) :=
    (congrArg (Links.deeper _ _) (by simp only [shared, Fin.val_natAdd]; omega)).trans (further (case.natAdd _))
  have fields := fun f : Fin pattern.cases[case].fields => Links.deeper_at (bound := Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length) f
  have type_ : ∀ {free : Int → Expr ζ ℓ _}, (pattern.at_type (pattern.cases[case].fields + (pattern.cases.length + 1))).meant M (by_name pattern.levels levels) free (Links.deeper (Links.deeper (outer ζ ℓ pattern.params) pattern.cases.length) pattern.cases[case].fields) = Template.called (pattern.text M) η (by_place pattern.template.levels (pattern.inner_levels levels)) (Template.before (t := pattern.template) (count := pattern.cases[case].fields) .var).leads := fun {_} => by
    refine (at_type_read (ps := (Template.before (t := pattern.template) (count := pattern.cases[case].fields) .var).leads) read fun p => ?_).trans (by rw [own_levels_inner])
    exact (congrArg (Links.deeper _ _) (by simp only [shared, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]; omega)).trans (further ((Fin.natAdd 0 p).castSucc.castAdd _))
  by_cases holds : pattern.cases[case].holds = true
  · refine Eq.trans ?_ (ite_eq_left (c := pattern.template.holds case = true) holds).symm
    rw [ite_eq_left holds]
    refine congrArg₂ Expr.lam type_ (Eq.trans ?_ (ite_eq_left (c := pattern.template.holds case = true) holds).symm)
    refine congrArg₂ Expr.app (congrArg₂ Expr.app ?_ rfl) (congrArg₂ Expr.app ?_ rfl)
    · rw [Links.applied_meant, binders_read]
      refine (appList_fits (xs := fun f : Fin pattern.cases[case].fields => .var (f.natAdd _).castSucc) (by simp) fun f => ?_).trans ?_
      · simp only [List.getElem?_map, List.getElem?_range f.isLt, Option.map_some]
        exact congrArg some ((congrArg (inward _) (Nat.add_comm _ _)).trans ((congrArg Expr.wk (fields f)).trans Chain.var_wk))
      · refine congrArg₂ Expr.apps ((congrArg (inward _) (Nat.add_right_comm _ _ _)).trans (congrArg Expr.wk minor_)) (funext fun f => ?_)
        exact Chain.var_wk.symm.trans (congrArg Expr.wk (Template.joined_field (t := pattern.template) (case := case) (all := Template.before .var) (fds := Template.fields_of (t := pattern.template) case .var) f).symm)
    · rw [Links.applied_meant, binders_read, Term.meant, read.recursor, ite_eq_left (by simp), names_again.1, names_again.2]
      refine appList_fits (by simp only [List.length_map, List.length_range, shared, template]; omega) fun v => ?_
      have low : v.val < pattern.shared := Nat.lt_of_lt_of_eq v.isLt (by simp only [shared, template]; omega)
      simp only [List.getElem?_map, List.getElem?_range low, Option.map_some]
      exact congrArg some ((congrArg (inward _) (Nat.add_right_comm _ _ _)).trans (congrArg Expr.wk (further v)))
  · refine Eq.trans ?_ (ite_eq_right (c := pattern.template.holds case = true) holds).symm
    rw [ite_eq_right holds, Links.applied_meant, binders_read]
    refine Eq.trans ?_ (ite_eq_right (c := pattern.template.holds case = true) holds).symm
    refine (appList_fits (xs := fun f : Fin pattern.cases[case].fields => .var (f.natAdd _)) (by simp) fun f => ?_).trans ?_
    · simp only [List.getElem?_map, List.getElem?_range f.isLt, Option.map_some]
      exact congrArg some ((congrArg (Links.deeper _ _) (Nat.zero_add _)).trans (fields f))
    · refine congrArg₂ Expr.apps minor_ (funext fun f => ?_)
      exact (Template.joined_field (t := pattern.template) (case := case) (all := Template.before .var) (fds := Template.fields_of (t := pattern.template) case .var) f).symm
end Pattern
end Language.Kernel
