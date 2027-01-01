/- A block made plain is the block as it is written, once each type added for a container is that container again: by the rules alone, each case of it is equal to the case written, and each case of an added type to the container's own at the arguments. -/
import history
import plain_closed
import licensed_recursors
namespace Language.Kernel
variable {world : World} {nesting : Nesting} {h : Hypotheses}

/-! ### What stands for the types added -/

/-- What each variable of an added type stands for: its container as a function of the block's parameters. -/
def Nesting.containers (nesting : Nesting) : List (Int × Term) := nesting.added.map fun one => (one.1, Term.over true nesting.parameters one.2)
/-- The variables of the block's parameters. -/
def Nesting.given (nesting : Nesting) : List Term := nesting.parameters.map fun one => .free one.1
/-- A case's type at the block's parameters. -/
def Nesting.opened (nesting : Nesting) (term : Term) : Term := (term.under nesting.parameters.length).placed nesting.given 0
/-- The variables of its types and its parameters are told apart; its parameters and its containers are whole terms, which name the block's own types and its parameters alone. -/
structure Nesting.Neat (nesting : Nesting) : Prop where
  apart : ∀ key ∈ nesting.added.map (·.1), key ∉ nesting.parameters.map (·.1)
  parameters : ∀ one ∈ nesting.parameters, one.2.loose = 0
  containers : ∀ one ∈ nesting.added, one.2.loose = 0 ∧ (∀ key ∈ one.2.frees, key ∈ nesting.scope) ∧ nesting.Raw one.2

/-- The term has no terms in it. -/
def Term.Partless : Term → Prop
  | .apply .. | .lambda .. | .pi .. | .letIn .. | .projection .. => False
  | _ => True
/-- A term with types of the block for containers, and the one with those containers: wherever the variable of such a type stands at the block's parameters, its container. -/
inductive Nesting.Restores (nesting : Nesting) : Term → Term → Prop
  | partless {term : Term} : term.Partless → Nesting.Restores nesting term term
  | container {key : Int} {container : Term} : (key, container) ∈ nesting.added → Nesting.Restores nesting ((Term.free key).applied nesting.given) container
  | apply {a b a' b' : Term} : Nesting.Restores nesting a a' → Nesting.Restores nesting b b' → Nesting.Restores nesting (.apply a b) (.apply a' b')
  | projection {of of' : Term} (owner field : Int) : Nesting.Restores nesting of of' → Nesting.Restores nesting (.projection owner field of) (.projection owner field of')
  | lambda {domain domain' body body' : Term} : Nesting.Restores nesting domain domain' → Nesting.Restores nesting body body' → Nesting.Restores nesting (.lambda domain body) (.lambda domain' body')
  | pi {domain domain' body body' : Term} : Nesting.Restores nesting domain domain' → Nesting.Restores nesting body body' → Nesting.Restores nesting (.pi domain body) (.pi domain' body')
  | letIn {type type' value value' body body' : Term} : Nesting.Restores nesting type type' → Nesting.Restores nesting value value' → Nesting.Restores nesting body body' → Nesting.Restores nesting (.letIn type value body) (.letIn type' value' body')

/-! ### What is made plain restores -/

theorem Nesting.Restores.same : ∀ term : Term, nesting.Restores term term
  | .apply a b => .apply (.same a) (.same b)
  | .lambda a b => .lambda (.same a) (.same b)
  | .pi a b => .pi (.same a) (.same b)
  | .letIn a b c => .letIn (.same a) (.same b) (.same c)
  | .projection owner field of => .projection owner field (.same of)
  | .bound _ | .free _ | .sort _ | .constant .. | .numeral _ | .large _ | .quoted _ => .partless trivial

theorem Term.enclosed_apart {key : Int} {term : Term} : ∀ {depth : Nat}, key ∉ term.frees → term.enclosed key false depth = term := by
  induction term with
  | free held => intro depth no; simp only [Term.frees, List.mem_singleton] at no; simp [Term.enclosed, Ne.symm no]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth no; simp only [Term.frees, List.mem_append, not_or] at no; simp only [Term.enclosed]; rw [ih no.1, jh no.2]
  | letIn _ _ _ ih jh kh => intro depth no; simp only [Term.frees, List.mem_append, not_or] at no; simp only [Term.enclosed]; rw [ih no.1.1, jh no.1.2, kh no.2]
  | projection _ _ _ ih => intro depth no; simp only [Term.enclosed]; rw [ih no]
  | _ => intros; simp [Term.enclosed]
/-- The variable of a type at the parameters is no function type. -/
theorem Nesting.given_ends {key : Int} {domain body : Term} : ∀ given : List Term, Term.pi domain body ≠ (Term.free key).applied given := by
  intro given is
  have := congrArg Term.head is
  rw [Term.head_applied] at this; cases this
/-- The variable of a type names itself and the parameters. -/
theorem Nesting.given_frees {id : Int} {key : Int} (at_ : id ∈ ((Term.free key).applied nesting.given).frees) : id = key ∨ id ∈ nesting.parameters.map (·.1) := by
  rcases frees_applied.mp at_ with is | ⟨value, among, is⟩
  · exact .inl (List.mem_singleton.mp is)
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
    obtain rfl := List.mem_singleton.mp is
    exact .inr (List.mem_map_of_mem (f := (·.1)) inside)
theorem Nesting.Restores.enclosed (neat : nesting.Neat) {key : Int} (outside : key ∉ nesting.scope) {term made : Term} (restores : nesting.Restores term made) : ∀ {depth : Nat}, nesting.Restores (term.enclosed key false depth) (made.enclosed key false depth) := by
  induction restores with
  | partless => exact .same _
  | container among =>
    intro depth
    rw [Term.enclosed_apart fun at_ => outside ?_, Term.enclosed_apart fun at_ => outside ((neat.containers _ among).2.1 _ at_)]
    · exact .container among
    · rcases Nesting.given_frees at_ with rfl | is
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) among))
      · exact List.mem_append_left _ is
  | apply _ _ ih jh => exact .apply ih jh
  | projection owner field _ ih => exact .projection owner field ih
  | lambda _ _ ih jh => exact .lambda ih jh
  | pi _ _ ih jh => exact .pi ih jh
  | letIn _ _ _ ih jh kh => exact .letIn ih jh kh
theorem Nesting.Restores.applied {term made : Term} (restores : nesting.Restores term made) (rest : List Term) : nesting.Restores (term.applied rest) (made.applied rest) := by
  induction rest generalizing term made with
  | nil => exact restores
  | cons one rest ih => exact ih (.apply restores (.same one))
/-- A term made plain gives the term back, its added types put for their containers. -/
theorem Unnests.restores (neat : nesting.Neat) {term made : Term} (unnests : Unnests nesting h term made) : term.loose = 0 → nesting.Restores made term := by
  induction unnests with
  | same => exact fun _ => .same _
  | container rest among => intro _; rw [Term.applied_append]; exact (Nesting.Restores.container among).applied rest
  | apply _ _ ih jh => intro whole; simp only [Term.loose] at whole; exact .apply (ih (by omega)) (jh (by omega))
  | projection owner field _ ih => intro whole; exact .projection owner field (ih whole)
  | lambda key _ _ _ apart outside ih jh =>
    intro whole; simp only [Term.loose] at whole
    have := (jh (read_closed (by omega))).enclosed neat outside (depth := 0)
    rw [read_enclosed apart (by omega)] at this
    exact .lambda (ih (by omega)) this
  | pi key _ _ _ apart outside ih jh =>
    intro whole; simp only [Term.loose] at whole
    have := (jh (read_closed (by omega))).enclosed neat outside (depth := 0)
    rw [read_enclosed apart (by omega)] at this
    exact .pi (ih (by omega)) this
  | letIn key _ _ _ _ apart outside ih jh kh =>
    intro whole; simp only [Term.loose] at whole
    have := (kh (read_closed (by omega))).enclosed neat outside (depth := 0)
    rw [read_enclosed apart (by omega)] at this
    exact .letIn (ih (by omega)) (jh (by omega)) this

/-- The two have the same binders missing. -/
theorem Nesting.Restores.loose (neat : nesting.Neat) {term made : Term} (restores : nesting.Restores term made) : term.loose = made.loose := by
  induction restores with
  | partless => rfl
  | container among => exact (Nat.le_zero.mp (applied_loose (Nat.le_refl _) fun value among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact Nat.le_refl _)).trans (neat.containers _ among).1.symm
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => simp only [Term.loose]; rw [ih, jh]
  | letIn _ _ _ ih jh kh => simp only [Term.loose]; rw [ih, jh, kh]
  | projection _ _ _ ih => exact ih

/-- It names what the other names, and the block's variables. -/
theorem Nesting.Restores.inside {some_ : Int → Prop} (scope : ∀ id ∈ nesting.scope, some_ id) {term made : Term} (restores : nesting.Restores term made) : Inside some_ made → Inside some_ term := by
  induction restores with
  | partless => exact id
  | container among =>
    exact fun _ id at_ => (Nesting.given_frees at_).elim (fun is => scope id (is ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) among)))) fun is => scope id (List.mem_append_left _ is)
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun inside id at_ => (List.mem_append.mp at_).elim (ih (Language.Kernel.parts inside).1 id) (jh (Language.Kernel.parts inside).2 id)
  | letIn _ _ _ ih jh kh => exact fun inside id at_ => (List.mem_append.mp at_).elim (fun at_ => (List.mem_append.mp at_).elim (ih (parts3 inside).1 id) (jh (parts3 inside).2.1 id)) (kh (parts3 inside).2.2 id)
  | projection _ _ _ ih => exact ih
/-- A function type is one for the other too. -/
theorem Nesting.Restores.of_pi {domain body made : Term} (restores : nesting.Restores (.pi domain body) made) : ∃ domain' body', made = .pi domain' body' ∧ nesting.Restores domain domain' ∧ nesting.Restores body body' := by
  generalize is : Term.pi domain body = term at restores
  cases restores with
  | partless none_ => subst is; exact none_.elim
  | container => exact absurd is (Nesting.given_ends _)
  | pi one other => cases is; exact ⟨_, _, rfl, one, other⟩
  | _ => cases is

/-! ### A container's function at the parameters -/

theorem Term.enclosed_keeps {key id : Int} (apart : id ≠ key) {term : Term} : ∀ {depth : Nat}, id ∈ term.frees → id ∈ (term.enclosed key false depth).frees := by
  induction term with
  | free held => intro depth at_; simp only [Term.frees, List.mem_singleton] at at_; subst at_; simp [Term.enclosed, apart, Term.frees]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth at_; simp only [Term.enclosed, Term.frees, List.mem_append] at at_ ⊢; exact at_.imp ih jh
  | letIn _ _ _ ih jh kh => intro depth at_; simp only [Term.enclosed, Term.frees, List.mem_append] at at_ ⊢; exact at_.imp (·.imp ih jh) kh
  | projection _ _ _ ih => exact fun at_ => ih at_
  | _ => exact fun at_ => by cases at_

theorem Term.replaced_apart {key : Int} {value term : Term} (no : key ∉ term.frees) : Term.replaced key value term = term := by
  induction term with
  | free held => simp only [Term.frees, List.mem_singleton] at no; simp [Term.replaced, Ne.symm no]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => simp only [Term.frees, List.mem_append, not_or] at no; simp only [Term.replaced]; rw [ih no.1, jh no.2]
  | letIn _ _ _ ih jh kh => simp only [Term.frees, List.mem_append, not_or] at no; simp only [Term.replaced]; rw [ih no.1.1, jh no.1.2, kh no.2]
  | projection _ _ _ ih => simp only [Term.replaced]; rw [ih no]
  | _ => rfl
theorem Inside.replaced {some_ : Int → Prop} {key : Int} {value : Term} {term : Term} (inside : Inside some_ term) (value_ : Inside some_ value) : Inside some_ (Term.replaced key value term) := by
  induction term with
  | free held => by_cases same : held = key <;> simp only [Term.replaced, same, ↓reduceIte] <;> first | exact value_ | exact inside
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun id at_ => (List.mem_append.mp at_).elim (ih (Language.Kernel.parts inside).1 id) (jh (Language.Kernel.parts inside).2 id)
  | letIn _ _ _ ih jh kh => exact fun id at_ => (List.mem_append.mp at_).elim (fun at_ => (List.mem_append.mp at_).elim (ih (parts3 inside).1 id) (jh (parts3 inside).2.1 id)) (kh (parts3 inside).2.2 id)
  | projection _ _ _ ih => exact ih inside
  | _ => exact inside
theorem Term.replaced_self {key : Int} {term : Term} : Term.replaced key (.free key) term = term := by
  induction term with
  | free held => by_cases same : held = key <;> simp [Term.replaced, same]
  | _ => simp_all [Term.replaced]
theorem Term.instead_apart {standing : List (Int × Term)} {term : Term} (no : ∀ one ∈ standing, one.1 ∉ term.frees) : term.instead standing = term := by
  induction standing with
  | nil => rfl
  | cons one rest ih => rw [Term.instead, List.foldl_cons, Term.replaced_apart (no one List.mem_cons_self)]; exact ih fun other among => no other (List.mem_cons_of_mem _ among)
theorem Term.over_loose {function : Bool} {body : Term} (whole : body.loose = 0) : ∀ {entered : List (Int × Term)}, (∀ one ∈ entered, one.2.loose = 0) → (Term.over function entered body).loose = 0
  | [], _ => whole
  | (key, domain) :: rest, all => by
    have inner := Term.over_loose (function := function) whole fun one among => all one (List.mem_cons_of_mem _ among)
    have := Term.enclosed_loose (key := key) (depth := 0) (Nat.le_of_eq inner)
    have := all _ List.mem_cons_self
    cases function <;> simp only [Term.over, Bool.false_eq_true, ↓reduceIte, Term.loose] <;> simp_all <;> omega
/-- What a function of these variables names beside them it names still. -/
theorem Term.over_keeps {function : Bool} {body : Term} {id : Int} : ∀ {entered : List (Int × Term)}, id ∉ entered.map (·.1) → id ∈ body.frees → id ∈ (Term.over function entered body).frees
  | [], _, at_ => at_
  | (key, domain) :: rest, no, at_ => by
    obtain ⟨apart, no⟩ := not_or.mp fun is => no (List.mem_cons.mpr is)
    have := Term.enclosed_keeps (key := key) apart (depth := 0) (Term.over_keeps (function := function) no at_)
    cases function <;> exact List.mem_append_right _ this
/-- A function of these variables, given them, is what it is a function of. -/
theorem Becomes.given_back {body : Term} (whole : body.loose = 0) : ∀ {entered : List (Int × Term)}, (∀ one ∈ entered, one.2.loose = 0) → Becomes world h ((Term.over true entered body).applied (entered.map fun one => .free one.1)) body
  | [], _ => .here _
  | (key, domain) :: rest, all => by
    have rest_ := fun one among => all one (List.mem_cons_of_mem _ among)
    have step : Becomes world h (.apply (Term.over true ((key, domain) :: rest) body) (.free key)) (Term.over true rest body) := by
      have := Becomes.beta (world := world) (hypotheses := h) (domain := domain) (body := (Term.over true rest body).enclosed key false 0) (argument := .free key)
      rwa [Term.replaced_so _ 0 (Nat.le_of_eq (Term.over_loose whole rest_)), Term.replaced_self] at this
    refine .past (fun id at_ => .named ?_) step.applied (Becomes.given_back whole rest_)
    rcases frees_applied.mp at_ with is | ⟨value, among, is⟩
    · by_cases same : id = key
      · exact frees_applied.mpr (.inr ⟨.free key, List.mem_cons_self, List.mem_singleton.mpr same⟩)
      · exact frees_applied.mpr (.inl (List.mem_append_right domain.frees (Term.enclosed_keeps same is)))
    · exact frees_applied.mpr (.inr ⟨value, List.mem_cons_of_mem _ among, is⟩)

/-! ### What restores is equal by the rules -/

theorem Term.instead_apply {standing : List (Int × Term)} {a b : Term} : (Term.apply a b).instead standing = .apply (a.instead standing) (b.instead standing) := by
  induction standing generalizing a b with
  | nil => rfl
  | cons one rest ih => exact ih
theorem Term.instead_applied {standing : List (Int × Term)} {function : Term} {rest : List Term} : (function.applied rest).instead standing = (function.instead standing).applied (rest.map (·.instead standing)) := by
  induction rest generalizing function with
  | nil => rfl
  | cons one rest ih => exact ih.trans (congrArg (Term.applied · _) Term.instead_apply)
theorem Term.instead_lambda {standing : List (Int × Term)} {a b : Term} : (Term.lambda a b).instead standing = .lambda (a.instead standing) (b.instead standing) := by
  induction standing generalizing a b with
  | nil => rfl
  | cons one rest ih => exact ih
theorem Term.instead_pi {standing : List (Int × Term)} {a b : Term} : (Term.pi a b).instead standing = .pi (a.instead standing) (b.instead standing) := by
  induction standing generalizing a b with
  | nil => rfl
  | cons one rest ih => exact ih
theorem Term.instead_letIn {standing : List (Int × Term)} {a b c : Term} : (Term.letIn a b c).instead standing = .letIn (a.instead standing) (b.instead standing) (c.instead standing) := by
  induction standing generalizing a b c with
  | nil => rfl
  | cons one rest ih => exact ih
theorem Term.instead_projection {standing : List (Int × Term)} {a : Term} {owner field : Int} : (Term.projection owner field a).instead standing = .projection owner field (a.instead standing) := by
  induction standing generalizing a with
  | nil => rfl
  | cons one rest ih => exact ih
/-- A variable is what stands for it, where nothing that stands for one names another of them. -/
theorem Term.instead_free {standing : List (Int × Term)} {key : Int} {value : Term} (among : (key, value) ∈ standing) (apart : (standing.map (·.1)).Nodup) (bare : ∀ one ∈ standing, ∀ other ∈ standing, other.1 ∉ one.2.frees) : (Term.free key).instead standing = value := by
  induction standing with
  | nil => cases among
  | cons one rest ih =>
    obtain ⟨new, apart⟩ := List.nodup_cons.mp apart
    have rest_ := fun one (among : one ∈ rest) other (among' : other ∈ rest) => bare one (List.mem_cons_of_mem _ among) other (List.mem_cons_of_mem _ among')
    rcases List.mem_cons.mp among with rfl | among
    · rw [Term.instead, List.foldl_cons]
      simp only [Term.replaced, ↓reduceIte]
      exact Term.instead_apart fun other among' => bare _ List.mem_cons_self other (List.mem_cons_of_mem _ among')
    · have : key ≠ one.1 := fun same => new (List.mem_map.mpr ⟨_, among, same⟩)
      rw [Term.instead, List.foldl_cons]
      simp only [Term.replaced, this, ↓reduceIte]
      exact ih among apart rest_

/-- These variables have types, which name these alone. -/
structure Scoped (h : Hypotheses) (keys : List Int) : Prop where
  closed : Closed h (· ∈ keys)
  known : ∀ id ∈ keys, ∃ type, h id = some type
theorem Scoped.with {keys : List Int} (listed : Scoped h keys) {key : Int} {domain : Term} (inside : Inside (· ∈ keys) domain) : Scoped (h.with key domain) (key :: keys) where
  closed := by
    have := listed.closed.more (key := key) inside
    rwa [show or_this (· ∈ keys) key = (· ∈ key :: keys) from funext fun id => propext List.mem_cons.symm] at this
  known := fun id among => by
    by_cases same : id = key
    · exact ⟨domain, by simp [Hypotheses.with, same]⟩
    · obtain ⟨type, is⟩ := listed.known id ((List.mem_cons.mp among).resolve_left same)
      exact ⟨type, by simp [Hypotheses.with, same, is]⟩
/-- A variable that is none of them is new for what names them alone. -/
theorem Scoped.fresh {keys : List Int} (listed : Scoped h keys) {key : Int} (new : key ∉ keys) {domain : Term} {terms : List Term} (all : ∀ term ∈ domain :: terms, Inside (· ∈ keys) term) : Fresh h key domain terms where
  apart := fun term among id reached =>
    have inside := (reached.stays listed.closed (all term among)).1
    ⟨fun same => new (same ▸ inside), listed.known id inside⟩

/-- Its parameters and the added types' variables are told apart each from the others too. -/
structure Nesting.Standing (nesting : Nesting) : Prop extends nesting.Neat where
  single : (nesting.added.map (·.1)).Nodup
  types : ∀ one ∈ nesting.parameters, Inside (· ∈ nesting.scope) one.2 ∧ nesting.Raw one.2
theorem Nesting.Standing.raw_apart (standing : nesting.Standing) {term : Term} (raw : nesting.Raw term) : ∀ one ∈ nesting.containers, one.1 ∉ term.frees := fun one among at_ => by
  obtain ⟨other, inside, rfl⟩ := List.mem_map.mp among
  have := List.mem_map_of_mem (f := (·.1)) inside
  exact standing.apart _ this (raw _ at_ this)
/-- What stands for an added type names no such variable. -/
theorem Nesting.Standing.containers_bare (standing : nesting.Standing) : ∀ one ∈ nesting.containers, ∀ other ∈ nesting.containers, other.1 ∉ one.2.frees := fun one among other among' at_ => by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  rcases frees_over at_ with is | ⟨parameter, within, is⟩
  · exact standing.raw_apart (standing.containers one inside).2.2 other among' is
  · exact standing.raw_apart (standing.types parameter within).2 other among' is
/-- With the containers put back a term names what it named, and the block's own variables. -/
theorem Nesting.Standing.put_inside (standing : nesting.Standing) {some_ : Int → Prop} (scope : ∀ id ∈ nesting.scope, some_ id) {term : Term} (inside : Inside some_ term) : Inside some_ (term.instead nesting.containers) := by
  have each : ∀ one ∈ nesting.containers, Inside some_ one.2 := fun one among id at_ => by
    obtain ⟨other, within, rfl⟩ := List.mem_map.mp among
    rcases frees_over at_ with is | ⟨parameter, within', is⟩
    · exact scope id ((standing.containers _ within).2.1 id is)
    · exact scope id ((standing.types _ within').1 id is)
  revert each inside term
  generalize nesting.containers = containers
  induction containers with
  | nil => exact fun inside _ => inside
  | cons one rest ih =>
    intro term inside each
    exact ih (term := Term.replaced one.1 one.2 term) (inside.replaced (each one List.mem_cons_self)) fun other among => each other (List.mem_cons_of_mem _ among)
/-- An added type's variable at the parameters, its container put for it, computes to the container. -/
theorem Nesting.Standing.container (standing : nesting.Standing) {key : Int} {container : Term} (among : (key, container) ∈ nesting.added) {h' : Hypotheses} : ((Term.free key).applied nesting.given).instead nesting.containers = (Term.over true nesting.parameters container).applied nesting.given ∧
    Becomes world h' ((Term.over true nesting.parameters container).applied nesting.given) container := by
  refine ⟨?_, .given_back (standing.toNeat.containers _ among).1 standing.parameters⟩
  have put : (key, Term.over true nesting.parameters container) ∈ nesting.containers := List.mem_map.mpr ⟨_, among, rfl⟩
  rw [Term.instead_applied, Term.instead_free put (by rw [Nesting.containers, List.map_map]; exact standing.single) standing.containers_bare]
  refine congrArg _ ((List.map_congr_left fun value within => ?_).trans (List.map_id _))
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp within
  refine Term.instead_apart fun other among' at_ => ?_
  obtain ⟨added, inside', rfl⟩ := List.mem_map.mp among'
  exact standing.apart _ (List.mem_map_of_mem (f := (·.1)) inside') (List.mem_map.mpr ⟨one, inside, (List.mem_singleton.mp at_).symm⟩)
/-- Two terms without binders of their own, equal by the rules whatever variables have types beside. -/
structure Matching (world : World) (one other : Term) : Prop where
  whole : one.loose = 0
  whole' : other.loose = 0
  equal {h : Hypotheses} {keys : List Int} : Scoped h keys → Inside (· ∈ keys) one → Inside (· ∈ keys) other → Equal world h one other
/-- So two rows of such terms, place by place. -/
def AllMatching (world : World) (pairs : List (Term × Term)) : Prop := ∀ pair ∈ pairs, Matching world pair.1 pair.2
theorem AllMatching.next {pairs : List (Term × Term)} (matching : AllMatching world pairs) {one other : Term} (fits : Matching world one other) : AllMatching world (pairs ++ [(one, other)]) := fun pair among => (List.mem_append.mp among).elim (matching pair) fun is => by cases List.mem_singleton.mp is; exact fits
theorem AllMatching.read {pairs : List (Term × Term)} (matching : AllMatching world pairs) {one other : Term} (left right : Term) : (left.placed (pairs.map (·.1)) 1).placed [one] 0 = left.placed ((pairs ++ [(one, other)]).map (·.1)) 0 ∧ (right.placed (pairs.map (·.2)) 1).placed [other] 0 = right.placed ((pairs ++ [(one, other)]).map (·.2)) 0 := by
  rw [List.map_append, List.map_append]
  exact ⟨placed_both (other := [one]) (fun value among => by obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp among; exact (matching pair inside).whole) left (depth := 0),
    placed_both (other := [other]) (fun value among => by obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp among; exact (matching pair inside).whole') right (depth := 0)⟩
theorem zeta_frees {type value body : Term} {id : Int} (at_ : id ∈ (body.placed [value] 0).frees) : id ∈ (Term.letIn type value body).frees := by
  rcases Term.frees_placed at_ with is | is
  · exact List.mem_append_right _ is
  · exact List.mem_append_left _ (List.mem_append_right _ is)
/-- A term made plain, its containers put back, and the term match, whatever such terms are given for the binders around them. -/
theorem Nesting.Restores.matching (standing : nesting.Standing) {term made : Term} (restores : nesting.Restores term made) : nesting.Raw made → ∀ {pairs : List (Term × Term)}, AllMatching world pairs → (term.instead nesting.containers).loose ≤ pairs.length → made.loose ≤ pairs.length →
    Matching world ((term.instead nesting.containers).placed (pairs.map (·.1)) 0) (made.placed (pairs.map (·.2)) 0) := by
  have wholes {pairs : List (Term × Term)} (matching : AllMatching world pairs) {left right : Term} (low : left.loose ≤ pairs.length) (low' : right.loose ≤ pairs.length) : (left.placed (pairs.map (·.1)) 0).loose = 0 ∧ (right.placed (pairs.map (·.2)) 0).loose = 0 :=
    ⟨Nat.le_zero.mp (Term.placed_loose (fun value among => by obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp among; exact (matching pair inside).whole) (by simpa using low)),
      Nat.le_zero.mp (Term.placed_loose (fun value among => by obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp among; exact (matching pair inside).whole') (by simpa using low'))⟩
  have variable_ (key : Int) : Matching world (.free key) (.free key) := ⟨rfl, rfl, fun _ _ _ => .here _⟩
  have under {keys : List Int} {key : Int} {term : Term} (inside : Inside (· ∈ keys) term) : Inside (· ∈ key :: keys) (term.read key) := fun id at_ => List.mem_cons.mpr (inside.read (key := key) id at_)
  induction restores with
  | @partless term none_ =>
    intro raw pairs matching low low'
    rw [Term.instead_apart (standing.raw_apart raw)] at low ⊢
    cases term with
    | bound index =>
      simp only [Term.loose] at low
      have at_ : pairs.length - 1 - index < pairs.length := by omega
      have is := matching _ (List.getElem_mem at_)
      simpa [Term.placed, show index < pairs.length by omega, at_] using is
    | apply | lambda | pi | letIn | projection => exact none_.elim
    | _ => exact ⟨rfl, rfl, fun _ _ _ => .here _⟩
  | @container key container among =>
    intro raw pairs matching low low'
    have is := (standing.container (world := world) among (h' := .none)).1
    have becomes := fun h' => (standing.container (world := world) among (h' := h')).2
    have whole : container.loose = 0 := (standing.toNeat.containers _ among).1
    have whole' : ((Term.over true nesting.parameters container).applied nesting.given).loose = 0 :=
      Nat.le_zero.mp (applied_loose (Nat.le_of_eq (Term.over_loose whole standing.parameters)) fun value among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact Nat.le_refl _)
    rw [is, Term.placed_none (by omega), Term.placed_none (by omega)]
    refine ⟨whole', whole, fun _ _ _ => .computed (fun id at_ => .named ?_) (becomes _) (.here _)⟩
    by_cases parameter : id ∈ nesting.parameters.map (·.1)
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp parameter
      exact frees_applied.mpr (.inr ⟨_, List.mem_map_of_mem inside, List.mem_singleton_self _⟩)
    · exact frees_applied.mpr (.inl (Term.over_keeps parameter at_))
  | apply _ _ ih jh =>
    intro raw pairs matching low low'
    refine ⟨(wholes matching low low').1, (wholes matching low low').2, fun listed inside inside' => ?_⟩
    rw [Term.instead_apply] at low inside ⊢
    simp only [Term.loose] at low low'
    exact .apply ((ih (raw.part fun _ at_ => List.mem_append_left _ at_) matching (by omega) (by omega)).equal listed (Language.Kernel.parts inside).1 (Language.Kernel.parts inside').1) ((jh (raw.part fun _ at_ => List.mem_append_right _ at_) matching (by omega) (by omega)).equal listed (Language.Kernel.parts inside).2 (Language.Kernel.parts inside').2)
  | projection owner field _ ih =>
    intro raw pairs matching low low'
    refine ⟨(wholes matching low low').1, (wholes matching low low').2, fun listed inside inside' => ?_⟩
    rw [Term.instead_projection] at low inside ⊢
    exact .projection ((ih raw matching low low').equal listed inside inside')
  | lambda _ _ ih jh =>
    intro raw pairs matching low low'
    refine ⟨(wholes matching low low').1, (wholes matching low low').2, fun {_ keys} listed inside inside' => ?_⟩
    rw [Term.instead_lambda] at low inside ⊢
    simp only [Term.loose] at low low'
    obtain ⟨key, new⟩ := another keys
    have inner := jh (raw.part fun _ at_ => List.mem_append_right _ at_) (matching.next (variable_ key)) (by simp; omega) (by simp; omega)
    rw [← (matching.read (other := .free key) _ (.bound 0)).1, ← (matching.read (one := .free key) (.bound 0) _).2] at inner
    exact .lambda ((ih (raw.part fun _ at_ => List.mem_append_left _ at_) matching (by omega) (by omega)).equal listed (Language.Kernel.parts inside).1 (Language.Kernel.parts inside').1) (listed.fresh new (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun _ is => is.elim (· ▸ (Language.Kernel.parts inside).1) fun is => is.elim (· ▸ (Language.Kernel.parts inside).2) (· ▸ (Language.Kernel.parts inside').2)))
      (inner.equal (listed.with (Language.Kernel.parts inside).1) (under (Language.Kernel.parts inside).2) (under (Language.Kernel.parts inside').2))
  | pi _ _ ih jh =>
    intro raw pairs matching low low'
    refine ⟨(wholes matching low low').1, (wholes matching low low').2, fun {_ keys} listed inside inside' => ?_⟩
    rw [Term.instead_pi] at low inside ⊢
    simp only [Term.loose] at low low'
    obtain ⟨key, new⟩ := another keys
    have inner := jh (raw.part fun _ at_ => List.mem_append_right _ at_) (matching.next (variable_ key)) (by simp; omega) (by simp; omega)
    rw [← (matching.read (other := .free key) _ (.bound 0)).1, ← (matching.read (one := .free key) (.bound 0) _).2] at inner
    exact .pi ((ih (raw.part fun _ at_ => List.mem_append_left _ at_) matching (by omega) (by omega)).equal listed (Language.Kernel.parts inside).1 (Language.Kernel.parts inside').1) (listed.fresh new (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun _ is => is.elim (· ▸ (Language.Kernel.parts inside).1) fun is => is.elim (· ▸ (Language.Kernel.parts inside).2) (· ▸ (Language.Kernel.parts inside').2)))
      (inner.equal (listed.with (Language.Kernel.parts inside).1) (under (Language.Kernel.parts inside).2) (under (Language.Kernel.parts inside').2))
  | letIn _ _ _ ih jh kh =>
    intro raw pairs matching low low'
    refine ⟨(wholes matching low low').1, (wholes matching low low').2, fun listed inside inside' => ?_⟩
    rw [Term.instead_letIn] at low inside ⊢
    simp only [Term.loose] at low low'
    have value := jh (raw.part fun _ at_ => List.mem_append_left _ (List.mem_append_right _ at_)) matching (by omega) (by omega)
    have inner := kh (raw.part fun _ at_ => List.mem_append_right _ at_) (matching.next value) (by simp; omega) (by simp; omega)
    rw [← (matching.read _ (.bound 0)).1, ← (matching.read (.bound 0) _).2] at inner
    have all := inner.equal listed ((parts3 inside).2.2.placed fun value among => by cases List.mem_singleton.mp among; exact (parts3 inside).2.1) ((parts3 inside').2.2.placed fun value among => by cases List.mem_singleton.mp among; exact (parts3 inside').2.1)
    exact .computed (fun id at_ => .named (zeta_frees at_)) .zeta (.turned (.computed (fun id at_ => .named (zeta_frees at_)) .zeta (.turned all)))
/-- A term of the plain block says what the other does: put its containers back and it is that one, a whole term, which names the block's own types and its parameters alone. -/
structure Nesting.Says (nesting : Nesting) (term written : Term) : Prop where
  restores : nesting.Restores term written
  whole : written.loose = 0
  raw : nesting.Raw written
  inside : Inside (· ∈ nesting.scope) written
/-- Two such terms are equal by the rules, the containers put back, wherever the variables they name have types. -/
theorem Nesting.Restores.equal (standing : nesting.Standing) {term written : Term} (restores : nesting.Restores term written) (whole : written.loose = 0) (raw : nesting.Raw written) {h' : Hypotheses} {keys : List Int} (listed : Scoped h' keys) (scope : ∀ id ∈ nesting.scope, id ∈ keys) (inside : Inside (· ∈ keys) written) :
    Equal world h' (term.instead nesting.containers) written := by
  have bare : ∀ one ∈ nesting.containers, one.2.loose = 0 := fun one among => by
    obtain ⟨other, within, rfl⟩ := List.mem_map.mp among
    exact Term.over_loose (standing.containers _ within).1 standing.parameters
  have put := Term.instead_loose bare ((restores.loose standing.toNeat).trans whole)
  have := restores.matching (world := world) standing raw (pairs := []) (fun _ among => by cases among) (by simp; omega) (by simp; omega)
  rw [List.map_nil, List.map_nil, Term.placed_empty, Term.placed_empty] at this
  exact this.equal listed (standing.put_inside scope (restores.inside scope inside)) inside
theorem Nesting.Says.equal (standing : nesting.Standing) {term written : Term} (says : nesting.Says term written) {h' : Hypotheses} {keys : List Int} (listed : Scoped h' keys) (scope : ∀ id ∈ nesting.scope, id ∈ keys) : Equal world h' (term.instead nesting.containers) written :=
  says.restores.equal standing says.whole says.raw listed scope fun id at_ => scope id (says.inside id at_)

/-! ### Field by field -/

/-- The two lists are as long, and place by place this holds of them. -/
inductive Placewise {α β : Type} (holds : α → β → Prop) : List α → List β → Prop
  | nil : Placewise holds [] []
  | cons {one : α} {other : β} {ones : List α} {others : List β} : holds one other → Placewise holds ones others → Placewise holds (one :: ones) (other :: others)

/-- What a function type takes, its binders read with these variables, and what is left. -/
def Term.fields : List Int → Term → List Term × Term
  | key :: keys, .pi domain body => (domain :: ((body.read key).fields keys).1, ((body.read key).fields keys).2)
  | _, term => ([], term)
theorem Nesting.Restores.read (neat : nesting.Neat) {key : Int} {term made : Term} (restores : nesting.Restores term made) : ∀ {depth : Nat}, nesting.Restores (term.placed [.free key] depth) (made.placed [.free key] depth) := by
  induction restores with
  | partless => exact .same _
  | container among =>
    intro depth
    have whole := (neat.containers _ among).1
    have whole' := ((Nesting.Restores.container among).loose neat).trans whole
    rw [Term.placed_none (Nat.le_trans (Nat.le_of_eq whole') (Nat.zero_le _)), Term.placed_none (Nat.le_trans (Nat.le_of_eq whole) (Nat.zero_le _))]; exact .container among
  | apply _ _ ih jh => exact .apply ih jh
  | projection owner field _ ih => exact .projection owner field ih
  | lambda _ _ ih jh => exact .lambda ih jh
  | pi _ _ ih jh => exact .pi ih jh
  | letIn _ _ _ ih jh kh => exact .letIn ih jh kh
/-- Where a case of the plain block is gone into, the case it says holds as many fields, each of the type this one says, and ends in what this one ends in. -/
theorem Nesting.Restores.fields (neat : nesting.Neat) {term rest : Term} {entered : List (Int × Term)} (opens : Opens h term entered rest) : ∀ {written : Term}, nesting.Restores term written →
    Placewise nesting.Restores (entered.map (·.2)) (written.fields (entered.map (·.1))).1 ∧ nesting.Restores rest (written.fields (entered.map (·.1))).2 := by
  induction opens with
  | rest => exact fun {written} restores => by cases written <;> exact ⟨.nil, restores⟩
  | binder _ _ _ ih =>
    intro written restores
    obtain ⟨domain, body, rfl, one, other⟩ := restores.of_pi
    obtain ⟨each, last⟩ := ih (other.read neat)
    exact ⟨.cons one each, last⟩
/-- What is gone into of a whole term are whole terms, which name what it does and the variables it is read with. -/
theorem Term.fields_inside {some_ : Int → Prop} : ∀ {keys : List Int} {term : Term}, term.loose = 0 → Inside some_ term → (∀ key ∈ keys, some_ key) → (∀ field ∈ (term.fields keys).1, field.loose = 0 ∧ Inside some_ field) ∧ (term.fields keys).2.loose = 0 ∧ Inside some_ (term.fields keys).2
  | key :: keys, .pi domain body, whole, inside, all => by
    simp only [Term.loose] at whole
    obtain ⟨each, last⟩ := Term.fields_inside (keys := keys) (term := body.read key) (read_closed (by omega)) ((Language.Kernel.parts inside).2.placed fun value among id at_ => by
      obtain rfl := List.mem_singleton.mp among
      obtain rfl := List.mem_singleton.mp at_
      exact all _ List.mem_cons_self) fun other among => all other (List.mem_cons_of_mem _ among)
    exact ⟨fun field among => (List.mem_cons.mp among).elim (fun is => is ▸ ⟨by omega, (Language.Kernel.parts inside).1⟩) (each field), last⟩
  | [], term, whole, inside, _ => by cases term <;> exact ⟨fun _ among => (List.not_mem_nil among).elim, whole, inside⟩
  | _ :: _, .bound _, whole, inside, _ | _ :: _, .free _, whole, inside, _ | _ :: _, .sort _, whole, inside, _ | _ :: _, .constant .., whole, inside, _ | _ :: _, .apply .., whole, inside, _ | _ :: _, .lambda .., whole, inside, _ | _ :: _, .letIn .., whole, inside, _ | _ :: _, .numeral _, whole, inside, _ | _ :: _, .large _, whole, inside, _ | _ :: _, .quoted _, whole, inside, _ | _ :: _, .projection .., whole, inside, _ =>
    ⟨fun _ among => (List.not_mem_nil among).elim, whole, inside⟩
/-- So each field of such a case is equal by the rules to the field in its place, its containers put back, and so is what the case ends in, wherever the variables they name have types. -/
theorem Nesting.Says.fields_equal (standing : nesting.Standing) {term written rest : Term} (says : nesting.Says term written) {entered : List (Int × Term)} (opens : Opens h term entered rest) (apart : ∀ one ∈ entered, one.1 ∉ nesting.added.map (·.1)) {h' : Hypotheses} {keys : List Int} (listed : Scoped h' keys) (scope : ∀ id ∈ nesting.scope, id ∈ keys) (among : ∀ one ∈ entered, one.1 ∈ keys) :
    Placewise (fun field field' => Equal world h' (field.instead nesting.containers) field') (entered.map (·.2)) (written.fields (entered.map (·.1))).1 ∧ Equal world h' (rest.instead nesting.containers) (written.fields (entered.map (·.1))).2 := by
  obtain ⟨each, last⟩ := Nesting.Restores.fields standing.toNeat opens says.restores
  obtain ⟨wholes, whole, inside⟩ := Term.fields_inside (some_ := fun id => id ∈ keys ∧ (id ∈ nesting.added.map (·.1) → id ∈ nesting.parameters.map (·.1))) (keys := entered.map (·.1)) says.whole (fun id at_ => ⟨scope id (says.inside id at_), says.raw id at_⟩) fun key is => by
    obtain ⟨one, within, rfl⟩ := List.mem_map.mp is
    exact ⟨among one within, fun added => absurd added (apart one within)⟩
  refine ⟨?_, last.equal standing whole (fun id at_ => (inside id at_).2) listed scope fun id at_ => (inside id at_).1⟩
  revert each wholes
  generalize entered.map (·.2) = these
  generalize (written.fields (entered.map (·.1))).1 = those
  intro each
  induction each with
  | nil => exact fun _ => .nil
  | cons one _ ih =>
    intro wholes
    obtain ⟨whole, inside⟩ := wholes _ List.mem_cons_self
    exact .cons (one.equal standing whole (fun id at_ => (inside id at_).2) listed scope fun id at_ => (inside id at_).1) (ih fun field among => wholes field (List.mem_cons_of_mem _ among))

/-! ### The block -/

/-- What is given a function has no more binders missing than the whole. -/
theorem applied_has {argument : Term} : ∀ {given : List Term} {function : Term}, argument ∈ given → argument.loose ≤ (function.applied given).loose := by
  have function_ : ∀ (given : List Term) (function : Term), function.loose ≤ (function.applied given).loose := fun given => by
    induction given with
    | nil => exact fun _ => Nat.le_refl _
    | cons one rest ih => exact fun function => Nat.le_trans (by simp only [Term.loose]; omega) (ih (.apply function one))
  intro given
  induction given with
  | nil => exact fun among => by cases among
  | cons one rest ih =>
    intro function among
    rcases List.mem_cons.mp among with rfl | among
    · exact Nat.le_trans (by simp only [Term.loose]; omega) (function_ rest (.apply function argument))
    · exact ih among
theorem Nesting.opened_whole {term : Term} (whole : term.loose = 0) : (nesting.opened term).loose = 0 :=
  Nat.le_zero.mp (Term.placed_loose (fun value among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; rfl) (by have := Term.under_loose (count := nesting.parameters.length) (Nat.le_of_eq whole); simpa [Nesting.given] using this))
theorem Nesting.opened_inside {some_ : Int → Prop} {term : Term} (inside : Inside some_ term) (parameters : ∀ one ∈ nesting.parameters, some_ one.1) : Inside some_ (nesting.opened term) :=
  Inside.placed (fun id at_ => inside id (frees_under at_)) fun value among id at_ => by
    obtain ⟨one, within, rfl⟩ := List.mem_map.mp among
    obtain rfl := List.mem_singleton.mp at_
    exact parameters one within
theorem Nesting.opened_over {term : Term} (whole : term.loose = 0) : nesting.opened (Term.over false nesting.parameters term) = term := (Term.over_under nesting.parameters whole).2.2
/-- A case made plain or left as it was gives the case at the block's parameters, the containers put back. -/
theorem Restated.restores (neat : nesting.Neat) {old new : Term} (restated : Restated nesting h old new) (whole : old.loose = 0) : nesting.Restores (nesting.opened new) (nesting.opened old) := by
  rcases restated with rfl | ⟨made, unnests, rfl, -⟩
  · exact .same _
  · have restores := unnests.restores neat (Nesting.opened_whole whole)
    rwa [Nesting.opened_over ((restores.loose neat).trans (Nesting.opened_whole whole))]

/-- What a declaration says at these levels and arguments. -/
def Declared.given_all (declared : Declared) (levels : List Level) (args : List Term) : Term := ((declared.type.given declared.levels levels).under args.length).placed args 0
theorem Stays.each {rest : Term} : ∀ {entered : List (Int × Term)} {some_ : Int → Prop}, Stays some_ entered rest → ∀ one ∈ entered, Inside (or_those some_ entered) one.2
  | first :: more, some_, stays, one, among => by
    rcases List.mem_cons.mp among with rfl | among
    · exact fun id at_ => .inr (stays.1 id at_)
    · have := Stays.each stays.2 one among
      rwa [or_those_next] at this

variable {types : List Term} {written : WrittenBlock} {names : List String} {made plain : List WrittenType} {frame : Frame} {found : List (List CaseFound)} {taken : Taken}
/-- The variables of a block the rules let in are told apart, and its containers name its own types and its parameters alone. -/
theorem Inducted.standing (inducted : Inducted world names written types nesting made plain frame found taken) : nesting.Standing := by
  obtain ⟨_, unwound⟩ := inducted.unwound
  have stood := unwound.stood
  have parameters : ∀ one ∈ nesting.parameters, Inside (· ∈ nesting.parameters.map (·.1)) one.2 := fun one among id at_ => (inducted.stays (some_ := fun _ => False)).each one among id at_ |>.resolve_right not_false
  refine { apart := ?_, parameters := fun one among => (stood.parameters one among).2.fit.closed, containers := fun one among => ⟨(stood.contains one among).1.fit.closed, ?_, stood.raw one (List.mem_append_right _ among)⟩, single := ?_, types := fun one among => ⟨fun id at_ => List.mem_append_left _ (parameters one among id at_), stood.raw one (List.mem_append_left _ among)⟩ }
  · obtain ⟨_, _, _, _, -, -, -, -, apart, parameters_, -⟩ := inducted.licensed.right
    rw [inducted.framed.1, ← parameters_, inducted.framed.2] at apart
    exact fun key among parameter => (List.nodup_append.mp apart).2.2 key (List.mem_append_right _ among) key parameter rfl
  · obtain ⟨-, id, levels, args, block, is, -, -, names_⟩ := stood.contains one among
    intro key at_
    rw [is] at at_
    rcases frees_applied.mp at_ with is | ⟨arg, within, is⟩
    · cases is
    · exact names_ arg within key is
  · exact (List.nodup_append.mp stood.apart).2.1
/-- Each of them has a type, which names these alone. -/
theorem Inducted.listed (whole : world.Whole) (inducted : Inducted world names written types nesting made plain frame found taken) : Scoped (typedBy types) nesting.scope := by
  have inside := inducted.inside whole
  have standing := inducted.standing
  obtain ⟨_, unwound⟩ := inducted.unwound
  have stood := unwound.stood
  have all : ∀ id ∈ nesting.scope, ∃ type, typedBy types id = some type ∧ Inside (· ∈ nesting.scope) type := fun id among => by
    rcases List.mem_append.mp among with among | among
    · obtain ⟨one, within, rfl⟩ := List.mem_map.mp among
      exact ⟨_, (stood.parameters one within).1, (standing.types one within).1⟩
    rcases List.mem_append.mp among with among | among
    · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
      obtain ⟨type, is, known⟩ := stood.headers place id at_
      obtain ⟨type', among', same, -⟩ := WrittenBlock.over_type (List.mem_of_getElem? is)
      exact ⟨_, known, Inside.bare (by rw [same]; exact frees_none (inducted.whole type' among').2.1)⟩
    · obtain ⟨one, within, rfl⟩ := List.mem_map.mp among
      obtain ⟨place, at_⟩ := List.getElem?_of_mem within
      obtain ⟨type, is⟩ : ∃ type, plain[place]? = some type := ⟨_, List.getElem?_eq_getElem (by rw [stood.count]; exact (List.getElem?_eq_some_iff.mp at_).1)⟩
      exact ⟨_, (stood.copies place one type at_ is).1, Inside.bare (inside type (List.mem_append_right _ (List.mem_of_getElem? is))).1⟩
  exact ⟨fun id type among known other at_ => by obtain ⟨_, known', inside⟩ := all id among; cases known.symm.trans known'; exact inside other at_, fun id among => (all id among).imp fun _ is => is.1⟩
/-- A block the rules let in says, once each type added for a container is that container, what it was written with: its own types have the headers and, at the parameters, the cases they were written with, and each added type the header and the cases its container is declared with, at the container's levels and arguments. -/
theorem Inducted.back (whole : world.Whole) (inducted : Inducted world names written types nesting made plain frame found taken) :
    (∀ (place : Nat) old new, (written.over nesting.types).types[place]? = some old → made[place]? = some new → new.type = old.type ∧ new.cases.length = old.cases.length ∧
      ∀ (at_ : Nat) case case', old.cases[at_]? = some case → new.cases[at_]? = some case' → nesting.Says (nesting.opened case') (nesting.opened case)) ∧
    ∀ (place : Nat) one new, nesting.added[place]? = some one → plain[place]? = some new → ∃ id levels args block family declared, one.2 = (Term.constant id levels).applied args ∧ world.block id = some block ∧ args.length = block.parameters ∧ family ∈ block.families ∧ family.id = id ∧
      world.declared id = some declared ∧ nesting.opened new.type = declared.given_all levels args ∧ new.cases.length = family.cases.length ∧
      ∀ (at_ : Nat) case case', family.cases[at_]? = some case → new.cases[at_]? = some case' → ∃ said, world.declared case.id = some said ∧ nesting.Says (nesting.opened case') (said.given_all levels args) := by
  have standing := inducted.standing
  obtain ⟨_, unwound⟩ := inducted.unwound
  have stood := unwound.stood
  have parameters : ∀ one ∈ nesting.parameters, one.1 ∈ nesting.scope := fun one among => List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) among)
  refine ⟨fun place old new old_is new_is => ?_, fun place one new one_is new_is => ?_⟩
  · obtain ⟨header, count, each⟩ := unwound.restated place old new old_is new_is
    refine ⟨header, count, fun at_ case case' case_is case'_is => ?_⟩
    obtain ⟨type', among', -, cases_⟩ := WrittenBlock.over_type (List.mem_of_getElem? old_is)
    obtain ⟨bare, within, rfl⟩ := cases_ case (List.mem_of_getElem? case_is)
    have shut := (inducted.whole type' among').2.2.2.2.2 bare within
    have inside : Inside (· ∈ nesting.types) (written.given bare (nesting.types.map .free)) := (Inside.bare (List.eq_nil_iff_forall_not_mem.mpr fun id at_ => by have := frees_under at_; rw [frees_none shut.2] at this; cases this)).placed fun value among id at_ => by
      obtain ⟨key, within, rfl⟩ := List.mem_map.mp among
      obtain rfl := List.mem_singleton.mp at_
      exact within
    have closed : (written.given bare (nesting.types.map .free)).loose = 0 :=
      Nat.le_zero.mp (Term.placed_loose free_closed (by have := Term.under_loose (count := written.types.length) (Nat.le_of_eq shut.1); have long := stood.long; simp only [WrittenBlock.over, WrittenBlock.turned, List.length_map] at long; simpa [long] using this))
    have apart := stood.apart
    refine ⟨(each at_ _ _ case_is case'_is).restores standing.toNeat closed, Nesting.opened_whole closed, ?_, Nesting.opened_inside (fun id at_ => List.mem_append_right _ (List.mem_append_left _ (inside id at_))) parameters⟩
    refine fun key at_ added => ?_
    rcases Nesting.opened_inside (some_ := fun id => id ∈ nesting.types ∨ id ∈ nesting.parameters.map (·.1)) (fun id at_ => .inl (inside id at_)) (fun one among => .inr (List.mem_map_of_mem (f := (·.1)) among)) key at_ with is | is
    · exact absurd rfl ((List.nodup_append.mp apart).2.2 key is key added)
    · exact is
  · obtain ⟨-, id, levels, args, block, family, declared, is, known, family_in, own, declares, header, count, each⟩ := stood.copies place one new one_is new_is
    obtain ⟨solid, id', levels', args', block', is', known', long, -⟩ := stood.contains one (List.mem_of_getElem? one_is)
    have raw := stood.raw one (List.mem_append_right _ (List.mem_of_getElem? one_is))
    have inside := (standing.containers one (List.mem_of_getElem? one_is)).2.1
    have closed := solid.fit.closed
    obtain ⟨rfl, rfl⟩ : id = id' ∧ args = args' := by
      have heads := congrArg Term.head (is.symm.trans is')
      have args_ := congrArg Term.arguments (is.symm.trans is')
      simp [Term.head_applied, Term.head, Term.arguments_applied, Term.arguments] at heads args_
      exact ⟨heads.1, args_⟩
    cases known.symm.trans known'
    rw [is] at raw inside closed
    have parts_ : ∀ arg ∈ args, arg.loose = 0 := fun arg among => Nat.le_zero.mp (closed ▸ applied_has among)
    have said {declared : Declared} (is : world.declared id = some declared ∨ ∃ other, world.declared other = some declared) : (declared.given_all levels args).loose = 0 ∧ ∀ key ∈ (declared.given_all levels args).frees, ∃ arg ∈ args, key ∈ arg.frees := by
      obtain ⟨other, is⟩ : ∃ other, world.declared other = some declared := is.elim (⟨id, ·⟩) fun is => is
      have fits := whole.types _ _ is
      refine ⟨Nat.le_zero.mp (Term.placed_loose parts_ (by have := Term.under_loose (t := declared.type.given declared.levels levels) (count := args.length) (Nat.le_of_eq (Term.given_loose.trans fits.closed)); simpa using this)), fun key at_ => ?_⟩
      refine (frees_placed_all at_).resolve_left fun at_ => ?_
      have := frees_under at_
      rw [frees_given, fits.names_none] at this; cases this
    have opens {declared : Declared} (is : ∃ other, world.declared other = some declared) : nesting.opened (nesting.at levels args declared) = declared.given_all levels args := Nesting.opened_over (said (.inr is)).1
    refine ⟨id, levels, args, block, family, declared, is, known, long, family_in, own, declares, by rw [header]; exact opens ⟨_, declares⟩, count, fun at_ case case' case_is case'_is => ?_⟩
    obtain ⟨told, tells, restated, -⟩ := each at_ case case' case_is case'_is
    have names_ := (said (.inr ⟨_, tells⟩)).2
    have restores := restated.restores standing.toNeat (Term.over_loose (said (.inr ⟨_, tells⟩)).1 standing.parameters)
    rw [opens ⟨_, tells⟩] at restores
    exact ⟨told, tells, restores, (said (.inr ⟨_, tells⟩)).1, fun key at_ => let ⟨arg, among, is⟩ := names_ key at_; raw key (frees_applied.mpr (.inr ⟨arg, among, is⟩)), fun key at_ => let ⟨arg, among, is⟩ := names_ key at_; inside key (frees_applied.mpr (.inr ⟨arg, among, is⟩))⟩
#print axioms Nesting.Says.equal
#print axioms Nesting.Says.fields_equal
#print axioms Inducted.back
end Language.Kernel
