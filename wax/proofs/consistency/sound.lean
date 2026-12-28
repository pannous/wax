/- What the rules say of a world whose constants stand in MetaLean holds there: a type is a type there, and what is equal is equal there. -/
import standing
namespace Language.Kernel
open Metalean

/-! ### What is reached -/

/-- All this term's variables are reached from that one. -/
theorem Reached.within {h : Hypotheses} {one other : Term} (within : ∀ id ∈ one.frees, Reached h other id) {id : Int} (reached : Reached h one id) : Reached h other id := by
  induction reached with
  | named is => exact within _ is
  | typed _ is among ih => exact .typed ih is among
theorem Reached.part {h : Hypotheses} {one other : Term} (within : ∀ id ∈ one.frees, id ∈ other.frees) {id : Int} (reached : Reached h one id) : Reached h other id := reached.within fun id is => .named (within id is)
/-- A body read with a fresh variable reaches that variable, and what the body and the binder's type reach. -/
theorem Reached.leaving {h : Hypotheses} {key : Int} {domain body : Term} {terms : List Term} (fresh : Fresh h key domain terms) (among : body ∈ terms) {id : Int} (reached : Reached (h.with key domain) (body.read key) id) :
    id = key ∨ id ≠ key ∧ (Reached h body id ∨ Reached h domain id) := by
  have apart : Reached h body id ∨ Reached h domain id → id ≠ key := fun is => is.elim (fun is => (fresh.apart body (List.mem_cons_of_mem _ among) id is).1) fun is => (fresh.apart domain List.mem_cons_self id is).1
  suffices id = key ∨ (Reached h body id ∨ Reached h domain id) from this.imp_right fun is => ⟨apart is, is⟩
  clear apart
  induction reached with
  | named is => exact (Term.placed_frees is).elim (fun is => .inr (.inl (.named is))) fun is => .inl (by simpa [Term.frees] using is)
  | @typed id other type _ is among_ ih =>
    by_cases same : other = key
    · subst same; simp only [Hypotheses.with, ↓reduceIte, Option.some.injEq] at is; subst is; exact .inr (.inr (.named among_))
    · simp only [Hypotheses.with, same, ↓reduceIte] at is
      exact .inr ((ih.resolve_left same).imp (.typed · is among_) (.typed · is among_))

/-! ### What a term rests on -/

variable {world : World} {id : Int}
theorem Term.placed_rests {values : List Term} {t : Term} : ∀ {depth : Nat}, (t.placed values depth).rests world id → t.rests world id ∨ ∃ v ∈ values, v.rests world id := by
  induction t with
  | bound index =>
    intro depth is; simp only [Term.placed] at is
    split at is
    · exact is.elim
    · split at is
      · next low =>
        have low : values.length - 1 - (index - depth) < values.length := by omega
        rw [List.getElem?_eq_getElem low] at is; exact .inr ⟨_, List.getElem_mem low, is⟩
      · exact is.elim
  | lambda _ _ ih jh | pi _ _ ih jh | apply _ _ ih jh => intro depth is; exact is.elim (fun is => (ih is).imp_left .inl) fun is => (jh is).imp_left .inr
  | letIn _ _ _ ih jh kh => intro depth is; exact is.elim (fun is => (ih is).imp_left .inl) (·.elim (fun is => (jh is).imp_left (.inr ∘ .inl)) fun is => (kh is).imp_left (.inr ∘ .inr))
  | projection _ _ _ ih => intro depth is; exact is.elim (.inl ∘ .inl) fun is => (ih is).imp_left .inr
  | _ => intro depth is; exact .inl is
theorem Term.enclosed_rests {key : Int} {t : Term} : ∀ {depth : Nat}, (t.enclosed key false depth).rests world id ↔ t.rests world id := by
  induction t with
  | free held => intro depth; simp only [Term.enclosed]; split <;> simp [Term.rests]
  | _ => intros; simp_all [Term.enclosed, Term.rests]
theorem Term.given_rests {names : List String} {levels : List Level} {t : Term} : (t.given names levels).rests world id ↔ t.rests world id := by induction t <;> simp_all [Term.given, Term.rests]
theorem Term.applied_rests {args : List Term} : ∀ {f : Term}, (f.applied args).rests world id ↔ f.rests world id ∨ ∃ one ∈ args, one.rests world id := by
  induction args with
  | nil => intro f; simp [Term.applied]
  | cons one rest ih => intro f; rw [show f.applied (one :: rest) = (Term.apply f one).applied rest from rfl, ih]; simp [Term.rests, or_assoc]
theorem Term.under_rests {t : Term} : ∀ {count : Nat}, (t.under count).rests world id → t.rests world id := by
  induction t with
  | pi _ _ _ jh => intro count is; cases count with
    | zero => exact is
    | succ count => exact .inr (jh is)
  | _ => intro count is; cases count <;> exact is

/-! ### The world and the variables as MetaLean has them -/

variable {ζ : Sigs} {E : Env ζ} {M : Meanings ζ} {h : Hypotheses}
/-- Each of these constants stands. -/
def Backed (ℓ : Nat) (E : Env ζ) (M : Meanings ζ) (world : World) (t : Term) : Prop := ∀ id, t.Comes world id → Stands ℓ E M world id
theorem Backed.within {one other : Term} (backed : Backed ℓ E M world other) (within : ∀ id, one.rests world id → other.Comes world id) : Backed ℓ E M world one := fun id comes => by
  suffices other.Comes world id from backed id this
  induction comes with
  | named is => exact within _ is
  | brings _ is ih => exact .brings ih is
/-- One term has no variable and no constant the other has not. -/
def Term.Part (world : World) (one other : Term) : Prop := (∀ id ∈ one.frees, id ∈ other.frees) ∧ ∀ id, one.rests world id → other.rests world id
theorem Backed.part {one other : Term} (backed : Backed ℓ E M world other) (part : one.Part world other) : Backed ℓ E M world one := backed.within fun id is => .named (part.2 id is)
/-- A term's constants stand where each one it names does, with all that comes from it. -/
theorem Backed.of {t : Term} (each : ∀ id, t.rests world id → Backed ℓ E M world (.constant id [])) : Backed ℓ E M world t := fun id comes => by
  suffices ∃ first, t.rests world first ∧ (Term.constant first []).Comes world id from let ⟨first, uses, comes⟩ := this; each first uses id comes
  induction comes with
  | named is => exact ⟨_, is, .named rfl⟩
  | brings _ is ih => exact ih.imp fun _ => .imp_right (.brings · is)
theorem Backed.each {t : Term} (backed : Backed ℓ E M world t) {id : Int} (uses : t.rests world id) : Backed ℓ E M world (.constant id []) := backed.within fun _ is => .named (is ▸ uses)
theorem Part.function {a b : Term} : a.Part world (.apply a b) := ⟨fun _ => List.mem_append_left _, fun _ => .inl⟩
theorem Part.argument {a b : Term} : b.Part world (.apply a b) := ⟨fun _ => List.mem_append_right _, fun _ => .inr⟩
theorem Part.lambda_domain {a b : Term} : a.Part world (.lambda a b) := ⟨fun _ => List.mem_append_left _, fun _ => .inl⟩
theorem Part.lambda_body {a b : Term} : b.Part world (.lambda a b) := ⟨fun _ => List.mem_append_right _, fun _ => .inr⟩
theorem Part.pi_domain {a b : Term} : a.Part world (.pi a b) := ⟨fun _ => List.mem_append_left _, fun _ => .inl⟩
theorem Part.pi_body {a b : Term} : b.Part world (.pi a b) := ⟨fun _ => List.mem_append_right _, fun _ => .inr⟩
theorem Part.let_type {a b c : Term} : a.Part world (.letIn a b c) := ⟨fun _ is => List.mem_append_left _ (List.mem_append_left _ is), fun _ => .inl⟩
theorem Part.let_value {a b c : Term} : b.Part world (.letIn a b c) := ⟨fun _ is => List.mem_append_left _ (List.mem_append_right _ is), fun _ is => .inr (.inl is)⟩
variable {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n}
/-- Each variable a term reaches is read as an expression of its type, whose constants stand. -/
def Held (E : Env ζ) (M : Meanings ζ) (world : World) (given_ : String → Metalean.Level ℓ) (Γ : Ctx ζ ℓ 0 n) (free : Int → Expr ζ ℓ n) (h : Hypotheses) (t : Term) : Prop :=
  ∀ id type, Reached h t id → h id = some type → type.loose = 0 ∧ E[Γ] ⊢ free id : type.means M given_ free ∧ Backed ℓ E M world type
/-- The constants a term comes to stand too. -/
structure Holds (E : Env ζ) (M : Meanings ζ) (world : World) (given_ : String → Metalean.Level ℓ) (Γ : Ctx ζ ℓ 0 n) (free : Int → Expr ζ ℓ n) (h : Hypotheses) (t : Term) : Prop where
  backed : Backed ℓ E M world t
  held : Held E M world given_ Γ free h t
theorem Held.within {one other : Term} (held : Held E M world given_ Γ free h other) (within : ∀ id ∈ one.frees, Reached h other id) : Held E M world given_ Γ free h one := fun id type reached => held id type (reached.within within)
theorem Held.fewer {one other : Term} (held : Held E M world given_ Γ free h other) (within : ∀ id ∈ one.frees, id ∈ other.frees) : Held E M world given_ Γ free h one := held.within fun id is => .named (within id is)
theorem Held.bare {t : Term} (bare : t.frees = []) : Held E M world given_ Γ free h t := fun _ _ reached => by
  exfalso; induction reached with
  | named is => simp [bare] at is
  | typed _ _ _ ih => exact ih
theorem Holds.within {one other : Term} (holds : Holds E M world given_ Γ free h other) (within : ∀ id ∈ one.frees, Reached h other id) (backed : Backed ℓ E M world one) : Holds E M world given_ Γ free h one := ⟨backed, fun id type reached => holds.held id type (reached.within within)⟩
theorem Holds.part {one other : Term} (holds : Holds E M world given_ Γ free h other) (part : one.Part world other) : Holds E M world given_ Γ free h one := holds.within (fun id is => .named (part.1 id is)) (holds.backed.part part)
theorem Fresh.unnamed {key : Int} {domain : Term} {terms : List Term} (fresh : Fresh h key domain terms) {term : Term} (among : term ∈ domain :: terms) : key ∉ term.frees := fun is => (fresh.apart term among key (.named is)).1 rfl
/-- One binder in, its variable is read as the binder's. -/
theorem Holds.entering {key : Int} {domain body : Term} {terms : List Term} {l : Metalean.Level ℓ} (fresh : Fresh h key domain terms) (among : body ∈ terms) (whole : domain.loose = 0) (lies : E[Γ] ⊢ domain.means M given_ free : .sort l)
    (outer : Holds E M world given_ Γ free h domain) (inner : Holds E M world given_ Γ free h body) : Holds E M world given_ (Γ.snoc (domain.means M given_ free)) (Kernel.entering free key) (h.with key domain) (body.read key) := by
  refine ⟨.of fun id uses => inner.backed.each ((Term.placed_rests uses).resolve_right fun ⟨_, among, is⟩ => by cases List.mem_singleton.mp among; exact is), fun id type reached is => ?_⟩
  rcases reached.leaving fresh among with rfl | ⟨apart, reached⟩
  · simp only [Hypotheses.with, ↓reduceIte, Option.some.injEq] at is; subst is
    refine ⟨whole, ?_, outer.backed⟩
    rw [Term.wk_means (fresh.unnamed List.mem_cons_self) whole]
    simpa [Kernel.entering] using lies.varLast
  · simp only [Hypotheses.with, apart, ↓reduceIte] at is
    obtain ⟨whole, typed, backed⟩ := reached.elim (fun reached => inner.held id type reached is) fun reached => outer.held id type reached is
    have unnamed : key ∉ type.frees := fun named => reached.elim (fun reached => (fresh.apart body (List.mem_cons_of_mem _ among) key (.typed reached is named)).1 rfl) fun reached => (fresh.apart domain List.mem_cons_self key (.typed reached is named)).1 rfl
    refine ⟨whole, ?_, backed⟩
    rw [Term.wk_means unnamed whole]
    simpa [Kernel.entering, apart] using typed.wk (domain.means M given_ free)

theorem means_apply {a b : Term} : (Term.apply a b).means M given_ free = .app (a.means M given_ free) (b.means M given_ free) := rfl
theorem means_lambda {a b : Term} {key : Int} (apart : key ∉ b.frees) : (Term.lambda a b).means M given_ free = .lam (a.means M given_ free) ((b.read key).means M given_ (entering free key)) := by rw [Term.read_means apart]; rfl
theorem means_pi {a b : Term} {key : Int} (apart : key ∉ b.frees) : (Term.pi a b).means M given_ free = .forallE (a.means M given_ free) ((b.read key).means M given_ (entering free key)) := by rw [Term.read_means apart]; rfl
theorem means_sort {l : Level} : (Term.sort l).means M given_ free = .sort (l.meant given_) := rfl

/-- A shut term at levels is read as it is, given these levels. -/
theorem Term.Shut.means {names : List String} {levels : List Level} {t : Term} (shut : t.Shut names) (long : levels.length = names.length) :
    (t.given names levels).means M given_ free = (t.means M (by_name names (levels.map (·.meant given_))) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed := by
  rw [Term.means, Term.given_meant shut.own long]; exact Term.meant_closed shut.bare shut.whole
theorem Term.given_none {t : Term} : t.given [] [] = t := by
  have level {l : Level} : l.given [] [] = l := by induction l <;> simp_all [Level.given]
  induction t with
  | constant => simp [Term.given, List.map_id'', level]
  | _ => simp_all [Term.given]
/-- One of no level parameters is read as it is, whatever they are read as. -/
theorem Term.Shut.bare_means {t : Term} (shut : t.Shut []) {given_' : String → Metalean.Level ℓ} : t.means M given_ free = (t.means M given_' fun _ => (.prop : Expr ζ ℓ 0)).wkClosed := by
  have same {given_ : String → Metalean.Level ℓ} : t.meant M given_ free (fun _ => (.prop : Expr ζ ℓ n)) = t.meant M (by_name [] []) free fun _ => .prop := by
    have := Term.given_meant (M := M) (given_ := given_) (levels := []) (free := free) (bound := fun _ => (.prop : Expr ζ ℓ n)) shut.own rfl
    rwa [Term.given_none] at this
  exact (same.trans same.symm).trans (Term.meant_closed shut.bare shut.whole)
theorem Term.count_whole {t : Term} {count : Nat} (is : t.count = some count) : t.loose = 0 ∧ t.frees = [] := by cases t <;> simp_all [Term.count, Term.loose, Term.frees]
theorem Term.count_means {t : Term} {count : Nat} (is : t.count = some count) : t.means M given_ free = (M.number count).wkClosed := by cases t <;> simp_all [Term.count, Term.means, Term.meant, Meanings.literal]
theorem Term.count_rests {t : Term} {count : Nat} (is : t.count = some count) {counting : Counting} (known : world.counting = some counting) {id : Int} : t.rests world id ↔ counting.number.uses id ∨ counting.zero.uses id ∨ counting.successor.uses id := by
  cases t <;> simp_all [Term.count, Term.rests]

/-! ### Expressions given many -/

variable {f f' e : Expr ζ ℓ n} {args args' : List (Expr ζ ℓ n)} {A B : Expr ζ ℓ n}
theorem appList_snoc : f.appList (args ++ [e]) = .app (f.appList args) e := by simp [Expr.appList]
theorem appList_append : f.appList (args ++ args') = (f.appList args).appList args' := by simp [Expr.appList]
theorem appList_head : ∀ {f : Expr ζ ℓ n} {A}, E[Γ] ⊢ f.appList args : A → ∃ F, E[Γ] ⊢ f : F := by
  induction args with
  | nil => exact fun typed => ⟨_, typed⟩
  | cons _ _ ih => intro f A typed; obtain ⟨_, typed⟩ := ih (f := .app f _) typed; obtain ⟨_, _, typed, _⟩ := Defeq.app_inv typed; exact ⟨_, typed⟩
theorem appList_each : ∀ {f : Expr ζ ℓ n} {A}, E[Γ] ⊢ f.appList args : A → ∀ one ∈ args, ∃ T, E[Γ] ⊢ one : T := by
  induction args with
  | nil => simp
  | cons first _ ih =>
    intro f A typed one among
    rcases List.mem_cons.mp among with rfl | among
    · obtain ⟨_, typed⟩ := appList_head (f := .app f _) typed; obtain ⟨_, _, _, typed, _⟩ := Defeq.app_inv typed; exact ⟨_, typed⟩
    · exact ih (f := .app f _) typed one among
/-- Equal for equal, one after the other. -/
theorem appList_congruent (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) (each : List.Forall₂ (fun one other => ∃ T, E[Γ] ⊢ one ≡ other : T) args args') : ∀ {f f' F A}, E[Γ] ⊢ f ≡ f' : F → E[Γ] ⊢ f.appList args : A → E[Γ] ⊢ f.appList args ≡ f'.appList args' : A := by
  induction each with
  | nil => exact fun same typed => (same.left.uniqTy sane good typed).conv same
  | cons same _ ih =>
    intro f f' F A functions typed
    obtain ⟨_, inner⟩ := appList_head (f := .app f _) typed
    obtain ⟨_, _, f_, a_, _⟩ := Defeq.app_inv inner
    obtain ⟨_, same⟩ := same
    exact ih (((functions.left.uniqTy sane good f_).conv functions).app ((same.left.uniqTy sane good a_).conv same)) typed
theorem Part.of {owner field : Int} {a : Term} : a.Part world (.projection owner field a) := ⟨fun _ is => is, fun _ => .inr⟩
/-- A field that has a type is taken of what has one. -/
theorem field_of (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {place : Nat} {e A : Expr ζ ℓ n} (typed : E[Γ] ⊢ .proj place e : A) : ∃ T, E[Γ] ⊢ e : T := by
  obtain ⟨_, _, _, _, _, _, _, _, _, of_, _⟩ := Defeq.proj_typed sane good typed; exact ⟨_, of_⟩
/-- And it is the same field of what is equal. -/
theorem field_same (sane : E ⊢ ok) (good : E[Γ] ⊢ ok) {place : Nat} {e e' A : Expr ζ ℓ n} (same : ∀ {T}, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ e' : T) (typed : E[Γ] ⊢ .proj place e : A) : E[Γ] ⊢ .proj place e ≡ .proj place e' : A := by
  obtain ⟨_, _, _, _, h, f, rfl, params, inputs, of_, type⟩ := Defeq.proj_typed sane good typed
  exact type.symm.conv (h.projection_congr sane (.id good) f ⟨rfl, rfl, params, inputs⟩ (same of_))
theorem means_projection {owner field : Int} {a : Term} : (Term.projection owner field a).means M given_ free = M.projection owner field (a.means M given_ free) := rfl
theorem Level.Same.then {one two three : Level} (first : one.Same two) (next : two.Same three) : one.Same three := fun values => (first values).trans (next values)
theorem Level.Same.given {level : Level} {names : List String} {levels : List Level} (zero : level.Same .zero) : (level.given names levels).Same .zero := fun values => by
  have is {level : Level} : (level.given names levels).value values = level.value fun name => ((Level.parameter name).given names levels).value values := by
    induction level with
    | imax _ _ ih jh => rw [Level.given, Level.value, ih, jh]; rfl
    | _ => simp_all [Level.given, Level.value]
  rw [is]; exact zero _
theorem Backed.brought {one id : Int} {t : Term} (backed : Backed ℓ E M world t) (is : t.rests world one) (brings : world.Brings one id) : Backed ℓ E M world (.constant id []) := backed.within fun _ same => same ▸ .brings (.named is) brings
theorem Backed.here {id : Int} {t : Term} (backed : Backed ℓ E M world t) (is : t.rests world id) : Stands ℓ E M world id := backed _ (.named is)
/-- A function on a quotient computes at a value made of one of the type's own. -/
theorem Backed.quotient {id maker : Int} {declared : Declared} {part : Quotienting} {levels others : List Level} {before : List Term} {function carrier relation value : Term} (known : world.declared id = some declared) (kind : declared.kind = .quotient part) (made : world.made = some maker)
    (long : before.length = part.before) (at_ : before[3]? = some function) (good : E[Γ] ⊢ ok) (whole : ((Term.constant id levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]])).loose = 0)
    (backed : Backed ℓ E M world ((Term.constant id levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]]))) :
    (Term.apply function value).loose = 0 ∧ Backed ℓ E M world (.apply function value) ∧ ∀ {A}, E[Γ] ⊢ ((Term.constant id levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]])).means M given_ free : A →
      E[Γ] ⊢ ((Term.constant id levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]])).means M given_ free ≡ (Term.apply function value).means M given_ free : A := by
  have among := List.mem_of_getElem? at_
  simp only [Term.applied_whole, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at whole
  refine ⟨by simp [Term.loose, whole.2.1 _ among, whole.2.2.2 value (by simp)], .of fun _ is => backed.each (Term.applied_rests.mpr (.inr ?_)), fun typed => ?_⟩
  · exact is.elim (fun is => ⟨_, List.mem_append_left _ among, is⟩) fun is => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Term.applied_rests.mpr (.inr ⟨value, by simp, is⟩)⟩
  · simp only [Term.call_means, List.map_append, List.map_cons, List.map_nil] at typed ⊢
    exact (Backed.here backed (Term.applied_rests.mpr (.inl rfl))).quotient _ _ _ known kind made good _ _ _ _ _ _ _ _ (by simpa using long) (by rw [List.getElem?_map, at_]; rfl) typed
/-- What is typed is closed. -/
theorem Typed.whole {h : Hypotheses} {t type : Term} : Typed world h t type → t.loose = 0
  | .free _ | .sort | .constant _ _ | .text _ => rfl
  | .apply f _ _ a _ => by simp [Term.loose, f.whole, a.whole]
  | .lambda domain _ _ body | .pi domain _ _ body _ _ => by have := Term.loose_placed (by rw [body.whole]); simp [Term.loose, domain.whole]; omega
  | .letIn type _ value _ body => by have := Term.loose_placed (by rw [body.whole]); simp [Term.loose, type.whole, value.whole]; omega
  | .number is _ => (Term.count_whole is).1
  | .field of _ _ _ _ _ _ _ => of.whole
theorem Term.frees_placed {values : List Term} {t : Term} {id : Int} : ∀ {depth : Nat}, id ∈ t.frees → id ∈ (t.placed values depth).frees := by
  induction t with
  | free => exact fun is => is
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun is => List.mem_append.mpr ((List.mem_append.mp is).imp ih jh)
  | letIn _ _ _ ih jh kh => exact fun is => List.mem_append.mpr ((List.mem_append.mp is).imp (fun is => List.mem_append.mpr ((List.mem_append.mp is).imp ih jh)) kh)
  | projection _ _ _ ih => exact fun is => ih is
  | _ => exact fun is => nomatch is
theorem Fresh.bodied {h : Hypotheses} {key : Int} {domain body : Term} (fresh : Fresh h key domain [body]) : ∀ id ∈ body.frees, h id ≠ none := fun id is => by
  obtain ⟨_, _, known⟩ := fresh.apart body (by simp) id (.named is); rw [known]; nofun
/-- What is typed names no variable without a type. -/
theorem Typed.known {h : Hypotheses} {t type : Term} : Typed world h t type → ∀ id ∈ t.frees, h id ≠ none
  | .free known, _, is => by cases List.mem_singleton.mp is; rw [known]; nofun
  | .sort, _, is | .constant _ _, _, is | .text _, _, is => nomatch is
  | .apply f _ _ a _, id, is => (List.mem_append.mp is).elim (f.known id) (a.known id)
  | .lambda domain _ fresh _, id, is | .pi domain _ fresh _ _ _, id, is => (List.mem_append.mp is).elim (domain.known id) (fresh.bodied id)
  | .letIn type _ value _ body, id, is => (List.mem_append.mp is).elim (fun is => (List.mem_append.mp is).elim (type.known id) (value.known id)) fun is => body.known id (Term.frees_placed is)
  | .number (literal := literal) is _, _, inside => by cases literal <;> first | (simp [Term.count] at is; done) | cases inside
  | .field of _ _ _ _ _ _ _, id, is => of.known id is
/-- What is given to something has a type only where that does. -/
theorem Typed.applied_head {h : Hypotheses} {args : List Term} : ∀ {f type : Term}, Typed world h (f.applied args) type → ∃ type', Typed world h f type' := by
  induction args with
  | nil => exact fun typed => ⟨_, typed⟩
  | cons one rest ih => intro f _ typed; obtain ⟨_, typed⟩ := ih (f := .apply f one) typed; generalize whole : Term.apply f one = t at typed; cases typed with
    | apply typed => cases whole; exact ⟨_, typed⟩
    | number is => subst whole; simp [Term.count] at is
    | _ => cases whole

/-! ### The rules hold -/

/-- What a function on counts gives is a count, a truth, or a case of the int at a count. -/
theorem Shortcut.Gives.is {counting : Counting} {signs : Option (Term × Term)} {kind : Shortcut} {a b : Nat} {result : Term} (h : kind.Gives counting signs a b result) :
    (∃ count, result.count = some count) ∨ result = counting.yes ∨ result = counting.no ∨ ∃ natural negative one count, signs = some (natural, negative) ∧ one.count = some count ∧ (result = .apply natural one ∨ result = .apply negative one) := by
  cases h with
  | same | within => exact .inr (.inl rfl)
  | unlike | above => exact .inr (.inr (.inl rfl))
  | whole known _ is => exact .inr (.inr (.inr ⟨_, _, _, _, known, is, .inl rfl⟩))
  | below known _ is => exact .inr (.inr (.inr ⟨_, _, _, _, known, is, .inr rfl⟩))
  | sum is | difference is | product is | power is | quotient is | rest is => exact .inl ⟨_, is⟩
theorem World.Shut.number (shut : world.Shut) {counting : Counting} (known : world.counting = some counting) : ∃ id, counting.number = .constant id [] := let ⟨⟨number, _, _, is, _⟩, _⟩ := shut.counting _ known; ⟨number, is⟩
/-- A literal's reading and what the counts' cases are read as. -/
theorem Backed.counted {t : Term} {counting : Counting} (shut : world.Shut) (backed : Backed ℓ E M world t) (known : world.counting = some counting) (rests : ∀ id, counting.number.uses id → t.rests world id) (count : Nat) :
    (M.number 0).wkClosed = counting.zero.means M given_ free ∧ (M.number (count + 1)).wkClosed = .app (counting.successor.means M given_ free) (M.number count).wkClosed ∧ E[Γ] ⊢ (M.number count).wkClosed : counting.number.means M given_ free := by
  obtain ⟨⟨number, zero, successor, is, is_zero, is_successor⟩, _⟩ := shut.counting _ known
  obtain ⟨a, b, c⟩ := (backed.here (rests number (by rw [is]; rfl))).counts _ known is given_ count
  have closed (id : Int) : (Term.constant id []).means M given_ free = ((Term.constant id []).means M given_ fun _ => (.prop : Expr ζ ℓ 0)).wkClosed := Term.meant_closed rfl rfl
  rw [is_zero] at a; rw [is_successor] at b; rw [is] at c
  rw [is, is_zero, is_successor, closed, closed, closed, ← a, b, Expr.wkClosed_app]
  exact ⟨rfl, rfl, c.wkClosed⟩

/-- Where a recursor takes each proof for its one case, that case may be given whatever has the right type, constants included that nothing else comes to: they stand all. -/
def Takes (ℓ : Nat) (E : Env ζ) (M : Meanings ζ) (world : World) : Prop := ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → facts.k = true → ∀ other, Stands ℓ E M world other

/-- What lies in a sort that computes to this one lies in it. -/
theorem lies {t type : Term} {level : Level} (typed : E[Γ] ⊢ t.means M given_ free : type.means M given_ free ∧ type.loose = 0 ∧ (∀ id ∈ type.frees, Reached h t id) ∧ Backed ℓ E M world type) (holds : Holds E M world given_ Γ free h t)
    (is : type.loose = 0 → Holds E M world given_ Γ free h type → Held E M world given_ Γ free h (.sort level) → (Term.sort level).loose = 0 ∧ Backed ℓ E M world (.sort level) ∧ ∀ {A}, E[Γ] ⊢ type.means M given_ free : A → E[Γ] ⊢ type.means M given_ free ≡ (Term.sort level).means M given_ free : A) :
    E[Γ] ⊢ t.means M given_ free : .sort (level.meant given_) := by
  obtain ⟨t_, whole, reached, backed⟩ := typed
  obtain ⟨_, s_⟩ := t_.regular
  exact .defeqDF ((is whole (holds.within reached backed) (.bare rfl)).2.2 s_) t_

mutual
/-- What a term computes to has no open binder, comes to no constant the term does not, and is equal to it at each type it has. -/
theorem Becomes.sound (shut : world.Shut) (takes : Takes ℓ E M world) (sane : E ⊢ ok) {h : Hypotheses} {n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {one other : Term} :
    Becomes world h one other → one.loose = 0 → Holds E M world given_ Γ free h one → Held E M world given_ Γ free h other → other.loose = 0 ∧ Backed ℓ E M world other ∧ ∀ {A}, E[Γ] ⊢ one.means M given_ free : A → E[Γ] ⊢ one.means M given_ free ≡ other.means M given_ free : A
  | .here _, whole, holds, _ => ⟨whole, holds.backed, id⟩
  | .past reached is rest, whole, holds, held => by
    have middle := holds.held.within reached
    obtain ⟨wn, bn, sn⟩ := is.sound shut takes sane good whole holds middle
    obtain ⟨wo, bo, so⟩ := rest.sound shut takes sane good wn ⟨bn, middle⟩ held
    exact ⟨wo, bo, fun typed => (sn typed).trans (so (sn typed).right)⟩
  | .apply isf isa, whole, holds, held => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    obtain ⟨wf, bf, sf⟩ := isf.sound shut takes sane good whole.1 (holds.part Part.function) (held.fewer fun _ => List.mem_append_left _)
    obtain ⟨wa, ba, sa⟩ := isa.sound shut takes sane good whole.2 (holds.part Part.argument) (held.fewer fun _ => List.mem_append_right _)
    refine ⟨by simp [Term.loose, wf, wa], .of fun _ is => is.elim bf.each ba.each, fun typed => ?_⟩
    obtain ⟨_, _, f_, a_, result⟩ := Defeq.app_inv typed
    exact result.symm.conv ((sf f_).app (sa a_))
  | .projection (owner := owner) (field := field) is, whole, holds, held => by
    obtain ⟨wo, bo, so⟩ := is.sound shut takes sane good whole (holds.part Part.of) (held.fewer fun _ => id)
    refine ⟨wo, .of fun _ is => is.elim (fun is => holds.backed.each (.inl is)) bo.each, fun typed => ?_⟩
    have stands := holds.backed.here (id := owner) (.inl rfl)
    rw [means_projection] at typed ⊢
    rw [means_projection]
    rcases stands.part field with none_ | reads
    · exact (untyped_is sane good (none_ _ ▸ typed)).elim
    · rw [reads] at typed ⊢
      rw [reads]; exact field_same sane good so typed
  | .beta, whole, holds, _ => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    refine ⟨Nat.le_zero.mp (Term.placed_loose (by simpa using whole.2) (by simp; omega)), .of fun _ is => (Term.placed_rests is).elim (fun is => holds.backed.each (.inl (.inr is))) fun ⟨_, among, is⟩ => holds.backed.each (.inr (List.mem_singleton.mp among ▸ is)), fun typed => ?_⟩
    rw [Term.placed_means whole.2]
    obtain ⟨_, _, f_, a_, _⟩ := Defeq.app_inv typed
    obtain ⟨_, _, body, same⟩ := Defeq.lam_inv f_
    have is := body.beta_inst ((same.forallE_inj sane good).1.conv a_)
    exact (is.left.uniqTy sane good typed).conv is
  | .zeta, whole, holds, _ => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    refine ⟨Nat.le_zero.mp (Term.placed_loose (by simpa using whole.1.2) (by simp; omega)), .of fun _ is => (Term.placed_rests is).elim (fun is => holds.backed.each (.inr (.inr is))) fun ⟨_, among, is⟩ => holds.backed.each (.inr (.inl (List.mem_singleton.mp among ▸ is))), fun typed => ?_⟩
    rw [Term.placed_means whole.1.2]
    obtain ⟨_, ⟨_, t_⟩, v_, b_, same⟩ := Defeq.letE_inv typed
    obtain ⟨_, r_⟩ := b_.regular
    exact same.symm.conv (.zeta t_ v_ r_ b_)
  | .delta (levels := levels) known long, _, holds, _ => by
    have closed := shut.values _ _ _ known rfl
    refine ⟨by rw [Term.given_loose, closed.whole], holds.backed.within fun _ is => .brings (.named rfl) (.value known rfl (Term.given_rests.mp is)), fun typed => ?_⟩
    have is := ((holds.backed.here rfl).value _ _ known rfl (levels.map (·.meant given_)) (by simpa using long)).wkClosed (Γ := Γ)
    rw [closed.means long]
    exact (is.left.uniqTy sane good typed).conv is
  | .iota (levels := levels) (names := names) known long case count rule, whole, holds, _ => by
    have closed := shut.rules _ _ _ known rfl _ (List.mem_of_getElem? rule)
    simp only [Term.applied_whole, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at whole
    refine ⟨?_, .of fun _ is => ?_, fun typed => ?_⟩
    · rw [Term.applied_whole, Term.given_loose]
      exact ⟨closed.whole, fun one among => (List.mem_append.mp among).elim (fun among => whole.2.1 _ (List.mem_of_mem_take among)) (whole.2.2.2.2 _)⟩
    · rcases Term.applied_rests.mp is with is | ⟨one, among, is⟩
      · exact holds.backed.brought (Term.applied_rests.mpr (.inl rfl)) (.rule known rfl (List.mem_of_getElem? rule) (Term.given_rests.mp is))
      · refine holds.backed.each (Term.applied_rests.mpr (.inr ?_))
        rcases List.mem_append.mp among with among | among
        · exact ⟨one, List.mem_append_left _ (List.mem_of_mem_take among), is⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Term.applied_rests.mpr (.inr ⟨one, List.mem_append_right _ among, is⟩)⟩
    · have stands := holds.backed.here (Term.applied_rests.mpr (.inl rfl))
      have long' : levels.length = names.length := by
        rw [Term.call_means] at typed; obtain ⟨_, head⟩ := appList_head typed
        simpa using stands.long _ known good _ _ head
      rw [Term.applied_means (f := Term.given ..), closed.means long']
      simp only [Term.call_means, List.map_append, List.map_cons, List.map_nil, List.map_take] at typed ⊢
      exact stands.iota _ _ known rfl good _ _ _ _ _ _ _ _ _ (by simpa using long) case (by simpa using count) rule typed
  | .field known long count at_, whole, holds, _ => by
    simp only [Term.loose, Term.applied_whole, List.mem_append, or_imp, forall_and] at whole
    refine ⟨whole.2.2 _ (List.mem_of_getElem? at_), holds.backed.within fun _ is => .named (.inr (Term.applied_rests.mpr (.inr ⟨_, List.mem_append_right _ (List.mem_of_getElem? at_), is⟩))), fun typed => ?_⟩
    obtain ⟨_, single⟩ := (holds.backed.here (.inl rfl)).single _ known
    simp only [means_projection, Term.call_means, List.map_append] at typed ⊢
    exact single.field good _ _ _ _ _ _ (by simpa using long) (by simpa using count) (by rw [List.getElem?_map, at_]; rfl) typed
  | .lifted known made long at_, whole, holds, _ => holds.backed.quotient known rfl made long at_ good whole
  | .induced known made long at_, whole, holds, _ => holds.backed.quotient known rfl made long at_ good whole
  | .joined known, _, holds, _ => by
    refine ⟨rfl, holds.backed.within fun _ is => .named (.inr is), fun typed => ?_⟩
    exact (holds.backed.here (.inl (.inl rfl))).joined _ known rfl good _ _ _ _ typed
  | .compared (one := one) (other := other) known truths, _, holds, _ => by
    obtain ⟨yes_, no_⟩ := shut.truths _ _ truths
    refine ⟨by split <;> simp [yes_.whole, no_.whole], .of fun _ is => holds.backed.brought (.inl (.inl rfl)) (.truths known rfl truths (by split at is; exact .inl is; exact .inr is)), fun typed => ?_⟩
    exact (holds.backed.here (.inl (.inl rfl))).compared _ _ _ known rfl truths good _ _ _ _ typed _ _
  | .none known is, _, holds, _ => by
    obtain ⟨⟨_, zero, _, _, is_zero, _⟩, _⟩ := shut.counting _ known
    refine ⟨by rw [is_zero]; rfl, .of fun _ among => holds.backed.each ((Term.count_rests is known).mpr (.inr (.inl (by rw [is_zero] at among ⊢; exact among)))), fun typed => ?_⟩
    rw [← (holds.backed.counted (Γ := Γ) shut known (fun _ among => (Term.count_rests is known).mpr (.inl among)) 0).1, ← Term.count_means is]; exact typed
  | .next (n := count) known is smaller, _, holds, _ => by
    obtain ⟨⟨_, _, successor, _, _, is_successor⟩, _⟩ := shut.counting _ known
    refine ⟨by simp [Term.loose, is_successor, (Term.count_whole smaller).1], .of fun _ among => holds.backed.each ((Term.count_rests is known).mpr ?_), fun typed => ?_⟩
    · exact among.elim (fun among => .inr (.inr (by rw [is_successor] at among ⊢; exact among))) (Term.count_rests smaller known).mp
    · rw [means_apply, Term.count_means smaller, ← (holds.backed.counted (Γ := Γ) shut known (fun _ among => (Term.count_rests is known).mpr (.inl among)) count).2.1, ← Term.count_means is]; exact typed
  | .first known is, _, holds, _ => by
    obtain ⟨⟨_, zero, _, _, is_zero, _⟩, _⟩ := shut.counting _ known
    have rests : ∀ id, _ → Backed ℓ E M world (.constant id []) := fun id among => holds.backed.brought (one := zero) (id := id) (by rw [is_zero]; rfl) (.counts known (.inr (.inl (by rw [is_zero]; rfl))) among)
    have backed : Backed ℓ E M world _ := .of fun _ among => rests _ ((Term.count_rests is known).mp among)
    refine ⟨(Term.count_whole is).1, backed, fun typed => ?_⟩
    rw [Term.count_means is, (backed.counted (Γ := Γ) shut known (fun _ among => (Term.count_rests is known).mpr (.inl among)) 0).1]; exact typed
  | .successor (n := count) known is smaller, _, holds, _ => by
    obtain ⟨⟨_, _, successor, _, _, is_successor⟩, _⟩ := shut.counting _ known
    have backed : Backed ℓ E M world _ := .of fun _ among => holds.backed.each (.inr ((Term.count_rests smaller known).mpr ((Term.count_rests is known).mp among)))
    refine ⟨(Term.count_whole is).1, backed, fun typed => ?_⟩
    rw [Term.count_means is, (backed.counted (Γ := Γ) shut known (fun _ among => (Term.count_rests is known).mpr (.inl among)) count).2.1, ← Term.count_means smaller]; exact typed
  | .shortcut (result := result) known counts a b gives, _, holds, _ => by
    have rests {term : Term} (among : term ∈ [_, _, _, _, _]) {id : Int} (is : term.rests world id) := holds.backed.brought (.inl (.inl rfl)) (.shortcut known counts among is)
    have literal {t : Term} {count : Nat} (is : t.count = some count) : Backed ℓ E M world t := .of fun _ among => holds.backed.each (.inl (.inr ((Term.count_rests a counts).mpr ((Term.count_rests is counts).mp among))))
    obtain ⟨_, yes_, no_⟩ := shut.counting _ counts
    have both : result.loose = 0 ∧ Backed ℓ E M world result := by
      rcases gives.is with ⟨_, is⟩ | rfl | rfl | ⟨_, _, _, _, signs, is, same⟩
      · exact ⟨(Term.count_whole is).1, literal is⟩
      · exact ⟨yes_.whole, .of fun _ is => rests (by simp) is⟩
      · exact ⟨no_.whole, .of fun _ is => rests (by simp) is⟩
      · obtain ⟨natural_, negative_⟩ := shut.signs _ _ signs
        rcases same with rfl | rfl
        · exact ⟨by simp [Term.loose, natural_.whole, (Term.count_whole is).1], .of fun _ among => among.elim (fun is => holds.backed.brought (.inl (.inl rfl)) (.signs known signs (.inl is))) fun among => (literal is).each among⟩
        · exact ⟨by simp [Term.loose, negative_.whole, (Term.count_whole is).1], .of fun _ among => among.elim (fun is => holds.backed.brought (.inl (.inl rfl)) (.signs known signs (.inr is))) fun among => (literal is).each among⟩
    refine ⟨both.1, both.2, fun typed => ?_⟩
    rw [means_apply, means_apply, Term.count_means a, Term.count_means b] at typed ⊢
    exact (holds.backed.here (.inl (.inl rfl))).shortcut _ _ known counts good _ _ _ _ _ gives typed _ _
  | .expanded known plain typed is lies sort level, whole, holds, held => by
    obtain ⟨one_, wt, rt, bt⟩ := typed.sound shut takes sane good holds
    obtain ⟨wp, bp, sp⟩ := is.sound shut takes sane good wt (holds.within rt bt) (held.within fun _ is => .named (Term.applied_frees.mpr ((Term.applied_frees.mp is).imp (by simp [Term.frees]) fun ⟨one, among, is⟩ => ⟨one, List.mem_append_left _ among, is⟩)))
    have owns := bp.here (Term.applied_rests.mpr (.inl rfl))
    obtain ⟨_, single⟩ := owns.single _ known
    refine ⟨?_, .of fun _ is => ?_, fun typed => ?_⟩
    · rw [Term.applied_whole] at wp ⊢
      exact ⟨rfl, fun one among => (List.mem_append.mp among).elim (wp.2 one) fun among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact whole⟩
    · rcases Term.applied_rests.mp is with is | ⟨one, among, is⟩
      · exact bp.brought (Term.applied_rests.mpr (.inl rfl)) (by rw [show _ = _ from is]; exact .case known)
      · rcases List.mem_append.mp among with among | among
        · exact bp.each (Term.applied_rests.mpr (.inr ⟨one, among, is⟩))
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
          exact is.elim (fun is => bp.each (Term.applied_rests.mpr (.inl is))) holds.backed.each
    · obtain ⟨_, t_⟩ := one_.regular
      have type_ := sp t_
      rw [Term.call_means] at type_
      have is := single.eta plain (fun zero => level ((single.ranks world .same _ _ _ _ _ lies sort).then zero.given)) good _ _ _ (single.long good _ _ _ type_.right) (.defeqDF type_ one_)
      rw [Term.call_means, List.map_append, List.map_map]
      exact (is.left.uniqTy sane good typed).conv is
  | .only (facts := facts) (levels := levels) (parameters := parameters) known k case_ typed is reached made same, whole, holds, held => by
    obtain ⟨one_, wt, rt, bt⟩ := typed.sound shut takes sane good holds
    have ht := holds.within rt bt
    obtain ⟨_, bp, sp⟩ := is.sound shut takes sane good wt ht (ht.held.within reached)
    have owns : ((Term.constant facts.of levels).applied parameters).rests world facts.of := Term.applied_rests.mpr (.inl rfl)
    have hc : Holds E M world given_ Γ free h _ := ⟨fun id _ => takes _ _ _ known rfl k id, held⟩
    obtain ⟨case_, wc, rc, bc⟩ := made.sound shut takes sane good hc
    refine ⟨made.whole, hc.backed, fun typed => ?_⟩
    obtain ⟨_, t_⟩ := one_.regular
    obtain ⟨_, c_⟩ := case_.regular
    have type_ := sp t_
    rw [Term.call_means] at type_
    obtain rfl := (bp.here owns).proofs _ _ _ known rfl k rfl good _ _ _ type_.right
    have types := same.sound shut takes sane good wc wt (hc.within rc bc) ht c_ t_
    exact (one_.uniqTy sane good typed).conv (.proofIrrel t_ one_ (.defeqDF types case_))
/-- Two terms of types that the rules make equal are equal, at the type of the first. -/
theorem Equal.sound (shut : world.Shut) (takes : Takes ℓ E M world) (sane : E ⊢ ok) {h : Hypotheses} {n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {one other : Term} :
    Equal world h one other → one.loose = 0 → other.loose = 0 → Holds E M world given_ Γ free h one → Holds E M world given_ Γ free h other → ∀ {A B}, E[Γ] ⊢ one.means M given_ free : A → E[Γ] ⊢ other.means M given_ free : B →
      E[Γ] ⊢ one.means M given_ free ≡ other.means M given_ free : A
  | .here _, _, _, _, _, _, _, typed, _ => typed
  | .turned is, whole, whole', holds, holds', _, _, typed, typed' =>
    have same := is.sound shut takes sane good whole' whole holds' holds typed' typed
    (same.right.uniqTy sane good typed).conv same.symm
  | .computed reached is rest, whole, whole', holds, holds', _, _, typed, typed' =>
    have middle := holds.held.within reached
    let ⟨wn, bn, same⟩ := is.sound shut takes sane good whole holds middle
    (same typed).trans (rest.sound shut takes sane good wn whole' ⟨bn, middle⟩ holds' (same typed).right typed')
  | .sort same, _, _, _, _, _, _, typed, _ => by rw [means_sort, means_sort, ← same.meant]; exact typed
  | .constant (levels := levels) (others := others) (key := key) long each, _, _, _, _, _, _, typed, _ => by
    have : (Term.constant key levels).means M given_ free = (Term.constant key others).means M given_ free := by
      refine congrArg (fun levels => (M.constant key levels).wkClosed) (List.ext_getElem (by simpa using long) fun place low low' => ?_)
      simp only [List.length_map] at low low'
      simpa using (each place _ _ (List.getElem?_eq_getElem low) (List.getElem?_eq_getElem low')).meant given_
    rw [← this]; exact typed
  | .apply isf isa, whole, whole', holds, holds', _, _, typed, typed' => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole whole'
    obtain ⟨t, t', f_, a_, result⟩ := Defeq.app_inv typed
    obtain ⟨s, s', f_', a_', _⟩ := Defeq.app_inv typed'
    have sf := isf.sound shut takes sane good whole.1 whole'.1 (holds.part Part.function) (holds'.part Part.function) f_ f_'
    have sa := isa.sound shut takes sane good whole.2 whole'.2 (holds.part Part.argument) (holds'.part Part.argument) a_ a_'
    exact result.symm.conv (sf.app sa)
  | .projection (owner := owner) (owner' := owner') (field := field) is, whole, whole', holds, holds', _, _, typed, typed' => by
    have stands := holds.backed.here (id := owner) (.inl rfl)
    have stands' := holds'.backed.here (id := owner') (.inl rfl)
    rw [means_projection] at typed typed'
    rcases stands.part field with none_ | reads
    · exact (untyped_is sane good (none_ _ ▸ typed)).elim
    rcases stands'.part field with none_ | reads'
    · exact (untyped_is sane good (none_ _ ▸ typed')).elim
    rw [means_projection, means_projection, reads, reads']
    rw [reads] at typed; rw [reads'] at typed'
    obtain ⟨_, of_'⟩ := field_of sane good typed'
    exact field_same sane good (fun of_ => is.sound shut takes sane good whole whole' (holds.part Part.of) (holds'.part Part.of) of_ of_') typed
  | .lambda (domain := domain) (domain' := domain') (body := body) (body' := body') (key := key) isd fresh isb, whole, whole', holds, holds', _, _, typed, typed' => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole whole'
    have apart : key ∉ body.frees := fresh.unnamed (by simp)
    have apart' : key ∉ body'.frees := fresh.unnamed (by simp)
    rw [means_lambda apart] at typed; rw [means_lambda apart'] at typed'
    obtain ⟨b, ⟨_, d_⟩, b_, same⟩ := Defeq.lam_inv typed
    obtain ⟨b', ⟨_, d_'⟩, b_', _⟩ := Defeq.lam_inv typed'
    have hd := holds.part Part.lambda_domain
    have sd := isd.sound shut takes sane good whole.1 whole'.1 hd (holds'.part Part.lambda_domain) d_ d_'
    have inner := isb.sound shut takes sane (good.snoc ⟨_, d_⟩) (Nat.le_zero.mp (Term.placed_loose (by simp [Term.loose]) (by simp; omega))) (Nat.le_zero.mp (Term.placed_loose (by simp [Term.loose]) (by simp; omega)))
      (Holds.entering fresh (by simp) whole.1 d_ hd (holds.part Part.lambda_body)) (Holds.entering fresh (by simp) whole.1 d_ hd (holds'.part Part.lambda_body)) b_ (sd.symm.snocConv b_')
    rw [means_lambda apart, means_lambda apart']
    exact same.symm.conv (TypeEq.lam_congr (.ofDefEq sd) inner)
  | .pi (domain := domain) (domain' := domain') (body := body) (body' := body') (key := key) isd fresh isb, whole, whole', holds, holds', _, _, typed, typed' => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole whole'
    have apart : key ∉ body.frees := fresh.unnamed (by simp)
    have apart' : key ∉ body'.frees := fresh.unnamed (by simp)
    rw [means_pi apart] at typed; rw [means_pi apart'] at typed'
    obtain ⟨⟨_, d_⟩, ⟨_, b_⟩⟩ := Defeq.forallE_inv typed
    obtain ⟨⟨_, d_'⟩, ⟨_, b_'⟩⟩ := Defeq.forallE_inv typed'
    have hd := holds.part Part.pi_domain
    have sd := isd.sound shut takes sane good whole.1 whole'.1 hd (holds'.part Part.pi_domain) d_ d_'
    have inner := isb.sound shut takes sane (good.snoc ⟨_, d_⟩) (Nat.le_zero.mp (Term.placed_loose (by simp [Term.loose]) (by simp; omega))) (Nat.le_zero.mp (Term.placed_loose (by simp [Term.loose]) (by simp; omega)))
      (Holds.entering fresh (by simp) whole.1 d_ hd (holds.part Part.pi_body)) (Holds.entering fresh (by simp) whole.1 d_ hd (holds'.part Part.pi_body)) b_ (sd.symm.snocConv b_')
    rw [means_pi apart, means_pi apart']
    have is := Defeq.forallEDF sd inner (sd.snocConv inner)
    exact (is.left.uniqTy sane good typed).conv is
  | .proofs proposition isone isother same, _, _, holds, holds', _, _, typed, _ => by
    obtain ⟨one_, wt, rt, bt⟩ := isone.sound shut takes sane good holds
    obtain ⟨other_, wt', rt', bt'⟩ := isother.sound shut takes sane good holds'
    obtain ⟨_, t_⟩ := one_.regular
    obtain ⟨_, t_'⟩ := other_.regular
    have prop := proposition.sound shut takes sane good (holds.within rt bt)
    have types := same.sound shut takes sane good wt wt' (holds.within rt bt) (holds'.within rt' bt') t_ t_'
    have is := Defeq.proofIrrel prop one_ (.defeqDF types.symm other_)
    exact (one_.uniqTy sane good typed).conv is
  | .function (other := other) (type := type) (domain := domain) (body := body) (domain' := domain') (result := result) (key := key) isother is reached isd fresh isb, whole, whole', holds, holds', _, _, typed, _ => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    have apart : key ∉ body.frees := fresh.unnamed (by simp)
    have apart' : key ∉ other.frees := fresh.unnamed (by simp)
    rw [means_lambda apart] at typed
    obtain ⟨b, ⟨_, d_⟩, b_, same⟩ := Defeq.lam_inv typed
    obtain ⟨other_, wt, rt, bt⟩ := isother.sound shut takes sane good holds'
    obtain ⟨_, t_⟩ := other_.regular
    have ht := holds'.within rt bt
    obtain ⟨wp, bp, sp⟩ := is.sound shut takes sane good wt ht (ht.held.within reached)
    simp only [Term.loose, Nat.max_eq_zero_iff] at wp
    have type_ := sp t_
    have hp := ht.within reached bp
    have hd := holds.part Part.lambda_domain
    obtain ⟨⟨_, d_'⟩, _⟩ := Defeq.forallE_inv type_.right
    have sd := isd.sound shut takes sane good whole.1 wp.1 hd (hp.part Part.pi_domain) d_ d_'
    have function_ := Defeq.defeqDF type_ other_
    obtain ⟨_, ⟨_, r_⟩⟩ := Defeq.forallE_inv type_.right
    have pis := Defeq.forallEDF sd.symm r_ (sd.symm.snocConv r_)
    have function_ := Defeq.defeqDF pis function_
    have r_ := sd.symm.snocConv r_
    have applied := (function_.wk (domain.means M given_ free)).app d_.varLast
    have fresh' : Fresh h key domain [.apply other (.bound 0)] := ⟨fun term among => by
      rcases List.mem_cons.mp among with rfl | among
      · exact fresh.apart _ (by simp)
      · cases List.mem_singleton.mp among
        exact fun one reached => fresh.apart other (by simp) one (reached.part fun _ => by simp [Term.frees])⟩
    have inner := isb.sound shut takes sane (good.snoc ⟨_, d_⟩) (Nat.le_zero.mp (Term.placed_loose (by simp [Term.loose]) (by simp; omega))) (by simp [Term.loose, whole'])
      (Holds.entering fresh (by simp) whole.1 d_ hd (holds.part Part.lambda_body)) (by simpa [Term.placed, Term.placed_same (Nat.le_of_eq whole')] using Holds.entering fresh' (by simp) whole.1 d_ hd (holds'.part (one := .apply other (.bound 0)) ⟨fun _ => by simp [Term.frees], fun _ => by simp [Term.rests]⟩))
      b_ (by rw [means_apply, Term.wk_means apart' whole']; simpa [Term.means, Term.meant, Kernel.entering] using applied)
    rw [means_apply, Term.wk_means apart' whole'] at inner
    have last : (Term.free key).means M given_ (Kernel.entering free key) = .var (Fin.last n) := by simp [Term.means, Term.meant, Kernel.entering]
    rw [last] at inner
    rw [means_lambda apart]
    refine same.symm.conv ((TypeEq.lam_congr (.ofDefEq d_) inner).trans ?_)
    have eta := Defeq.eta d_ r_ (d_.wk _) (by
      have deeper := function_.wk (domain.means M given_ free)
      rwa [show (Expr.forallE (domain.means M given_ free) _).wk = _ from Expr.wkFrom_forallE (Nat.le_refl n) _ _] at deeper) function_
    exact (eta.left.uniqTy sane good (TypeEq.lam_congr (.ofDefEq d_) inner).right).conv eta
  | .structure (single := single) (parameters := parameters) (fields := fields) (levels := levels) (other := other) (owner := owner) known plain long count isone isother same each, whole, whole', holds, holds', _, _, typed, typed' => by
    obtain ⟨one_, wt, rt, bt⟩ := isone.sound shut takes sane good holds
    obtain ⟨other_, wt', rt', bt'⟩ := isother.sound shut takes sane good holds'
    obtain ⟨_, t_⟩ := one_.regular
    obtain ⟨_, t_'⟩ := other_.regular
    have types := same.sound shut takes sane good wt wt' (holds.within rt bt) (holds'.within rt' bt') t_ t_'
    have other_ := Defeq.defeqDF types.symm other_
    have owns : Backed ℓ E M world (.constant owner []) := holds.backed.brought (Term.applied_rests.mpr (.inl rfl)) (.owner known rfl)
    obtain ⟨level, stands⟩ := (owns.here rfl).single _ known
    simp only [Term.call_means, List.map_append] at typed one_ ⊢
    have made := stands.case_ good _ _ _ _ (by simpa using long) (by simpa using count) one_
    have type_ := one_.uniqTy sane good made
    have other_ := type_.conv other_
    obtain ⟨_, call_⟩ := made.regular
    refine (made.uniqTy sane good typed).conv ?_
    by_cases zero : level.Same .zero
    · obtain rfl := stands.proof zero good _ _ _ call_
      exact .proofIrrel call_ made other_
    · have eta := stands.eta plain zero good _ _ _ (by simpa using long) other_
      refine Defeq.trans ?_ eta.symm
      refine appList_congruent sane good ?_ (appList_head made).choose_spec made
      rw [List.forall₂_iff_get]
      refine ⟨by simp [count], fun place low low' => ?_⟩
      by_cases early : place < parameters.length
      · obtain ⟨T, is⟩ := appList_each made _ (List.getElem_mem low)
        refine ⟨T, ?_⟩
        · simp only [List.get_eq_getElem]; rw [List.getElem_append_left (by simpa using early), List.getElem_append_left (by simpa using early)]
          rw [List.getElem_append_left (by simpa using early)] at is; exact is
      · obtain ⟨T, is⟩ := appList_each made _ (List.getElem_mem low)
        obtain ⟨_, is'⟩ := appList_each eta.right _ (List.getElem_mem low')
        simp only [List.length_append, List.length_map] at low
        have far : place - parameters.length < fields.length := by omega
        have field_is := List.getElem?_eq_getElem far
        rw [List.getElem_append_right (by simp; omega)] at is is'
        simp only [List.length_map, List.getElem_map, List.getElem_range] at is is'
        refine ⟨T, ?_⟩
        · simp only [List.get_eq_getElem]; rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.getElem_map, List.getElem_range]
          have among := List.getElem_mem far
          refine (each _ _ field_is).sound shut takes sane good ((Term.applied_whole.mp whole).2 _ (List.mem_append_right _ among)) whole'
            (holds.part ⟨fun _ is => Term.applied_frees.mpr (.inr ⟨_, List.mem_append_right _ among, is⟩), fun _ is => Term.applied_rests.mpr (.inr ⟨_, List.mem_append_right _ among, is⟩)⟩)
            ⟨.of fun _ is => is.elim (fun is => is ▸ owns) holds'.backed.each, holds'.held.fewer fun _ => id⟩ is is'
  | .fieldless known plain empty isone isother same is reached, whole, whole', holds, holds', _, _, typed, _ => by
    obtain ⟨one_, wt, rt, bt⟩ := isone.sound shut takes sane good holds
    obtain ⟨other_, wt', rt', bt'⟩ := isother.sound shut takes sane good holds'
    obtain ⟨_, t_⟩ := one_.regular
    obtain ⟨_, t_'⟩ := other_.regular
    have ht := holds.within rt bt
    have types := same.sound shut takes sane good wt wt' ht (holds'.within rt' bt') t_ t_'
    obtain ⟨_, bp, sp⟩ := is.sound shut takes sane good wt ht (ht.held.within reached)
    have type_ := sp t_
    obtain ⟨level, stands⟩ := (bp.here (Term.applied_rests.mpr (.inl rfl))).single _ known
    rw [Term.call_means] at type_
    refine (one_.uniqTy sane good typed).conv (.defeqDF type_.symm ?_)
    have one_ := Defeq.defeqDF type_ one_
    have other_ := Defeq.defeqDF type_ (.defeqDF types.symm other_)
    by_cases zero : level.Same .zero
    · obtain rfl := stands.proof zero good _ _ _ type_.right
      exact .proofIrrel type_.right one_ other_
    · have long := stands.long good _ _ _ type_.right
      have a := stands.eta plain zero good _ _ _ long one_
      have b := stands.eta plain zero good _ _ _ long other_
      rw [empty] at a b
      exact a.trans b.symm
/-- A field's type as its case gives it, read. -/
theorem Fielded.sound (shut : world.Shut) (takes : Takes ℓ E M world) (sane : E ⊢ ok) {h : Hypotheses} {n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {owner : Int} {of : Term} {proof proof' : Prop} (less : proof' → proof) {done left : Nat} {type result : Term} :
    Fielded world h owner of proof done left type result → type.loose = 0 → Holds E M world given_ Γ free h type → of.loose = 0 → Holds E M world given_ Γ free h of → Backed ℓ E M world (.constant owner []) →
      Unfolds E Γ (fun done => M.projection owner (done + 1) (of.means M given_ free)) proof' done left (type.means M given_ free) (result.means M given_ free) ∧ result.loose = 0 ∧ (∀ id ∈ result.frees, id ∈ type.frees ∨ id ∈ of.frees) ∧ Backed ℓ E M world result
  | .here proposition, whole, holds, _, _, _ => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    exact ⟨.here fun is => (proposition (less is)).sound shut takes sane good (holds.part Part.pi_domain), whole.1, fun _ is => .inl (List.mem_append_left _ is), holds.backed.part Part.pi_domain⟩
  | .later (body := body) (done := done) proposition next, whole, holds, whole', holds', owns => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    have frees {id : Int} (is : id ∈ (body.placed [.projection owner (done + 1) of] 0).frees) := Term.placed_frees is
    have inner : Holds E M world given_ Γ free h (body.placed [.projection owner (done + 1) of] 0) := by
      refine ⟨.of fun _ is => (Term.placed_rests is).elim (holds.backed.part Part.pi_body).each fun ⟨_, among, is⟩ => ?_, fun id type reached is => ?_⟩
      · cases List.mem_singleton.mp among; exact is.elim (fun is => is ▸ owns) holds'.backed.each
      · suffices Reached h _ id ∨ Reached h of id from this.elim (holds.held id type · is) (holds'.held id type · is)
        clear is
        induction reached with
        | named is => exact (frees is).imp (fun is => .named (List.mem_append_right _ is)) fun ⟨_, among, is⟩ => .named (by cases List.mem_singleton.mp among; exact is)
        | typed _ is among ih => exact ih.imp (.typed · is among) (.typed · is among)
    obtain ⟨unfolds, wr, fr, br⟩ := next.sound shut takes sane good less (Nat.le_zero.mp (Term.placed_loose (by simpa [Term.loose] using whole') (by simp; omega))) inner whole' holds' owns
    rw [Term.placed_means (v := .projection owner (done + 1) of) whole'] at unfolds
    refine ⟨.later (fun is => ?_) unfolds, wr, fun id is => (fr id is).elim (fun is => (frees is).imp (List.mem_append_right _) fun ⟨_, among, is⟩ => by cases List.mem_singleton.mp among; exact is) .inr, br⟩
    by_cases bound : 0 < body.loose
    · exact .inr ((proposition (less is) bound).sound shut takes sane good (holds.part Part.pi_domain))
    · exact .inl ⟨body.means M given_ free, by rw [Term.means, Term.meant_wk]; exact Term.meant_congr (fun _ _ => rfl) (by omega)⟩
/-- What the rules give a type has it, and the type names no variable the term does not reach. -/
theorem Typed.sound (shut : world.Shut) (takes : Takes ℓ E M world) (sane : E ⊢ ok) {h : Hypotheses} {n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {t type : Term} :
    Typed world h t type → Holds E M world given_ Γ free h t → E[Γ] ⊢ t.means M given_ free : type.means M given_ free ∧ type.loose = 0 ∧ (∀ id ∈ type.frees, Reached h t id) ∧ Backed ℓ E M world type
  | .free known, holds =>
    let ⟨whole, typed, backed⟩ := holds.held _ _ (.named (by simp [Term.frees])) known
    ⟨typed, whole, fun _ is => .typed (.named (by simp [Term.frees])) known is, backed⟩
  | .sort, _ => ⟨.sortDF, rfl, by simp [Term.frees], .of fun _ => False.elim⟩
  | .constant (levels := levels) known long, holds => by
    have closed := shut.types _ _ known
    refine ⟨?_, by rw [Term.given_loose, closed.whole], by simp [Term.given_frees, closed.bare], holds.backed.within fun _ is => .brings (.named rfl) (.type known (Term.given_rests.mp is))⟩
    rw [closed.means long]
    exact ((holds.backed.here rfl).type _ known _ (by simpa using long)).wkClosed
  | .apply (function := f) (argument := a) (domain := domain) (body := body) isf is reached isa same, holds => by
    obtain ⟨f_, wf, rf, bf⟩ := isf.sound shut takes sane good (holds.part Part.function)
    obtain ⟨a_, wa, ra, ba⟩ := isa.sound shut takes sane good (holds.part Part.argument)
    have hf := (holds.part Part.function).within rf bf
    obtain ⟨wp, bp, sp⟩ := is.sound shut takes sane good wf hf (hf.held.within reached)
    have hr : Holds E M world given_ Γ free h _ := ⟨bp, hf.held.within reached⟩
    obtain ⟨_, t_⟩ := f_.regular
    have type_ := sp t_
    simp only [Term.loose, Nat.max_eq_zero_iff] at wp
    obtain ⟨⟨_, d_⟩, _⟩ := Defeq.forallE_inv type_.right
    obtain ⟨_, g_⟩ := a_.regular
    have sd := same.sound shut takes sane good wa wp.1 ((holds.part Part.argument).within ra ba) (hr.part Part.pi_domain) g_ d_
    refine ⟨?_, Nat.le_zero.mp (Term.placed_loose (by simpa using isa.whole) (by simp; omega)), fun id is => ?_, .of fun _ is => (Term.placed_rests is).elim (hr.backed.part Part.pi_body).each fun ⟨_, among, is⟩ => (holds.backed.part Part.argument).each (List.mem_singleton.mp among ▸ is)⟩
    · rw [Term.placed_means isa.whole]
      exact (Defeq.defeqDF type_ f_).app (.defeqDF sd a_)
    · rcases Term.placed_frees is with is | ⟨_, among, is⟩
      · exact ((reached id (List.mem_append_right _ is)).within rf).part fun _ is => List.mem_append_left _ is
      · exact .named (List.mem_append_right _ (List.mem_singleton.mp among ▸ is))
  | .lambda (domain := domain) (body := body) (key := key) (type := type) isd is fresh isb, holds => by
    have hd := holds.part Part.lambda_domain
    have d_ := lies (isd.sound shut takes sane good hd) hd (is.sound shut takes sane good)
    obtain ⟨b_, wb, rb, bb⟩ := isb.sound shut takes sane (good.snoc ⟨_, d_⟩) (Holds.entering fresh (by simp) isd.whole d_ hd (holds.part Part.lambda_body))
    refine ⟨?_, ?_, fun id among => ?_, .of fun _ is => is.elim hd.backed.each fun is => bb.each (Term.enclosed_rests.mp is)⟩
    · rw [means_lambda (fresh.unnamed (by simp))]
      rw [show (Term.pi domain (type.enclosed key false 0)).means M given_ free = .forallE (domain.means M given_ free) (type.means M given_ (entering free key)) from congrArg _ (Term.enclosed_means wb)]
      exact TypeEq.lam_congr (.ofDefEq d_) b_
    · have := Term.enclosed_loose (key := key) (Nat.le_zero.mpr wb); simp [Term.loose, isd.whole]; omega
    · rcases List.mem_append.mp among with among | among
      · exact .named (List.mem_append_left _ among)
      · obtain ⟨among, apart⟩ := Term.enclosed_frees among
        obtain ⟨_, inside⟩ := ((rb id among).leaving fresh (by simp)).resolve_left apart
        exact inside.elim (·.part fun _ is => List.mem_append_right _ is) (·.part fun _ is => List.mem_append_left _ is)
  | .pi (domain := domain) (body := body) (key := key) isd is fresh isb is' same, holds => by
    have hd := holds.part Part.pi_domain
    have d_ := lies (isd.sound shut takes sane good hd) hd (is.sound shut takes sane good)
    have hb := Holds.entering fresh (by simp) isd.whole d_ hd (holds.part Part.pi_body)
    have b_ := lies (isb.sound shut takes sane (good.snoc ⟨_, d_⟩) hb) hb (is'.sound shut takes sane (good.snoc ⟨_, d_⟩))
    refine ⟨?_, rfl, by simp [Term.frees], .of fun _ => False.elim⟩
    rw [means_pi (fresh.unnamed (by simp)), means_sort, same.meant]
    exact .forallEDF d_ b_ b_
  | .letIn (type := type) (value := value) (body := body) ist is isv same isb, holds => by
    have ht := holds.part Part.let_type
    have hv := holds.part Part.let_value
    have t_ := lies (ist.sound shut takes sane good ht) ht (is.sound shut takes sane good)
    obtain ⟨v_, wv, rv, bv⟩ := isv.sound shut takes sane good hv
    obtain ⟨_, g_⟩ := v_.regular
    have v_ := Defeq.defeqDF (same.sound shut takes sane good wv ist.whole (hv.within rv bv) ht g_ t_) v_
    have parts : (body.placed [value] 0).Part world (.letIn type value body) := ⟨fun _ is => (Term.placed_frees is).elim (List.mem_append_right _) fun ⟨_, among, is⟩ => List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mp among ▸ is)),
      fun _ is => (Term.placed_rests is).elim (.inr ∘ .inr) fun ⟨_, among, is⟩ => .inr (.inl (List.mem_singleton.mp among ▸ is))⟩
    obtain ⟨b_, wb, rb, bb⟩ := isb.sound shut takes sane good (holds.part parts)
    obtain ⟨_, r_⟩ := b_.regular
    refine ⟨?_, wb, fun id is => (rb id is).part parts.1, bb⟩
    rw [Term.placed_means isv.whole] at b_
    exact (Defeq.zeta t_ v_ r_ b_).left
  | .number (n := count) is known, holds => by
    obtain ⟨_, number⟩ := shut.number known
    have rests : ∀ id, _ → _ := fun id among => (Term.count_rests is known (id := id)).mpr (.inl among)
    refine ⟨?_, by rw [number]; rfl, by simp [number, Term.frees], .of fun _ among => holds.backed.each (rests _ (by rw [number] at among ⊢; exact among))⟩
    rw [Term.count_means is]; exact (holds.backed.counted shut known rests count).2.2
  | .text (value := value) known, holds => by
    obtain ⟨id, rfl⟩ := shut.text _ known
    refine ⟨?_, rfl, by simp [Term.frees], .of fun _ among => holds.backed.each ⟨_, known, among⟩⟩
    rw [show (Term.constant id []).means M given_ free = _ from Term.meant_closed (free' := fun _ => .prop) (bound' := fun _ => .prop) rfl rfl]
    exact ((holds.backed.here ⟨_, known, rfl⟩).texts known given_ value).wkClosed
  | .field (place := place) (of := of) (owner := owner) (levels := levels) (parameters := parameters) (single := single) isof is reached known long lies sort fielded, holds => by
    have ho := holds.part Part.of
    obtain ⟨of_, wt, rt, bt⟩ := isof.sound shut takes sane good ho
    have ht := ho.within rt bt
    have held := ht.held.within reached
    obtain ⟨wp, bp, sp⟩ := is.sound shut takes sane good wt ht held
    obtain ⟨_, t_⟩ := of_.regular
    have type_ := sp t_
    have own : Backed ℓ E M world (.constant owner []) := bp.each (Term.applied_rests.mpr (.inl rfl))
    obtain ⟨level, stands⟩ := (own.here rfl).single _ known
    obtain ⟨closed, declared, there, count⟩ := shut.singles _ _ known
    have levels_long : levels.length = single.levels.length := by
      obtain ⟨_, head⟩ := lies.applied_head
      cases head with
      | constant known' long => rw [there] at known'; cases known'; exact long.trans count
      | number is => simp [Term.count] at is
    have whole_parameters := (Term.applied_whole.mp wp).2
    let start := ((single.type.given single.levels levels).under single.parameters).placed parameters 0
    have whole : start.loose = 0 := Nat.le_zero.mp (Term.placed_loose whole_parameters (by have := Term.under_loose (t := single.type.given single.levels levels) (count := single.parameters) (depth := 0) (by rw [Term.given_loose, closed.whole]); omega))
    have frees : ∀ id ∈ start.frees, id ∈ ((Term.constant owner levels).applied parameters).frees := fun id is => (Term.placed_frees is).elim (fun is => by have := Term.under_frees is; simp [Term.given_frees, closed.bare] at this) fun is => Term.applied_frees.mpr (.inr is)
    have hs : Holds E M world given_ Γ free h start := ⟨.of fun _ is => (Term.placed_rests is).elim (fun is => bp.brought (Term.applied_rests.mpr (.inl rfl)) (.fields known (Term.given_rests.mp (Term.under_rests is)))) fun is => bp.each (Term.applied_rests.mpr (.inr is)), held.fewer frees⟩
    obtain ⟨unfolds, wr, fr, br⟩ := fielded.sound shut takes sane good (proof' := level.Same .zero) (fun zero => (stands.ranks world .same _ _ _ _ _ lies sort).then zero.given) whole hs isof.whole ho own
    refine ⟨?_, wr, fun _ is => (fr _ is).elim (fun is => Reached.part (one := of) (other := .projection owner (place + 1) of) (fun _ among => among) ((reached _ (frees _ is)).within rt)) fun is => .named is, br⟩
    rw [Term.call_means] at type_
    refine stands.unfolds good _ _ _ _ _ (by simpa using long) (.defeqDF type_ of_) ?_
    have begins : start.means M given_ free = (single.type.under single.parameters).meant M (by_name single.levels (levels.map (·.meant given_))) (fun _ => .prop) (put 0 (parameters.map (·.means M given_ free)) fun _ => .prop) := by
      rw [Term.means, Term.placed_meant whole_parameters, Term.given_under, Term.given_meant (fun name is => closed.own name (Term.under_parameters is)) levels_long]
      exact Term.meant_congr (fun id is => by have := Term.under_frees is; simp [closed.bare] at this) fun _ _ => rfl
    rw [← begins]; exact unfolds
theorem Proposition.sound (shut : world.Shut) (takes : Takes ℓ E M world) (sane : E ⊢ ok) {h : Hypotheses} {n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {type : Term} :
    Proposition world h type → Holds E M world given_ Γ free h type → E[Γ] ⊢ type.means M given_ free : .prop
  | .is typed is same, holds => by have := lies (typed.sound shut takes sane good holds) holds (is.sound shut takes sane good); rwa [same.meant] at this
end
#print axioms Typed.sound
end Language.Kernel
