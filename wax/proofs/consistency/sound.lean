/- What the rules say of worlds of definitions, laws and opaque values holds in MetaLean: a type is a type there, and what is equal is equal there. -/
import reading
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

/-! ### The world and the variables as MetaLean has them -/

variable {ζ : Sigs} {E : Env ζ} {M : Meanings ζ} {world : World} {h : Hypotheses}
/-- A world of values, open or kept to themselves: each type and each open value is closed and names no level parameter but the declaration's own. -/
structure World.Plain (world : World) : Prop where
  blockless : ∀ id, world.block id = none
  counts : world.counting = none
  texts : world.text = none
  kinds : ∀ id declared, world.declared id = some declared → (∃ value, declared.kind = .value value) ∨ declared.kind = .opaque
  types : ∀ id declared, world.declared id = some declared → declared.type.loose = 0 ∧ declared.type.frees = [] ∧ ∀ name ∈ declared.type.parameters, name ∈ declared.levels
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.loose = 0 ∧ value.frees = [] ∧ ∀ name ∈ value.parameters, name ∈ declared.levels
/-- A constant stands in MetaLean: it is read as a closed expression of its type, and as its value where it computes to that. -/
structure Stands (E : Env ζ) (M : Meanings ζ) (world : World) (id : Int) : Prop where
  type : ∀ declared, world.declared id = some declared → ∀ {ℓ : Nat} (levels : Nat → Metalean.Level ℓ), E[#t[]] ⊢ M id levels : declared.type.means M (fun name => levels (declared.levels.idxOf name)) fun _ => .prop
  value : ∀ declared value, world.declared id = some declared → declared.kind = .value value → ∀ {ℓ : Nat} (levels : Nat → Metalean.Level ℓ), M id levels = value.means M (fun name => levels (declared.levels.idxOf name)) fun _ => .prop
/-- The constants a term names, those their types and open values name, and so on. -/
inductive Term.Comes (world : World) (t : Term) : Int → Prop
  | named {id : Int} : t.uses id → t.Comes world id
  | type {id other : Int} {declared : Declared} : t.Comes world other → world.declared other = some declared → declared.type.uses id → t.Comes world id
  | value {id other : Int} {declared : Declared} {value : Term} : t.Comes world other → world.declared other = some declared → declared.kind = .value value → value.uses id → t.Comes world id
/-- Each of these constants stands. -/
def Backed (E : Env ζ) (M : Meanings ζ) (world : World) (t : Term) : Prop := ∀ id, t.Comes world id → Stands E M world id
theorem Backed.within {one other : Term} (backed : Backed E M world other) (within : ∀ id, one.uses id → other.Comes world id) : Backed E M world one := fun id comes => by
  suffices other.Comes world id from backed id this
  induction comes with
  | named is => exact within _ is
  | type _ known is ih => exact .type ih known is
  | value _ known kind is ih => exact .value ih known kind is
/-- One term has no variable and no constant the other has not. -/
def Term.Part (one other : Term) : Prop := (∀ id ∈ one.frees, id ∈ other.frees) ∧ ∀ id, one.uses id → other.uses id
theorem Backed.part {one other : Term} (backed : Backed E M world other) (part : one.Part other) : Backed E M world one := backed.within fun id is => .named (part.2 id is)
/-- A term's constants stand where each one it names does, with all that comes from it. -/
theorem Backed.of {t : Term} (each : ∀ id, t.uses id → Backed E M world (.constant id [])) : Backed E M world t := fun id comes => by
  suffices ∃ first, t.uses first ∧ (Term.constant first []).Comes world id from let ⟨first, uses, comes⟩ := this; each first uses id comes
  induction comes with
  | named is => exact ⟨_, is, .named rfl⟩
  | type _ known is ih => exact ih.imp fun _ => .imp_right (.type · known is)
  | value _ known kind is ih => exact ih.imp fun _ => .imp_right (.value · known kind is)
theorem Backed.each {t : Term} (backed : Backed E M world t) {id : Int} (uses : t.uses id) : Backed E M world (.constant id []) := backed.within fun _ is => .named (is ▸ uses)
theorem Part.function {a b : Term} : a.Part (.apply a b) := ⟨fun _ => List.mem_append_left _, fun _ => .inl⟩
theorem Part.argument {a b : Term} : b.Part (.apply a b) := ⟨fun _ => List.mem_append_right _, fun _ => .inr⟩
theorem Part.lambda_domain {a b : Term} : a.Part (.lambda a b) := ⟨fun _ => List.mem_append_left _, fun _ => .inl⟩
theorem Part.lambda_body {a b : Term} : b.Part (.lambda a b) := ⟨fun _ => List.mem_append_right _, fun _ => .inr⟩
theorem Part.pi_domain {a b : Term} : a.Part (.pi a b) := ⟨fun _ => List.mem_append_left _, fun _ => .inl⟩
theorem Part.pi_body {a b : Term} : b.Part (.pi a b) := ⟨fun _ => List.mem_append_right _, fun _ => .inr⟩
theorem Part.let_type {a b c : Term} : a.Part (.letIn a b c) := ⟨fun _ is => List.mem_append_left _ (List.mem_append_left _ is), fun _ => .inl⟩
theorem Part.let_value {a b c : Term} : b.Part (.letIn a b c) := ⟨fun _ is => List.mem_append_left _ (List.mem_append_right _ is), fun _ is => .inr (.inl is)⟩
variable {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n}
/-- The constants a term comes to stand, and each variable it reaches is read as an expression of its type, whose constants stand too. -/
structure Holds (E : Env ζ) (M : Meanings ζ) (world : World) (given_ : String → Metalean.Level ℓ) (Γ : Ctx ζ ℓ 0 n) (free : Int → Expr ζ ℓ n) (h : Hypotheses) (t : Term) : Prop where
  backed : Backed E M world t
  held : ∀ id type, Reached h t id → h id = some type → type.loose = 0 ∧ E[Γ] ⊢ free id : type.means M given_ free ∧ Backed E M world type
theorem Holds.within {one other : Term} (holds : Holds E M world given_ Γ free h other) (within : ∀ id ∈ one.frees, Reached h other id) (backed : Backed E M world one) : Holds E M world given_ Γ free h one := ⟨backed, fun id type reached => holds.held id type (reached.within within)⟩
theorem Holds.part {one other : Term} (holds : Holds E M world given_ Γ free h other) (part : one.Part other) : Holds E M world given_ Γ free h one := holds.within (fun id is => .named (part.1 id is)) (holds.backed.part part)
theorem Fresh.unnamed {key : Int} {domain : Term} {terms : List Term} (fresh : Fresh h key domain terms) {term : Term} (among : term ∈ domain :: terms) : key ∉ term.frees := fun is => (fresh.apart term among key (.named is)).1 rfl
/-- One binder in, its variable is read as the binder's. -/
theorem Holds.entering {key : Int} {domain body : Term} {terms : List Term} {l : Metalean.Level ℓ} (fresh : Fresh h key domain terms) (among : body ∈ terms) (whole : domain.loose = 0) (lies : E[Γ] ⊢ domain.means M given_ free : .sort l)
    (outer : Holds E M world given_ Γ free h domain) (inner : Holds E M world given_ Γ free h body) : Holds E M world given_ (Γ.snoc (domain.means M given_ free)) (Kernel.entering free key) (h.with key domain) (body.read key) := by
  refine ⟨.of fun id uses => inner.backed.each ((Term.placed_uses uses).resolve_right fun is => is), fun id type reached is => ?_⟩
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

/-- What is typed is closed. -/
theorem Typed.whole {h : Hypotheses} {t type : Term} : Typed world h t type → t.loose = 0
  | .free _ | .sort | .constant _ _ | .text _ => rfl
  | .apply f _ _ a _ => by simp [Term.loose, f.whole, a.whole]
  | .lambda domain _ _ body | .pi domain _ _ body _ _ => by have := Term.loose_placed (by rw [body.whole]); simp [Term.loose, domain.whole]; omega
  | .letIn type _ value _ body => by have := Term.loose_placed (by rw [body.whole]); simp [Term.loose, type.whole, value.whole]; omega
  | .number (literal := literal) is _ => by cases literal <;> simp_all [Term.loose, Term.count]
  | .field of _ _ _ _ _ _ _ => of.whole

theorem World.Plain.single (plain : world.Plain) {id : Int} : world.single id = none := by simp [World.single, plain.blockless id]
/-- A constant at levels is read as what it is declared as, given these levels. -/
theorem constant_means {declared : Declared} {levels : List Level} {t : Term} (own : ∀ name ∈ t.parameters, name ∈ declared.levels) (bare : t.frees = []) (whole : t.loose = 0) (long : levels.length = declared.levels.length) :
    (t.given declared.levels levels).means M given_ free = (t.means M (fun name => (levels[declared.levels.idxOf name]?.getD .zero).meant given_) (fun _ => (.prop : Expr ζ ℓ 0))).wkClosed := by
  rw [Term.means, Term.given_meant own long]; exact Term.meant_closed bare whole

/-! ### The rules hold -/

theorem World.Plain.kind (plain : world.Plain) {id : Int} {names : List String} {type : Term} {kind : Kind} (known : world.declared id = some ⟨names, type, kind⟩) : (∃ value, kind = .value value) ∨ kind = .opaque := plain.kinds id _ known
/-- What a closed term computes to is closed. -/
theorem Becomes.whole (plain : world.Plain) {h : Hypotheses} {one other : Term} : Becomes world h one other → one.loose = 0 → other.loose = 0
  | .here _ => id
  | .past _ is rest => fun whole => rest.whole plain (is.whole plain whole)
  | .apply f a => fun whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole ⊢; exact ⟨f.whole plain whole.1, a.whole plain whole.2⟩
  | .projection of => fun whole => of.whole plain whole
  | .beta => fun whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole; exact Nat.le_zero.mp (Term.placed_loose whole.2 (by omega))
  | .zeta => fun whole => by simp only [Term.loose, Nat.max_eq_zero_iff] at whole; exact Nat.le_zero.mp (Term.placed_loose whole.1.2 (by omega))
  | .delta known _ => fun _ => by rw [Term.given_loose]; exact (plain.values _ _ _ known rfl).1
  | .iota known _ _ _ _ | .lifted known _ _ _ | .induced known _ _ _ | .joined known | .compared known _ | .only known _ _ _ _ _ _ _ => by simpa using plain.kind known
  | .field known _ _ _ | .expanded known _ _ _ _ _ _ => by simp [plain.single] at known
  | .none known _ | .next known _ _ | .shortcut _ known _ _ _ | .first known _ | .successor known _ _ => by simp [plain.counts] at known

/-- What a term computes to comes to no constant the term does not. -/
theorem Becomes.backed (plain : world.Plain) {h : Hypotheses} {one other : Term} : Becomes world h one other → Backed E M world one → Backed E M world other
  | .here _ => id
  | .past _ is rest => fun backed => rest.backed plain (is.backed plain backed)
  | .apply f a => fun backed => .of fun _ is => is.elim (f.backed plain (backed.part Part.function)).each (a.backed plain (backed.part Part.argument)).each
  | .projection of => fun backed => .of fun _ is => is.elim (fun is => backed.each (.inl is)) (of.backed plain (backed.part ⟨fun _ => id, fun _ => .inr⟩)).each
  | .beta => fun backed => .of fun _ is => (Term.placed_uses is).elim (fun is => backed.each (.inl (.inr is))) fun is => backed.each (.inr is)
  | .zeta => fun backed => .of fun _ is => (Term.placed_uses is).elim (fun is => backed.each (.inr (.inr is))) fun is => backed.each (.inr (.inl is))
  | .delta known _ => fun backed => backed.within fun _ is => .value (.named rfl) known rfl (Term.given_uses.mp is)
  | .iota known _ _ _ _ | .lifted known _ _ _ | .induced known _ _ _ | .joined known | .compared known _ | .only known _ _ _ _ _ _ _ => by simpa using plain.kind known
  | .field known _ _ _ | .expanded known _ _ _ _ _ _ => by simp [plain.single] at known
  | .none known _ | .next known _ _ | .shortcut _ known _ _ _ | .first known _ | .successor known _ _ => by simp [plain.counts] at known

mutual
/-- What a term of a type computes to is equal to it at that type. -/
theorem Becomes.sound (plain : world.Plain) (sane : E ⊢ ok) {h : Hypotheses} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {one other : Term} :
    Becomes world h one other → one.loose = 0 → Holds E M world given_ Γ free h one → ∀ {A}, E[Γ] ⊢ one.means M given_ free : A → E[Γ] ⊢ one.means M given_ free ≡ other.means M given_ free : A
  | .here _, _, _, _, typed => typed
  | .past reached is rest, whole, holds, _, typed =>
    have same := is.sound plain sane good whole holds typed
    same.trans (rest.sound plain sane good (is.whole plain whole) (holds.within reached (is.backed plain holds.backed)) same.right)
  | .apply isf isa, whole, holds, _, typed => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    obtain ⟨t, t', f_, a_, result⟩ := Defeq.app_inv typed
    have sf := isf.sound plain sane good whole.1 (holds.part Part.function) f_
    have sa := isa.sound plain sane good whole.2 (holds.part Part.argument) a_
    exact result.symm.conv (sf.app sa)
  | .projection _, _, _, _, typed => typed
  | .beta, whole, _, _, typed => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    rw [Term.placed_means whole.2]
    obtain ⟨t, t', f_, a_, _⟩ := Defeq.app_inv typed
    obtain ⟨b', _, body, same⟩ := Defeq.lam_inv f_
    have is := body.beta_inst ((same.forallE_inj sane good).1.conv a_)
    exact (is.left.uniqTy sane good typed).conv is
  | .zeta, whole, _, _, typed => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    rw [Term.placed_means whole.1.2]
    obtain ⟨r, ⟨_, t_⟩, v_, b_, same⟩ := Defeq.letE_inv typed
    obtain ⟨_, r_⟩ := b_.regular
    exact same.symm.conv (.zeta t_ v_ r_ b_)
  | .delta (key := key) (levels := levels) (names := names) (value := value) (type := type) known long, _, holds, _, typed => by
    obtain ⟨whole, bare, own⟩ := plain.values _ _ _ known rfl
    have is := (holds.backed key (.named rfl)).value _ _ known rfl (ℓ := ℓ)
    have same := congrArg (Expr.wkClosed (n := n)) (is fun place => (levels[place]?.getD .zero).meant given_)
    rw [constant_means (declared := ⟨names, type, .value value⟩) own bare whole long, ← same]; exact typed
  | .iota known _ _ _ _, _, _, _, _ | .lifted known _ _ _, _, _, _, _ | .induced known _ _ _, _, _, _, _ | .joined known, _, _, _, _ | .compared known _, _, _, _, _ | .only known _ _ _ _ _ _ _, _, _, _, _ => by simpa using plain.kind known
  | .field known _ _ _, _, _, _, _ | .expanded known _ _ _ _ _ _, _, _, _, _ => by simp [plain.single] at known
  | .none known _, _, _, _, _ | .next known _ _, _, _, _, _ | .shortcut _ known _ _ _, _, _, _, _ | .first known _, _, _, _, _ | .successor known _ _, _, _, _, _ => by simp [plain.counts] at known
/-- Two terms of types that the rules make equal are equal, at the type of the first. -/
theorem Equal.sound (plain : world.Plain) (sane : E ⊢ ok) {h : Hypotheses} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {one other : Term} :
    Equal world h one other → one.loose = 0 → other.loose = 0 → Holds E M world given_ Γ free h one → Holds E M world given_ Γ free h other → ∀ {A B}, E[Γ] ⊢ one.means M given_ free : A → E[Γ] ⊢ other.means M given_ free : B →
      E[Γ] ⊢ one.means M given_ free ≡ other.means M given_ free : A
  | .here _, _, _, _, _, _, _, typed, _ => typed
  | .turned is, whole, whole', holds, holds', _, _, typed, typed' =>
    have same := is.sound plain sane good whole' whole holds' holds typed' typed
    (same.right.uniqTy sane good typed).conv same.symm
  | .computed reached is rest, whole, whole', holds, holds', _, _, typed, typed' =>
    have same := is.sound plain sane good whole holds typed
    same.trans (rest.sound plain sane good (is.whole plain whole) whole' (holds.within reached (is.backed plain holds.backed)) holds' same.right typed')
  | .sort same, _, _, _, _, _, _, typed, _ => by rw [means_sort, means_sort, ← same.meant]; exact typed
  | .constant (levels := levels) (others := others) (key := key) long each, _, _, _, _, _, _, typed, _ => by
    have : (Term.constant key levels).means M given_ free = (Term.constant key others).means M given_ free := by
      refine congrArg (fun levels => (M key levels).wkClosed) (funext fun place => ?_)
      by_cases low : place < levels.length
      · rw [List.getElem?_eq_getElem low, List.getElem?_eq_getElem (long ▸ low)]
        exact (each place _ _ (List.getElem?_eq_getElem low) (List.getElem?_eq_getElem (long ▸ low))).meant given_
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [← this]; exact typed
  | .apply isf isa, whole, whole', holds, holds', _, _, typed, typed' => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole whole'
    obtain ⟨t, t', f_, a_, result⟩ := Defeq.app_inv typed
    obtain ⟨s, s', f_', a_', _⟩ := Defeq.app_inv typed'
    have sf := isf.sound plain sane good whole.1 whole'.1 (holds.part Part.function) (holds'.part Part.function) f_ f_'
    have sa := isa.sound plain sane good whole.2 whole'.2 (holds.part Part.argument) (holds'.part Part.argument) a_ a_'
    exact result.symm.conv (sf.app sa)
  | .projection _, _, _, _, _, _, _, typed, _ => typed
  | .lambda (domain := domain) (domain' := domain') (body := body) (body' := body') (key := key) isd fresh isb, whole, whole', holds, holds', _, _, typed, typed' => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole whole'
    have apart : key ∉ body.frees := fresh.unnamed (by simp)
    have apart' : key ∉ body'.frees := fresh.unnamed (by simp)
    rw [means_lambda apart] at typed; rw [means_lambda apart'] at typed'
    obtain ⟨b, ⟨_, d_⟩, b_, same⟩ := Defeq.lam_inv typed
    obtain ⟨b', ⟨_, d_'⟩, b_', _⟩ := Defeq.lam_inv typed'
    have hd := holds.part Part.lambda_domain
    have sd := isd.sound plain sane good whole.1 whole'.1 hd (holds'.part Part.lambda_domain) d_ d_'
    have inner := isb.sound plain sane (good.snoc ⟨_, d_⟩) (Nat.le_zero.mp (Term.placed_loose rfl (by omega))) (Nat.le_zero.mp (Term.placed_loose rfl (by omega)))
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
    have sd := isd.sound plain sane good whole.1 whole'.1 hd (holds'.part Part.pi_domain) d_ d_'
    have inner := isb.sound plain sane (good.snoc ⟨_, d_⟩) (Nat.le_zero.mp (Term.placed_loose rfl (by omega))) (Nat.le_zero.mp (Term.placed_loose rfl (by omega)))
      (Holds.entering fresh (by simp) whole.1 d_ hd (holds.part Part.pi_body)) (Holds.entering fresh (by simp) whole.1 d_ hd (holds'.part Part.pi_body)) b_ (sd.symm.snocConv b_')
    rw [means_pi apart, means_pi apart']
    have is := Defeq.forallEDF sd inner (sd.snocConv inner)
    exact (is.left.uniqTy sane good typed).conv is
  | .proofs proposition isone isother same, _, _, holds, holds', _, _, typed, _ => by
    obtain ⟨one_, wt, rt, bt⟩ := isone.sound plain sane good holds
    obtain ⟨other_, wt', rt', bt'⟩ := isother.sound plain sane good holds'
    obtain ⟨_, t_⟩ := one_.regular
    obtain ⟨_, t_'⟩ := other_.regular
    have prop := proposition.sound plain sane good (holds.within rt bt)
    have types := same.sound plain sane good wt wt' (holds.within rt bt) (holds'.within rt' bt') t_ t_'
    have is := Defeq.proofIrrel prop one_ (.defeqDF types.symm other_)
    exact (one_.uniqTy sane good typed).conv is
  | .function (other := other) (type := type) (domain := domain) (body := body) (domain' := domain') (result := result) (key := key) isother is reached isd fresh isb, whole, whole', holds, holds', _, _, typed, _ => by
    simp only [Term.loose, Nat.max_eq_zero_iff] at whole
    have apart : key ∉ body.frees := fresh.unnamed (by simp)
    have apart' : key ∉ other.frees := fresh.unnamed (by simp)
    rw [means_lambda apart] at typed
    obtain ⟨b, ⟨_, d_⟩, b_, same⟩ := Defeq.lam_inv typed
    obtain ⟨other_, wt, rt, bt⟩ := isother.sound plain sane good holds'
    obtain ⟨_, t_⟩ := other_.regular
    have wp := is.whole plain wt
    simp only [Term.loose, Nat.max_eq_zero_iff] at wp
    have type_ := is.sound plain sane good wt (holds'.within rt bt) t_
    have hp := (holds'.within rt bt).within reached (is.backed plain bt)
    have hd := holds.part Part.lambda_domain
    obtain ⟨⟨_, d_'⟩, _⟩ := Defeq.forallE_inv type_.right
    have sd := isd.sound plain sane good whole.1 wp.1 hd (hp.part Part.pi_domain) d_ d_'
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
    have inner := isb.sound plain sane (good.snoc ⟨_, d_⟩) (Nat.le_zero.mp (Term.placed_loose rfl (by omega))) (by simp [Term.loose, whole'])
      (Holds.entering fresh (by simp) whole.1 d_ hd (holds.part Part.lambda_body)) (by simpa [Term.placed, Term.placed_same (Nat.le_of_eq whole')] using Holds.entering fresh' (by simp) whole.1 d_ hd (holds'.part (one := .apply other (.bound 0)) ⟨fun _ => by simp [Term.frees], fun _ => by simp [Term.uses]⟩))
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
  | .structure known _ _ _ _ _ _ _, _, _, _, _, _, _, _, _ | .fieldless known _ _ _ _ _ _ _, _, _, _, _, _, _, _, _ => by simp [plain.single] at known
/-- What the rules give a type has it, and the type names no variable the term does not reach. -/
theorem Typed.sound (plain : world.Plain) (sane : E ⊢ ok) {h : Hypotheses} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {t type : Term} :
    Typed world h t type → Holds E M world given_ Γ free h t → E[Γ] ⊢ t.means M given_ free : type.means M given_ free ∧ type.loose = 0 ∧ (∀ id ∈ type.frees, Reached h t id) ∧ Backed E M world type
  | .free known, holds =>
    let ⟨whole, typed, backed⟩ := holds.held _ _ (.named (by simp [Term.frees])) known
    ⟨typed, whole, fun _ is => .typed (.named (by simp [Term.frees])) known is, backed⟩
  | .sort, _ => ⟨.sortDF, rfl, by simp [Term.frees], .of fun _ => False.elim⟩
  | .constant (names := names) (type := type) (kind := kind) known long, holds => by
    obtain ⟨whole, bare, own⟩ := plain.types _ _ known
    have is := (holds.backed _ (.named rfl)).type _ known (ℓ := ℓ)
    refine ⟨?_, by rw [Term.given_loose, whole], by simp [Term.given_frees, bare], holds.backed.within fun _ is => .type (.named rfl) known (Term.given_uses.mp is)⟩
    rw [constant_means (declared := ⟨names, type, kind⟩) own bare whole long]
    exact (is _).wkClosed
  | .apply (function := f) (argument := a) (domain := domain) (body := body) isf is reached isa same, holds => by
    obtain ⟨f_, wf, rf, bf⟩ := isf.sound plain sane good (holds.part Part.function)
    obtain ⟨a_, wa, ra, ba⟩ := isa.sound plain sane good (holds.part Part.argument)
    have hf := (holds.part Part.function).within rf bf
    have hr := hf.within reached (is.backed plain bf)
    obtain ⟨_, t_⟩ := f_.regular
    have type_ := is.sound plain sane good wf hf t_
    have wp := is.whole plain wf
    simp only [Term.loose, Nat.max_eq_zero_iff] at wp
    obtain ⟨⟨_, d_⟩, _⟩ := Defeq.forallE_inv type_.right
    obtain ⟨_, g_⟩ := a_.regular
    have sd := same.sound plain sane good wa wp.1 ((holds.part Part.argument).within ra ba) (hr.part Part.pi_domain) g_ d_
    refine ⟨?_, Nat.le_zero.mp (Term.placed_loose isa.whole (by omega)), fun id is => ?_, .of fun _ is => (Term.placed_uses is).elim (hr.backed.part Part.pi_body).each (holds.backed.part Part.argument).each⟩
    · rw [Term.placed_means isa.whole]
      exact (Defeq.defeqDF type_ f_).app (.defeqDF sd a_)
    · rcases Term.placed_frees is with is | is
      · exact ((reached id (List.mem_append_right _ is)).within rf).part fun _ is => List.mem_append_left _ is
      · exact .named (List.mem_append_right _ is)
  | .lambda (domain := domain) (body := body) (key := key) (type := type) isd is fresh isb, holds => by
    have hd := holds.part Part.lambda_domain
    obtain ⟨d_, wd, rd, bd⟩ := isd.sound plain sane good hd
    obtain ⟨_, s_⟩ := d_.regular
    have d_ := Defeq.defeqDF (is.sound plain sane good wd (hd.within rd bd) s_) d_
    obtain ⟨b_, wb, rb, bb⟩ := isb.sound plain sane (good.snoc ⟨_, d_⟩) (Holds.entering fresh (by simp) isd.whole d_ hd (holds.part Part.lambda_body))
    refine ⟨?_, ?_, fun id among => ?_, .of fun _ is => is.elim hd.backed.each fun is => bb.each (Term.enclosed_uses.mp is)⟩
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
    obtain ⟨d_, wd, rd, bd⟩ := isd.sound plain sane good hd
    obtain ⟨_, s_⟩ := d_.regular
    have d_ := Defeq.defeqDF (is.sound plain sane good wd (hd.within rd bd) s_) d_
    have hb := Holds.entering fresh (by simp) isd.whole d_ hd (holds.part Part.pi_body)
    obtain ⟨b_, wb, rb, bb⟩ := isb.sound plain sane (good.snoc ⟨_, d_⟩) hb
    obtain ⟨_, s_'⟩ := b_.regular
    have b_ := Defeq.defeqDF (is'.sound plain sane (good.snoc ⟨_, d_⟩) wb (hb.within rb bb) s_') b_
    refine ⟨?_, rfl, by simp [Term.frees], .of fun _ => False.elim⟩
    rw [means_pi (fresh.unnamed (by simp)), means_sort, same.meant]
    exact .forallEDF d_ b_ b_
  | .letIn (type := type) (value := value) (body := body) ist is isv same isb, holds => by
    have ht := holds.part Part.let_type
    have hv := holds.part Part.let_value
    obtain ⟨t_, wt, rt, bt⟩ := ist.sound plain sane good ht
    obtain ⟨_, s_⟩ := t_.regular
    have t_ := Defeq.defeqDF (is.sound plain sane good wt (ht.within rt bt) s_) t_
    obtain ⟨v_, wv, rv, bv⟩ := isv.sound plain sane good hv
    obtain ⟨_, g_⟩ := v_.regular
    have v_ := Defeq.defeqDF (same.sound plain sane good wv ist.whole (hv.within rv bv) ht g_ t_) v_
    have parts : (body.placed [value] 0).Part (.letIn type value body) := ⟨fun _ is => (Term.placed_frees is).elim (List.mem_append_right _) fun is => List.mem_append_left _ (List.mem_append_right _ is),
      fun _ is => (Term.placed_uses is).elim (.inr ∘ .inr) (.inr ∘ .inl)⟩
    obtain ⟨b_, wb, rb, bb⟩ := isb.sound plain sane good (holds.part parts)
    obtain ⟨_, r_⟩ := b_.regular
    refine ⟨?_, wb, fun id is => (rb id is).part parts.1, bb⟩
    rw [Term.placed_means isv.whole] at b_
    exact (Defeq.zeta t_ v_ r_ b_).left
  | .number _ known, _ => by simp [plain.counts] at known
  | .text known, _ => by simp [plain.texts] at known
  | .field _ _ _ known _ _ _ _, _ => by simp [plain.single] at known
theorem Proposition.sound (plain : world.Plain) (sane : E ⊢ ok) {h : Hypotheses} {ℓ n : Nat} {given_ : String → Metalean.Level ℓ} {Γ : Ctx ζ ℓ 0 n} {free : Int → Expr ζ ℓ n} (good : E[Γ] ⊢ ok) {type : Term} :
    Proposition world h type → Holds E M world given_ Γ free h type → E[Γ] ⊢ type.means M given_ free : .prop
  | .is typed is same, holds => by
    obtain ⟨t_, whole, reached, backed⟩ := typed.sound plain sane good holds
    obtain ⟨_, s_⟩ := t_.regular
    have := Defeq.defeqDF (is.sound plain sane good whole (holds.within reached backed) s_) t_
    rwa [means_sort, same.meant] at this
end
end Language.Kernel
