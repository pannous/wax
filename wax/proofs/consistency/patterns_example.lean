/- `And`, `Or`, `Exists`, a pair and a list are such types with parameters, in whatever world they are declared: what `parametric.lean` asks of one is met. -/
import patterns_stand
namespace Language.Kernel

variable {world : World}

/-- A variable none of these reaches, where they reach only the listed ones, each with a type that names listed ones alone. -/
theorem Fresh.listed {h : Hypotheses} {key : Int} {domain : Term} {terms : List Term} (listed : List Int) (new : key ∉ listed) (within : ∀ term ∈ domain :: terms, ∀ id ∈ term.frees, id ∈ listed) (known : ∀ id ∈ listed, ∃ type, h id = some type ∧ ∀ other ∈ type.frees, other ∈ listed) : Fresh h key domain terms where
  apart := fun term among id reached => by
    have inside : id ∈ listed := by
      induction reached with
      | named is => exact within _ among _ is
      | typed _ is names ih => obtain ⟨_, is', closed⟩ := known _ ih; cases is.symm.trans is'; exact closed _ names
    obtain ⟨type, is, _⟩ := known _ inside
    exact ⟨fun same => new (same ▸ inside), type, is⟩
/-- A function whose binder is this variable has the type of one. -/
theorem Typed.function {h : Hypotheses} {key : Int} {domain body type result : Term} {level : Level} (domain_ : Typed world h domain (.sort level)) (fresh : Fresh h key domain [body]) (inner : Typed world (h.with key domain) (body.read key) type) (is : type.enclosed key false 0 = result) : Typed world h (.lambda domain body) (.pi domain result) :=
  is ▸ .lambda domain_ (.here _) fresh inner
/-- Proofs of both of two propositions. -/
def both : Pattern := ⟨[], .zero, 1, 2, fun _ => .sort .zero, [⟨2, 2, fun _ => .bound 1, fun _ => .zero, false⟩], 3, true, true, false⟩
/-- A proof of one of two propositions. -/
def either : Pattern := ⟨[], .zero, 1, 2, fun _ => .sort .zero, [⟨2, 1, fun _ => .bound 1, fun _ => .zero, false⟩, ⟨3, 1, fun _ => .bound 0, fun _ => .zero, false⟩], 4, false, false, false⟩
/-- A value of a type and a proof that a property holds of it, as one proposition. -/
def some_of : Pattern := ⟨["u"], .zero, 1, 2, fun | 0 => .sort (.successor (.parameter "u")) | _ => .pi (.bound 0) (.sort .zero), [⟨2, 2, fun | 0 => .bound 1 | _ => .apply (.bound 1) (.bound 0), fun | 0 => .successor (.parameter "u") | _ => .zero, false⟩], 3, false, false, true⟩
/-- A list of values of one type: none, or one before a list. -/
def list : Pattern := ⟨["u"], .successor (.parameter "u"), 12, 1, fun _ => .sort (.successor (.parameter "u")), [⟨13, 0, fun _ => .bound 0, fun _ => .zero, false⟩, ⟨14, 1, fun _ => .bound 0, fun _ => .successor (.parameter "u"), true⟩], 15, true, false, false⟩
/-- A value of each of two types. -/
def pair : Pattern := ⟨["u"], .successor (.parameter "u"), 16, 2, fun _ => .sort (.successor (.parameter "u")), [⟨17, 2, fun _ => .bound 1, fun _ => .successor (.parameter "u"), false⟩], 18, true, true, false⟩
/-- What a term whose binders are gone into is checked with: that these variables have types, which name them alone. -/
macro "fresh" listed:term : tactic => `(tactic| exact .listed $listed (by decide) (by decide) (by simp [Hypotheses.with, Hypotheses.none, Term.frees]))
/-- Two propositions, or two types, and what is over them. -/
theorem of_two {level : Level} {inner type : Term} {kind : Term} (typed : Typed world ((Hypotheses.none.with 1 (.sort level)).with 2 (.sort level)) (inner.placed [.free 1] 1 |>.read 2) type) (bare : inner.frees = []) (is : (type.enclosed 2 false 0).enclosed 1 false 1 = kind) :
    Typed world .none (.lambda (.sort level) (.lambda (.sort level) inner)) (.pi (.sort level) (.pi (.sort level) kind)) :=
  .function .sort (key := 1) (.listed [] (by decide) (by simp [Term.frees, bare]) (by simp)) (.function .sort (key := 2) (.listed [1] (by decide) (by
    intro term among id is
    rcases List.mem_cons.mp among with rfl | among
    · cases is
    · obtain rfl := List.mem_singleton.mp among
      exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) typed rfl) (by rw [← is]; rfl)

/-- What is in so many functions. -/
def Term.lambdas : Term → Nat → Term
  | .lambda _ body, count + 1 => body.lambdas count
  | term, _ => term
theorem both_right : both.Right where
  said := by constructor <;> simp [both, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [both, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inr (.inr ⟨_, rfl⟩)⟩
  plain := fun _ => ⟨rfl, _, rfl⟩
  single := fun shape one => by cases one; exact ⟨rfl, nofun⟩
theorem both_fits : both.Fits world where
  params := of_two (inner := .sort .zero) .sort rfl rfl
  fields := fun shape among place low => by
    simp only [both, List.mem_singleton] at among
    subst among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl
  names := by constructor <;> simp [both, Term.uses]
theorem either_right : either.Right where
  said := by constructor <;> simp [either, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [either, Level.value]
  above := nofun
  anywhere := nofun
  plain := nofun
  single := fun shape one => by cases one
theorem either_fits : either.Fits world where
  params := of_two (inner := .sort .zero) .sort rfl rfl
  fields := fun shape among place low => by
    simp only [either, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp low
    · exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    · exact of_two (inner := .bound 0) (.free (key := 2) rfl) rfl rfl
  names := by constructor <;> simp [either, Term.uses]
/-- A type and a property of its values, and what is over them. -/
theorem of_property {inner type kind : Term} (typed : Typed world ((Hypotheses.none.with 1 (.sort (.successor (.parameter "u")))).with 2 (.pi (.free 1) (.sort .zero))) (inner.placed [.free 1] 1 |>.read 2) type) (bare : inner.frees = []) (is : (type.enclosed 2 false 0).enclosed 1 false 1 = kind) :
    Typed world .none (.lambda (.sort (.successor (.parameter "u"))) (.lambda (.pi (.bound 0) (.sort .zero)) inner)) (.pi (.sort (.successor (.parameter "u"))) (.pi (.pi (.bound 0) (.sort .zero)) kind)) :=
  .function .sort (key := 1) (.listed [] (by decide) (by simp [Term.frees, bare]) (by simp)) (.function (level := .imax (.successor (.parameter "u")) (.successor .zero)) (.pi (.free (key := 1) rfl) (.here _) (key := 3) (by fresh [1]) .sort (.here _) fun _ => rfl) (key := 2) (.listed [1] (by decide) (by
    intro term among id is
    rcases List.mem_cons.mp among with rfl | among
    · simpa [Term.frees, Term.placed] using is
    · obtain rfl := List.mem_singleton.mp among
      exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) typed rfl) (by rw [← is]; rfl)
theorem some_of_right : some_of.Right where
  said := by
    constructor
    · intro place low; match place, low with | 0, _ | 1, _ => simp [some_of, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Term.loose, Term.frees, Term.Owns, Term.parameters]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Level.parameters]
    · simp [some_of, Level.parameters]
  distinct := by decide
  apart := by decide
  below := fun _ _ _ _ => .inr rfl
  above := fun _ _ => rfl
  anywhere := nofun
  plain := nofun
  single := fun shape one => by cases one; exact ⟨rfl, fun _ => ⟨by decide, fun _ => Nat.succ_ne_zero _, .inr (.inr rfl)⟩⟩
theorem some_of_fits : some_of.Fits world where
  params := of_property (inner := .sort .zero) .sort rfl rfl
  fields := fun shape among place low => by
    cases List.mem_singleton.mp among
    match place, low with
    | 0, _ => exact of_property (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_property (inner := .lambda (.bound 1) (.apply (.bound 1) (.bound 0))) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.apply (.free (key := 2) rfl) (.here _) (fun _ is => .named is) (.free (key := 3) rfl) (.here _)) rfl) rfl rfl
  names := by
    constructor
    · intro place low; match place, low with | 0, _ | 1, _ => simp [some_of, Term.uses]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Term.uses]
#print axioms some_of_right
theorem list_right : list.Right where
  said := by constructor <;> simp [list, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [list, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := fun shape one => by cases one
theorem list_fits : list.Fits world where
  params := .function .sort (key := 1) (by fresh []) .sort rfl
  fields := fun shape among place low => by
    simp only [list, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · obtain rfl := Nat.lt_one_iff.mp low
      exact .function (domain := .sort (.successor (.parameter "u"))) (body := .bound 0) .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl
  names := by constructor <;> simp [list, Term.uses]
#print axioms list_right
theorem pair_right : pair.Right where
  said := by constructor <;> simp [pair, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [pair, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := fun _ => ⟨rfl, _, rfl⟩
  single := fun shape one => by cases one; exact ⟨rfl, nofun⟩
theorem pair_fits : pair.Fits world where
  params := of_two (inner := .sort .zero) .sort rfl rfl
  fields := fun shape among place low => by
    cases List.mem_singleton.mp among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl
  names := by constructor <;> simp [pair, Term.uses]
/-- The recursor of `And`, written out: `(a b: Prop) → (motive: And(a, b) → Sort(motive level)) → ((h: a) → (k: b) → motive(both(a, b, h, k))) → (x: And(a, b)) → motive(x)`. -/
theorem both_taken_apart : both.recursor_type = .pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.apply (.apply (.constant 1 []) (.bound 1)) (.bound 0)) (.sort (.parameter "motive level")))
    (.pi (.pi (.bound 2) (.pi (.bound 2) (.apply (.bound 2) (.apply (.apply (.apply (.apply (.constant 2 []) (.bound 4)) (.bound 3)) (.bound 1)) (.bound 0)))))
      (.pi (.apply (.apply (.constant 1 []) (.bound 3)) (.bound 2)) (.apply (.bound 2) (.bound 0)))))) := rfl
/-- And what it computes to at a list's second case: `(T, motive, none, next, first, rest) ↦ next(first, rest, recursor(T, motive, none, next, rest))`. -/
theorem list_next : (list.facts.rules[1]?.map fun rule => rule.lambdas 6) = some (.apply (.apply (.apply (.bound 2) (.bound 1)) (.bound 0)) (.apply (.apply (.apply (.apply (.apply (.constant 15 [.parameter "motive level", .parameter "u"]) (.bound 5)) (.bound 4)) (.bound 3)) (.bound 2)) (.bound 0))) := rfl
end Language.Kernel
