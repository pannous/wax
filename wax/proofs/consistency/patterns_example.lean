/- `And`, `Or` and a list are such types with parameters: what `patterns.lean` asks of one is met. -/
import patterns_stand
namespace Language.Kernel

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
theorem Typed.function {h : Hypotheses} {key : Int} {domain body type result : Term} {level : Level} (domain_ : Typed World.empty h domain (.sort level)) (fresh : Fresh h key domain [body]) (inner : Typed World.empty (h.with key domain) (body.read key) type) (is : type.enclosed key false 0 = result) : Typed World.empty h (.lambda domain body) (.pi domain result) :=
  is ▸ .lambda domain_ (.here _) fresh inner
/-- Proofs of both of two propositions. -/
def both : Pattern := ⟨[], .zero, 1, 2, fun _ => .sort .zero, [⟨2, 2, fun _ => .bound 1, fun _ => .zero, false⟩], 3, true, true, false⟩
/-- A proof of one of two propositions. -/
def either : Pattern := ⟨[], .zero, 1, 2, fun _ => .sort .zero, [⟨2, 1, fun _ => .bound 1, fun _ => .zero, false⟩, ⟨3, 1, fun _ => .bound 0, fun _ => .zero, false⟩], 4, false, false, false⟩
/-- A list of values of one type: none, or one before a list. -/
def list : Pattern := ⟨["u"], .successor (.parameter "u"), 1, 1, fun _ => .sort (.successor (.parameter "u")), [⟨2, 0, fun _ => .bound 0, fun _ => .zero, false⟩, ⟨3, 1, fun _ => .bound 0, fun _ => .successor (.parameter "u"), true⟩], 4, true, false, false⟩
/-- What a term whose binders are gone into is checked with: that these variables have types, which name them alone. -/
macro "fresh" listed:term : tactic => `(tactic| exact .listed $listed (by decide) (by decide) (by simp [Hypotheses.with, Hypotheses.none, Term.frees]))
/-- Two propositions, and the first of them, or the second. -/
theorem of_two {inner type : Term} {kind : Term} (typed : Typed World.empty ((Hypotheses.none.with 1 (.sort .zero)).with 2 (.sort .zero)) (inner.placed [.free 1] 1 |>.read 2) type) (bare : inner.frees = []) (is : (type.enclosed 2 false 0).enclosed 1 false 1 = kind) :
    Typed World.empty .none (.lambda (.sort .zero) (.lambda (.sort .zero) inner)) (.pi (.sort .zero) (.pi (.sort .zero) kind)) :=
  .function .sort (key := 1) (.listed [] (by decide) (by simp [Term.frees, bare]) (by simp)) (.function .sort (key := 2) (.listed [1] (by decide) (by
    intro term among id is
    rcases List.mem_cons.mp among with rfl | among
    · cases is
    · obtain rfl := List.mem_singleton.mp among
      exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) typed rfl) (by rw [← is]; rfl)

theorem both_right : both.Right where
  said := by constructor <;> simp [both, Term.Clear, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  params := of_two (inner := .sort .zero) .sort rfl rfl
  fields := fun shape among place low => by
    simp only [both, List.mem_singleton] at among
    subst among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl
  below := by simp [both, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inr (.inr ⟨_, rfl⟩)⟩
  plain := fun _ => ⟨_, rfl⟩
  single := fun shape one => by cases one; exact ⟨rfl, rfl⟩
theorem either_right : either.Right where
  said := by constructor <;> simp [either, Term.Clear, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  params := of_two (inner := .sort .zero) .sort rfl rfl
  fields := fun shape among place low => by
    simp only [either, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp low
    · exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    · exact of_two (inner := .bound 0) (.free (key := 2) rfl) rfl rfl
  below := by simp [either, Level.value]
  above := nofun
  anywhere := nofun
  plain := nofun
  single := fun shape one => by cases one
theorem list_right : list.Right where
  said := by constructor <;> simp [list, Term.Clear, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  params := .function .sort (key := 1) (by fresh []) .sort rfl
  fields := fun shape among place low => by
    simp only [list, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · obtain rfl := Nat.lt_one_iff.mp low
      exact .function (domain := .sort (.successor (.parameter "u"))) (body := .bound 0) .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl
  below := by simp [list, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := fun shape one => by cases one
#print axioms list_right
end Language.Kernel
