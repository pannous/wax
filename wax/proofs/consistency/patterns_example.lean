/- `And`, `Or`, `Exists`, a pair, a list, a tree and one with its forests are such types with parameters, in whatever world they are declared: what `parametric.lean` asks of one is met. -/
import patterns_stand
import derivations
namespace Language.Kernel

variable {world : World}
/-! ### One type without indices, alone -/

/-- What is asked of it is asked of its parameters and of the values of other types its cases hold. -/
abbrev bare_type (names : List String) (level : Level) (type : Int) (params : Nat) (param : Nat → Term) (cases : List Shape) (recursor : Int) (anywhere plain above : Bool) : Pattern := .alone names level type params param 0 (fun _ => .sort .zero) cases recursor anywhere plain above
namespace Pattern
variable {names : List String} {level : Level} {type recursor : Int} {params : Nat} {param : Nat → Term} {cases : List Shape} {anywhere plain above : Bool}
local notation "it" => bare_type names level type params param cases recursor anywhere plain above
theorem only {motive : Kin → Prop} {kin : Kin} (one : motive kin) : ∀ other ∈ [kin], motive other := fun _ among => List.mem_singleton.mp among ▸ one
theorem Says.bare (params_ : ∀ place, place < params → (it).Within place (param place)) (fields : ∀ shape ∈ cases, ∀ place, place < shape.fields → (it).Within (place + params) (shape.field place)) (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0)
    (ranks : ∀ shape ∈ cases, ∀ place, place < shape.fields → ∀ name ∈ (shape.rank place).parameters, name ∈ names) (level_ : ∀ name ∈ level.parameters, name ∈ names) : (it).Says :=
  ⟨params_, only fun _ => nofun, only fields, only fun shape among one low => own shape among one low ▸ Nat.one_pos, only fun shape among one low => by rw [own shape among one low]; exact fun _ => nofun, only fun _ _ _ => nofun, only ranks, level_⟩
theorem Names.bare {among : Int → Prop} (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0) (params_ : ∀ place, place < params → ∀ id, (param place).uses id → among id) (fields : ∀ shape ∈ cases, ∀ place, place < shape.fields → ∀ id, (shape.field place).uses id → among id) : (it).Names among :=
  ⟨params_, only fun _ => nofun, only fields, only fun shape among one low => by rw [own shape among one low]; exact fun _ => nofun, only fun _ _ _ => nofun⟩
theorem Fits.bare {before : World} (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0) (params_ : Typed before .none (.gathered true params param (.sort .zero)) (.gathered false params param (.sort (.successor .zero))))
    (fields : ∀ shape ∈ cases, ∀ place, place < shape.fields → Typed before .none ((it).among true shape place (shape.field place)) ((it).among false shape place (.sort (shape.rank place)))) (names_ : (it).Names fun id => before.declared id ≠ none) : (it).Fits before :=
  ⟨params_, only nofun, only fields, only fun shape among one low => by rw [own shape among one low]; exact nofun, only nofun, names_⟩
end Pattern

/-! ### The types -/

/-- Proofs of both of two propositions. -/
def both : Pattern := bare_type [] (.zero) 1 2 (fun _ => .sort .zero) [.bare 2 [none, none] (fun _ => .bound 1) (fun _ => .zero)] 3 true true false
/-- A proof of one of two propositions. -/
def either : Pattern := bare_type [] (.zero) 1 2 (fun _ => .sort .zero) [.bare 2 [none] (fun _ => .bound 1) (fun _ => .zero), .bare 3 [none] (fun _ => .bound 0) (fun _ => .zero)] 4 false false false
/-- A value of a type and a proof that a property holds of it, as one proposition. -/
def some_of : Pattern := bare_type ["u"] (.zero) 1 2 (fun | 0 => .sort (.successor (.parameter "u")) | _ => .pi (.bound 0) (.sort .zero)) [.bare 2 [none, none] (fun | 0 => .bound 1 | _ => .apply (.bound 1) (.bound 0)) (fun | 0 => .successor (.parameter "u") | _ => .zero)] 3 false false true
/-- A list of values of one type: none, or one before a list. -/
def list : Pattern := bare_type ["u"] (.successor (.parameter "u")) 12 1 (fun _ => .sort (.successor (.parameter "u"))) [.bare 13 [] (fun _ => .bound 0) (fun _ => .zero), .bare 14 [none, some 0] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))] 15 true false false
/-- A value of each of two types. -/
def pair : Pattern := bare_type ["u"] (.successor (.parameter "u")) 16 2 (fun _ => .sort (.successor (.parameter "u"))) [.bare 17 [none, none] (fun _ => .bound 1) (fun _ => .successor (.parameter "u"))] 18 true true false
/-- A tree with a value at each branching: none, or a tree, a value and a tree. -/
def tree : Pattern := bare_type ["u"] (.successor (.parameter "u")) 30 1 (fun _ => .sort (.successor (.parameter "u"))) [.bare 31 [] (fun _ => .bound 0) (fun _ => .zero), .bare 32 [some 0, none, some 0] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))] 33 true false false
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
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [both, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [both, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inr (.inr ⟨_, _, rfl, rfl, rfl, rfl⟩)⟩
  plain := fun _ => ⟨rfl, _, _, rfl, rfl, rfl, rfl⟩
  single := Pattern.only fun _ shape one => by cases one; exact ⟨rfl, nofun⟩
theorem both_fits : both.Fits world := .bare (by decide) (of_two (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    simp only [both, List.mem_singleton] at among
    subst among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl)
  <| by refine .bare (by decide) ?_ ?_ <;> simp [both, Term.uses]
theorem either_right : either.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [either, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [either, Level.value]
  above := nofun
  anywhere := nofun
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one
theorem either_fits : either.Fits world := .bare (by decide) (of_two (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    simp only [either, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp low
    · exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    · exact of_two (inner := .bound 0) (.free (key := 2) rfl) rfl rfl)
  <| by refine .bare (by decide) ?_ ?_ <;> simp [either, Term.uses]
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
    refine .bare ?_ ?_ (by decide) ?_ ?_
    · intro place low; match place, low with | 0, _ | 1, _ => simp [some_of, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Level.parameters]
    · simp [some_of, Level.parameters]
  distinct := by decide
  apart := by decide
  below := Pattern.only fun _ _ _ _ => .inr rfl
  above := fun _ _ => rfl
  anywhere := nofun
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one; exact ⟨rfl, fun _ => ⟨rfl, by decide, fun _ => Nat.succ_ne_zero _, .inr (.inr rfl)⟩⟩
theorem some_of_fits : some_of.Fits world := .bare (by decide) (of_property (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    cases List.mem_singleton.mp among
    match place, low with
    | 0, _ => exact of_property (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_property (inner := .lambda (.bound 1) (.apply (.bound 1) (.bound 0))) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.apply (.free (key := 2) rfl) (.here _) (fun _ is => .named is) (.free (key := 3) rfl) (.here _)) rfl) rfl rfl)
  <| by
    refine .bare (by decide) ?_ ?_
    · intro place low; match place, low with | 0, _ | 1, _ => simp [some_of, Term.uses]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Term.uses]
#print axioms some_of_right
theorem list_right : list.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [list, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [list, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one
theorem list_fits : list.Fits world := .bare (by decide) (.function .sort (key := 1) (by fresh []) .sort rfl)
  (fun shape among place low => by
    simp only [list, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · obtain rfl := Nat.lt_one_iff.mp low
      exact .function (domain := .sort (.successor (.parameter "u"))) (body := .bound 0) .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl)
  <| by refine .bare (by decide) ?_ ?_ <;> simp [list, Term.uses]
#print axioms list_right
theorem tree_right : tree.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [tree, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [tree, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one
theorem tree_fits : tree.Fits world := .bare (by decide) (.function .sort (key := 1) (by fresh []) .sort rfl)
  (fun shape among place low => by
    simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · obtain rfl := Nat.lt_one_iff.mp low
      exact .function (domain := .sort (.successor (.parameter "u"))) (body := .bound 0) .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl)
  <| by refine .bare (by decide) ?_ ?_ <;> simp [tree, Term.uses]
#print axioms tree_right
theorem pair_right : pair.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [pair, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [pair, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := fun _ => ⟨rfl, _, _, rfl, rfl, rfl, rfl⟩
  single := Pattern.only fun _ shape one => by cases one; exact ⟨rfl, nofun⟩
theorem pair_fits : pair.Fits world := .bare (by decide) (of_two (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    cases List.mem_singleton.mp among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl)
  <| by refine .bare (by decide) ?_ ?_ <;> simp [pair, Term.uses]
/-- The recursor of `And`, written out: `(a b: Prop) → (motive: And(a, b) → Sort(motive level)) → ((h: a) → (k: b) → motive(both(a, b, h, k))) → (x: And(a, b)) → motive(x)`. -/
theorem both_taken_apart : both.recursor_type 0 = .pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.apply (.apply (.constant 1 []) (.bound 1)) (.bound 0)) (.sort (.parameter "motive level")))
    (.pi (.pi (.bound 2) (.pi (.bound 2) (.apply (.bound 2) (.apply (.apply (.apply (.apply (.constant 2 []) (.bound 4)) (.bound 3)) (.bound 1)) (.bound 0)))))
      (.pi (.apply (.apply (.constant 1 []) (.bound 3)) (.bound 2)) (.apply (.bound 2) (.bound 0)))))) := rfl
/-- And what it computes to at a list's second case: `(T, motive, none, next, first, rest) ↦ next(first, rest, recursor(T, motive, none, next, rest))`. -/
theorem list_next : ((list.facts 0 (list.kin 0)).rules[1]?.map fun rule => rule.lambdas 6) = some (.apply (.apply (.apply (.bound 2) (.bound 1)) (.bound 0)) (.apply (.apply (.apply (.apply (.apply (.constant 15 [.parameter "motive level", .parameter "u"]) (.bound 5)) (.bound 4)) (.bound 3)) (.bound 2)) (.bound 0))) := rfl
/-- At a branching of a tree what is shown of both its trees comes after all it holds: `(T, motive, none, next, left, value, right) ↦ next(left, value, right, recursor(T, motive, none, next, left), recursor(T, motive, none, next, right))`. -/
theorem tree_next : ((tree.facts 0 (tree.kin 0)).rules[1]?.map fun rule => rule.lambdas 7) = some ((Term.bound 3).applied ([2, 1, 0].map .bound ++ [2, 0].map fun at_ => .apply ((Term.constant 33 [.parameter "motive level", .parameter "u"]).applied ([6, 5, 4, 3].map .bound)) (.bound at_))) := rfl
/-- And its case is given them where they stand. -/
theorem tree_case : tree.case_type 0 (.bare 32 [some 0, none, some 0] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))) = .pi (.sort (.successor (.parameter "u"))) (.pi (.apply (.constant 30 [.parameter "u"]) (.bound 0)) (.pi (.bound 1) (.pi (.apply (.constant 30 [.parameter "u"]) (.bound 2)) (.apply (.constant 30 [.parameter "u"]) (.bound 3))))) := rfl

/-- A tree of nothing but trees: a leaf, or two trees. -/
def twigs : Pattern := bare_type [] (.successor .zero) 60 0 (fun _ => .sort .zero) [.bare 61 [] (fun _ => .sort .zero) (fun _ => .zero), .bare 62 [some 0, some 0] (fun _ => .sort .zero) (fun _ => .zero)] 63 true false false
theorem twigs_wider : twigs.Wider := by decide
theorem twigs_alone {motive : Shape → Nat → Prop} : ∀ shape ∈ (twigs.kin 0).cases, ∀ place, place < shape.fields → motive shape place :=
  have none_ : ∀ shape ∈ (twigs.kin 0).cases, shape.fields = 0 := by decide
  fun shape among _ low => absurd (none_ shape among ▸ low) (Nat.not_lt_zero _)
theorem twigs_right : twigs.Right where
  said := .bare (fun _ => nofun) twigs_alone (by decide) twigs_alone nofun
  distinct := by decide
  apart := by decide
  below := Pattern.only twigs_alone
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one
theorem twigs_fits : twigs.Fits world := .bare (by decide) .sort twigs_alone (.bare (by decide) (fun _ => nofun) twigs_alone)

/-! ### Types declared together -/

/-- A tree whose branchings have as many trees as may be: a value and a forest; and a forest: none, or a tree before a forest. -/
def rose : Pattern := ⟨["u"], .successor (.parameter "u"), 1, fun _ => .sort (.successor (.parameter "u")),
  [⟨42, 0, fun _ => .sort .zero, [.bare 43 [none, some 1] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))], 44⟩,
   ⟨45, 0, fun _ => .sort .zero, [.bare 46 [] (fun _ => .bound 0) (fun _ => .zero), .bare 47 [some 0, some 1] (fun _ => .bound 0) (fun _ => .zero)], 48⟩], true, false, false⟩
theorem rose_bare : ∀ kin ∈ rose.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → (rose.kin (shape.kin own)).indices = 0 := by decide
theorem rose_right : rose.Right where
  said := by
    refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
    · simp [rose, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
    · simp [rose]
    · simp [rose, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters]
    · intro kin one shape among own low
      rw [rose_bare kin one shape among own low]; exact fun _ => nofun
    · simp [rose]
    · simp [rose, Level.parameters]
    · simp [rose, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [rose, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := by
    intro kin one _ shape is
    simp only [rose, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl <;> cases is
    exact ⟨rfl, nofun⟩
theorem rose_fits : rose.Fits world where
  params := .function .sort (key := 1) (by fresh []) .sort rfl
  indices := by simp [rose]
  fields := by
    have value : Typed world .none (.lambda (.sort (.successor (.parameter "u"))) (.bound 0)) (.pi (.sort (.successor (.parameter "u"))) (.sort (.successor (.parameter "u")))) := .function .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl
    intro kin one shape among place low
    simp only [rose, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · cases List.mem_singleton.mp among; obtain rfl := Nat.lt_one_iff.mp low; exact value
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl <;> exact absurd low (Nat.not_lt_zero _)
  aims := by
    intro kin one shape among own low
    rw [rose_bare kin one shape among own low]; exact nofun
  targets := by simp [rose]
  names := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [rose, Term.uses]
    · simp [rose]
    · simp [rose, Term.uses]
    · intro kin one shape among own low
      rw [rose_bare kin one shape among own low]; exact fun _ => nofun
    · simp [rose]
#print axioms rose_right
/-- What the recursor of the trees computes to at a branching asks that of the forests: `(T, motive, motives, branch, none, more, value, forest) ↦ branch(value, forest, recursor'(T, motive, motives, branch, none, more, forest))`. -/
theorem rose_next : ((rose.facts 0 (rose.kin 0)).rules[0]?.map fun rule => rule.lambdas 8) = some ((Term.bound 4).applied ([1, 0].map .bound ++ [.apply ((Term.constant 48 [.parameter "motive level", .parameter "u"]).applied ([7, 6, 5, 4, 3, 2].map .bound)) (.bound 0)])) := rfl
end Language.Kernel
