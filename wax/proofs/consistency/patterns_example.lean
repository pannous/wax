/- `And`, `Or`, `Exists`, a pair, a list, a tree and one with its forests are such types with parameters, in whatever world they are declared: what `parametric.lean` asks of one is met. -/
import patterns_stand
import derivations
namespace Language.Kernel

variable {world : World}
namespace Pattern
variable {pattern : Pattern}
/-- None of their cases holds a function to one of them. -/
def Direct (pattern : Pattern) : Prop := ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → shape.arms own = 0
instance : Decidable pattern.Direct := by unfold Direct; infer_instance
/-- Then whatever is asked of what such functions take is so. -/
theorem Direct.arms {motive : Kin → Shape → Nat → Nat → Prop} (direct : pattern.Direct) : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ place, place < shape.arms own → motive kin shape own place :=
  fun kin one shape among own low _ few => absurd (direct kin one shape among own low ▸ few) (Nat.not_lt_zero _)
end Pattern

/-! ### One type without indices, alone -/

/-- What is asked of it is asked of its parameters and of the values of other types its cases hold. -/
abbrev bare_type (names : List String) (level : Level) (type : Int) (params : Nat) (param : Nat → Term) (cases : List Shape) (recursor : Int) (anywhere plain above : Bool) : Pattern := .alone names level type params param 0 (fun _ => .sort .zero) cases recursor anywhere plain above
namespace Pattern
variable {names : List String} {level : Level} {type recursor : Int} {params : Nat} {param : Nat → Term} {cases : List Shape} {anywhere plain above : Bool}
local notation "it" => bare_type names level type params param cases recursor anywhere plain above
theorem only {motive : Kin → Prop} {kin : Kin} (one : motive kin) : ∀ other ∈ [kin], motive other := fun _ among => List.mem_singleton.mp among ▸ one
theorem only_case {motive : Shape → Prop} {shape : Shape} (one : motive shape) : ∀ other ∈ [shape], motive other := fun _ among => List.mem_singleton.mp among ▸ one
theorem Direct.bare (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0 ∧ shape.arms own = 0) : (it).Direct := only fun shape among one low => (own shape among one low).2
theorem Says.bare (params_ : ∀ place, place < params → (it).Within place (param place)) (fields : ∀ shape ∈ cases, ∀ place, place < shape.fields → (it).Within (place + params) (shape.field place)) (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0 ∧ shape.arms own = 0)
    (ranks : ∀ shape ∈ cases, ∀ place, place < shape.fields → ∀ name ∈ (shape.rank place).parameters, name ∈ names) (level_ : ∀ name ∈ level.parameters, name ∈ names) : (it).Says :=
  ⟨params_, only fun _ => nofun, only fields, only fun shape among one low => (own shape among one low).1 ▸ Nat.one_pos, (Direct.bare own).arms, only fun shape among one low => by rw [(own shape among one low).1]; exact fun _ => nofun, only fun _ _ _ => nofun, only ranks, (Direct.bare own).arms, level_⟩
theorem Names.bare {among : Int → Prop} (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0 ∧ shape.arms own = 0) (params_ : ∀ place, place < params → ∀ id, (param place).uses id → among id) (fields : ∀ shape ∈ cases, ∀ place, place < shape.fields → ∀ id, (shape.field place).uses id → among id) : (it).Names among :=
  ⟨params_, only fun _ => nofun, only fields, (Direct.bare own).arms, only fun shape among one low => by rw [(own shape among one low).1]; exact fun _ => nofun, only fun _ _ _ => nofun⟩
theorem Fits.bare {before : World} (own : ∀ shape ∈ cases, ∀ own, own < shape.holds → shape.kin own = 0 ∧ shape.arms own = 0) (params_ : Typed before .none (.gathered true params param (.sort .zero)) (.gathered false params param (.sort (.successor .zero))))
    (fields : ∀ shape ∈ cases, ∀ place, place < shape.fields → Typed before .none ((it).among true shape place (shape.field place)) ((it).among false shape place (.sort (shape.rank place)))) (names_ : (it).Names fun id => before.declared id ≠ none) : (it).Fits before :=
  ⟨params_, only nofun, only fields, (Direct.bare own).arms, only fun shape among one low => by rw [(own shape among one low).1]; exact nofun, only nofun, names_⟩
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

/-- A type whose only case holds a value of it, so that it has none. -/
def endless : Pattern := bare_type [] (.successor .zero) 82 0 (fun _ => .sort .zero) [.bare 83 [some 0] (fun _ => .sort .zero) (fun _ => .zero)] 84 true false false
theorem endless_wider : endless.Wider := by decide
theorem endless_alone {motive : Shape → Nat → Prop} : ∀ shape ∈ (endless.kin 0).cases, ∀ place, place < shape.fields → motive shape place :=
  have none_ : ∀ shape ∈ (endless.kin 0).cases, shape.fields = 0 := by decide
  fun shape among _ low => absurd (none_ shape among ▸ low) (Nat.not_lt_zero _)
theorem endless_right : endless.Right where
  said := .bare (fun _ => nofun) endless_alone (by decide) endless_alone nofun
  distinct := by decide
  apart := by decide
  below := Pattern.only endless_alone
  arms_below := Pattern.Direct.arms (pattern := endless) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one; exact ⟨rfl, nofun⟩
theorem endless_fits : endless.Fits world := .bare (by decide) .sort endless_alone (.bare (by decide) (fun _ => nofun) endless_alone)
/-- What is in so many functions. -/
def Term.lambdas : Term → Nat → Term
  | .lambda _ body, count + 1 => body.lambdas count
  | term, _ => term
theorem both_right : both.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [both, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [both, Level.value]
  arms_below := Pattern.Direct.arms (pattern := both) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inr (.inr (.inl ⟨_, _, rfl, rfl, rfl, rfl⟩))⟩
  k := nofun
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
  arms_below := Pattern.Direct.arms (pattern := either) (by decide)
  above := nofun
  anywhere := nofun
  k := nofun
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
  arms_below := Pattern.Direct.arms (pattern := some_of) (by decide)
  above := fun _ _ => rfl
  anywhere := nofun
  k := nofun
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
  arms_below := Pattern.Direct.arms (pattern := list) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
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
  arms_below := Pattern.Direct.arms (pattern := tree) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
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
  arms_below := Pattern.Direct.arms (pattern := pair) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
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
  arms_below := Pattern.Direct.arms (pattern := twigs) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one
theorem twigs_fits : twigs.Fits world := .bare (by decide) .sort twigs_alone (.bare (by decide) (fun _ => nofun) twigs_alone)

/-! ### Types declared together -/

/-- A tree whose branchings have as many trees as may be: a value and a forest; and a forest: none, or a tree before a forest. -/
def rose : Pattern := ⟨["u"], .successor (.parameter "u"), 1, fun _ => .sort (.successor (.parameter "u")),
  [⟨42, 0, fun _ => .sort .zero, [.bare 43 [none, some 1] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))], 44⟩,
   ⟨45, 0, fun _ => .sort .zero, [.bare 46 [] (fun _ => .bound 0) (fun _ => .zero), .bare 47 [some 0, some 1] (fun _ => .bound 0) (fun _ => .zero)], 48⟩], true, false, false, false⟩
theorem rose_bare : ∀ kin ∈ rose.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → (rose.kin (shape.kin own)).indices = 0 := by decide
theorem rose_right : rose.Right where
  said := by
    refine ⟨?_, ?_, ?_, by decide, Pattern.Direct.arms (by decide), ?_, ?_, ?_, Pattern.Direct.arms (by decide), ?_⟩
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
  arms_below := Pattern.Direct.arms (pattern := rose) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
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
  arms := Pattern.Direct.arms (pattern := rose) (by decide)
  aims := by
    intro kin one shape among own low
    rw [rose_bare kin one shape among own low]; exact nofun
  targets := by simp [rose]
  names := by
    refine ⟨?_, ?_, ?_, Pattern.Direct.arms (by decide), ?_, ?_⟩
    · simp [rose, Term.uses]
    · simp [rose]
    · simp [rose, Term.uses]
    · intro kin one shape among own low
      rw [rose_bare kin one shape among own low]; exact fun _ => nofun
    · simp [rose]
#print axioms rose_right
/-- What the recursor of the trees computes to at a branching asks that of the forests: `(T, motive, motives, branch, none, more, value, forest) ↦ branch(value, forest, recursor'(T, motive, motives, branch, none, more, forest))`. -/
theorem rose_next : ((rose.facts 0 (rose.kin 0)).rules[0]?.map fun rule => rule.lambdas 8) = some ((Term.bound 4).applied ([1, 0].map .bound ++ [.apply ((Term.constant 48 [.parameter "motive level", .parameter "u"]).applied ([7, 6, 5, 4, 3, 2].map .bound)) (.bound 0)])) := rfl

/-! ### Types whose cases hold functions giving values of them -/

/-- That whatever stands before a value stands so too, `Acc`: `(A: Sort u) → (R: A → A → Prop) → A → Prop` with the case `(x: A) → ((y: A) → R(y, x) → Acc(A, R, y)) → Acc(A, R, x)`. -/
def founded : Pattern := .alone ["u"] .zero 72 2 (fun | 0 => .sort (.parameter "u") | _ => .pi (.bound 0) (.pi (.bound 1) (.sort .zero))) 1 (fun _ => .bound 1)
  [⟨73, [none, some 0], fun _ => .bound 1, fun _ => .parameter "u", fun _ _ => .bound 1, fun _ => .bound 0, fun _ => 2, fun _ => fun | 0 => .bound 2 | _ => .apply (.apply (.bound 2) (.bound 0)) (.bound 1), fun _ => fun | 0 => .parameter "u" | _ => .zero⟩] 74 false false true
/-- A tree with a value at each branching and a branch for each value of the type that one names: `(A: Type u) → (B: A → Type u) → Type u` with the case `(a: A) → (B(a) → W(A, B)) → W(A, B)`. -/
def spread : Pattern := bare_type ["u"] (.successor (.parameter "u")) 75 2 (fun | 0 => .sort (.successor (.parameter "u")) | _ => .pi (.bound 0) (.sort (.successor (.parameter "u"))))
  [⟨76, [none, some 0], fun _ => .bound 1, fun _ => .successor (.parameter "u"), fun _ _ => .sort .zero, fun _ => .sort .zero, fun _ => 1, fun _ _ => .apply (.bound 1) (.bound 0), fun _ _ => .successor (.parameter "u")⟩] 77 true false false
theorem at_first {motive : Nat → Prop} (first : motive 0) : ∀ own, own < 1 → motive own := fun _ low => Nat.lt_one_iff.mp low ▸ first
theorem at_both {motive : Nat → Prop} (first : motive 0) (next : motive 1) : ∀ own, own < 2 → motive own := fun own low => match own, low with | 0, _ => first | 1, _ => next
theorem founded_right : founded.Right where
  said := {
    params := at_both (by simp [founded, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]) (by simp [founded, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters])
    indices := Pattern.only (at_first ⟨Nat.le_refl _, rfl, nofun⟩)
    fields := Pattern.only (Pattern.only_case (at_first ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩))
    own := by decide
    arms := Pattern.only (Pattern.only_case (at_first (at_both ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩ ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩)))
    aims := Pattern.only (Pattern.only_case (at_first (at_first ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩)))
    targets := Pattern.only (Pattern.only_case (at_first ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩))
    ranks := Pattern.only (Pattern.only_case (at_first (by simp [founded, Level.parameters])))
    arm_ranks := Pattern.only (Pattern.only_case (at_first (at_both (by simp [founded, Level.parameters]) (by simp [Level.parameters]))))
    level := nofun }
  distinct := by decide
  apart := by decide
  below := fun _ _ _ _ _ _ => .inr rfl
  arms_below := fun _ _ _ _ _ _ _ _ _ => by simp [founded, Level.value]
  above := fun _ _ => rfl
  anywhere := nofun
  k := nofun
  plain := nofun
  single := Pattern.only nofun
theorem spread_right : spread.Right where
  said := {
    params := at_both (by simp [spread, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]) (by simp [spread, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters])
    indices := Pattern.only fun _ => nofun
    fields := Pattern.only (Pattern.only_case (at_first ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩))
    own := by decide
    arms := Pattern.only (Pattern.only_case (at_first (at_first ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩)))
    aims := Pattern.only (Pattern.only_case (at_first fun _ => nofun))
    targets := Pattern.only (Pattern.only_case fun _ => nofun)
    ranks := Pattern.only (Pattern.only_case (at_first (by simp [spread, Level.parameters])))
    arm_ranks := Pattern.only (Pattern.only_case (at_first (at_first (by simp [spread, Level.parameters]))))
    level := by simp [spread, Level.parameters] }
  distinct := by decide
  apart := by decide
  below := by simp [spread, Level.value]
  arms_below := by simp [spread, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := nofun
  single := Pattern.only fun _ shape one => by cases one; exact ⟨rfl, nofun⟩
/-- As `fresh`, where the types of the binders are over those before. -/
macro "fresh_in" pattern:ident listed:term : tactic => `(tactic| exact .listed $listed (by decide) (by decide) (by simp [$pattern:ident, Hypotheses.with, Hypotheses.none, Term.placed, Term.frees]))
/-- What two functions have, one after the other, is given to the first. -/
theorem Typed.given {h : Hypotheses} {function argument domain body : Term} (one : Typed world h function (.pi domain body)) (other : Typed world h argument domain) : Typed world h (.apply function argument) (body.placed [argument] 0) := .apply one (.here _) (fun _ is => .named is) other (.here _)
/-- The rules let it in wherever it is. -/
theorem founded_fits : founded.Fits world := by
  -- a relation of the first variable's values
  have relation {h : Hypotheses} (known : h 1 = some (.sort (.parameter "u"))) : Typed world h (.pi (.free 1) (.pi (.free 1) (.sort .zero))) (.sort (.imax (.parameter "u") (.imax (.parameter "u") (.successor .zero)))) :=
    .function_type (key := 20) (.free known) (.listed [1] (by decide) (by decide) (by simp [known, Term.frees])) (.function_type (key := 21) (.free (by simp [Hypotheses.with, known])) (.listed [1] (by decide) (by decide) (by simp [Hypotheses.with, known, Term.frees])) .sort)
  have over {inner type kind : Term} (typed : Typed world ((Hypotheses.none.with 1 (.sort (.parameter "u"))).with 2 (.pi (.free 1) (.pi (.free 1) (.sort .zero)))) (inner.placed [.free 1] 1 |>.read 2) type) (bare : inner.frees = []) (is : (type.enclosed 2 false 0).enclosed 1 false 1 = kind) :
      Typed world .none (.lambda (.sort (.parameter "u")) (.lambda (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) inner)) (.pi (.sort (.parameter "u")) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) kind)) :=
    .function .sort (key := 1) (.listed [] (by decide) (by simp [Term.frees, bare]) (by simp)) (.function (relation rfl) (key := 2) (.listed [1] (by decide) (by
      intro term among id is
      rcases List.mem_cons.mp among with rfl | among
      · simpa [Term.frees, Term.placed] using is
      · obtain rfl := List.mem_singleton.mp among
        exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) typed rfl) (by rw [← is]; rfl)
  have header {h : Hypotheses} : Typed world h (founded.header (founded.kin 0)) (.sort (.imax (.successor (.parameter "u")) (.imax (.imax (.parameter "u") (.imax (.parameter "u") (.successor .zero))) (.imax (.parameter "u") (.successor .zero))))) :=
    .function_type .sort (key := 1) (.listed [] (by decide) (by decide) (by simp)) (.function_type (relation (by simp [founded, Hypotheses.with])) (key := 2) (.listed [1] (by decide) (by decide) (by simp [founded, Hypotheses.with, Term.frees])) (.function_type (.free (key := 1) (by simp [founded, Hypotheses.with])) (key := 3) (.listed [1] (by decide) (by decide) (by simp [founded, Hypotheses.with, Term.frees])) .sort))
  have related {h : Hypotheses} {a b : Int} (type : h 2 = some (.pi (.free 1) (.pi (.free 1) (.sort .zero)))) (one : h a = some (.free 1)) (other : h b = some (.free 1)) : Typed world h (.apply (.apply (.free 2) (.free a)) (.free b)) (.sort .zero) :=
    have first : Typed world h (.apply (.free 2) (.free a)) (.pi (.free 1) (.sort .zero)) := .given (.free type) (.free one)
    .given first (.free other)
  -- whatever takes what it takes, given these
  have called {h : Hypotheses} {value : Int} (type : h 6 = some (founded.header (founded.kin 0))) (one : h 1 = some (.sort (.parameter "u"))) (two : h 2 = some (.pi (.free 1) (.pi (.free 1) (.sort .zero)))) (last : h value = some (.free 1)) : Typed world h ((Term.free 6).applied [.free 1, .free 2, .free value]) (.sort .zero) :=
    have first : Typed world h (.apply (.free 6) (.free 1)) (.pi (.pi (.free 1) (.pi (.free 1) (.sort .zero))) (.pi (.free 1) (.sort .zero))) := .given (.free type) (.free one)
    have next : Typed world h (.apply (.apply (.free 6) (.free 1)) (.free 2)) (.pi (.free 1) (.sort .zero)) := .given first (.free two)
    .given next (.free last)
  exact {
    params := over (inner := .sort .zero) .sort rfl rfl
    indices := Pattern.only fun _ => over (inner := .lambda (.bound 1) (.sort .zero)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) .sort rfl) rfl rfl
    fields := Pattern.only (Pattern.only_case (at_first (over (inner := .bound 1) (.free (key := 1) rfl) rfl rfl)))
    arms := Pattern.only (Pattern.only_case (at_first (at_both
      (over (inner := .lambda (.bound 1) (.bound 2)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 1) rfl) rfl) rfl rfl)
      (over (inner := .lambda (.bound 1) (.lambda (.bound 2) (.apply (.apply (.bound 2) (.bound 0)) (.bound 1)))) (.function (.free (key := 1) rfl) (key := 3) (by fresh_in founded [1, 2]) (.function (.free (key := 1) rfl) (key := 4) (by fresh_in founded [1, 2, 3])
        (related (a := 4) (b := 3) rfl rfl rfl) rfl) rfl) rfl rfl))))
    aims := Pattern.only (Pattern.only_case (at_first fun _ => over (inner := .lambda (.bound 1) (.lambda (.bound 2) (.lambda (.apply (.apply (.bound 2) (.bound 0)) (.bound 1)) (.lambda (founded.header (founded.kin 0)) ((Term.bound 0).applied [.bound 5, .bound 4, .bound 2])))))
      (.function (.free (key := 1) rfl) (key := 3) (by fresh_in founded [1, 2]) (.function (.free (key := 1) rfl) (key := 4) (by fresh_in founded [1, 2, 3])
        (.function (related (a := 4) (b := 3) rfl rfl rfl) (key := 5) (by fresh_in founded [1, 2, 3, 4]) (.function header (key := 6) (by fresh_in founded [1, 2, 3, 4, 5])
          (called (value := 4) rfl rfl rfl rfl) rfl) rfl) rfl) rfl) rfl rfl))
    targets := Pattern.only fun _ shape among => by
      cases List.mem_singleton.mp among
      exact over (inner := .lambda (.bound 1) (.lambda (founded.header (founded.kin 0)) ((Term.bound 0).applied [.bound 3, .bound 2, .bound 1])))
        (.function (.free (key := 1) rfl) (key := 3) (by fresh_in founded [1, 2]) (.function header (key := 6) (by fresh_in founded [1, 2, 3])
          (called (value := 3) rfl rfl rfl rfl) rfl) rfl) rfl rfl
    names := {
      params := at_both (by simp [founded, Term.uses]) (by simp [founded, Term.uses])
      indices := Pattern.only (at_first (by simp [Term.uses]))
      fields := Pattern.only (Pattern.only_case (at_first (by simp [Term.uses])))
      arms := Pattern.only (Pattern.only_case (at_first (at_both (by simp [Term.uses]) (by simp [Term.uses]))))
      aims := Pattern.only (Pattern.only_case (at_first (at_first (by simp [Term.uses]))))
      targets := Pattern.only (Pattern.only_case (at_first (by simp [Term.uses]))) } }
theorem spread_fits : spread.Fits world := by
  have over {inner type kind : Term} (typed : Typed world ((Hypotheses.none.with 1 (.sort (.successor (.parameter "u")))).with 2 (.pi (.free 1) (.sort (.successor (.parameter "u"))))) (inner.placed [.free 1] 1 |>.read 2) type) (bare : inner.frees = []) (is : (type.enclosed 2 false 0).enclosed 1 false 1 = kind) :
      Typed world .none (.lambda (.sort (.successor (.parameter "u"))) (.lambda (.pi (.bound 0) (.sort (.successor (.parameter "u")))) inner)) (.pi (.sort (.successor (.parameter "u"))) (.pi (.pi (.bound 0) (.sort (.successor (.parameter "u")))) kind)) :=
    .function .sort (key := 1) (.listed [] (by decide) (by simp [Term.frees, bare]) (by simp)) (.function (.function_type (.free (key := 1) rfl) (key := 3) (by fresh [1]) .sort) (key := 2) (.listed [1] (by decide) (by
      intro term among id is
      rcases List.mem_cons.mp among with rfl | among
      · simpa [Term.frees, Term.placed] using is
      · obtain rfl := List.mem_singleton.mp among
        exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) typed rfl) (by rw [← is]; rfl)
  exact {
    params := over (inner := .sort .zero) .sort rfl rfl
    indices := Pattern.only nofun
    fields := Pattern.only (Pattern.only_case (at_first (over (inner := .bound 1) (.free (key := 1) rfl) rfl rfl)))
    arms := Pattern.only (Pattern.only_case (at_first (at_first (over (inner := .lambda (.bound 1) (.apply (.bound 1) (.bound 0))) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.given (.free (key := 2) rfl) (.free (key := 3) rfl)) rfl) rfl rfl))))
    aims := Pattern.only (Pattern.only_case (at_first nofun))
    targets := Pattern.only nofun
    names := {
      params := at_both (by simp [spread, Term.uses]) (by simp [spread, Term.uses])
      indices := Pattern.only fun _ => nofun
      fields := Pattern.only (Pattern.only_case (at_first (by simp [Term.uses])))
      arms := Pattern.only (Pattern.only_case (at_first (at_first (by simp [Term.uses]))))
      aims := Pattern.only (Pattern.only_case (at_first fun _ => nofun))
      targets := Pattern.only (Pattern.only_case fun _ => nofun) } }
#print axioms founded_right
#print axioms founded_fits
#print axioms spread_right
#print axioms spread_fits
/-- What is shown of a value that all before it stand before is shown with what is shown of each of these: `(A, R, motive, next, x, before) ↦ next(x, before, (y, less) ↦ recursor(A, R, motive, next, y, before(y, less)))`. -/
theorem founded_next : ((founded.facts 0 (founded.kin 0)).rules[0]?.map fun rule => rule.lambdas 6) = some ((Term.bound 2).applied [.bound 1, .bound 0, .lambda (.bound 5) (.lambda (.apply (.apply (.bound 5) (.bound 0)) (.bound 2))
  ((Term.constant 74 [.parameter "u"]).applied ([7, 6, 5, 4, 1].map .bound ++ [.apply (.apply (.bound 2) (.bound 1)) (.bound 0)])))]) := rfl
/-- And its case is as it is written. -/
theorem founded_case : founded.case_type 0 ((founded.kin 0).cases[0]'(by decide)) = .pi (.sort (.parameter "u")) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.bound 1)
  (.pi (.pi (.bound 2) (.pi (.apply (.apply (.bound 2) (.bound 0)) (.bound 1)) ((Term.constant 72 [.parameter "u"]).applied [.bound 4, .bound 3, .bound 1]))) ((Term.constant 72 [.parameter "u"]).applied [.bound 3, .bound 2, .bound 1])))) := rfl

/-! ### A proposition whose one case holds nothing, each proof of it that case -/

/-- That two values are one, of whatever types: `(A: Sort u) → A → (B: Sort u) → B → Prop` with the case `(A: Sort u) → (a: A) → Alike(A, a, A, a)`, taken apart into every level. -/
def alike : Pattern := ⟨["u"], .zero, 2, fun | 0 => .sort (.parameter "u") | _ => .bound 0, [⟨85, 2, fun | 0 => .sort (.parameter "u") | _ => .bound 0, [.direct 86 [] (fun _ => .sort .zero) (fun _ => .zero) (fun _ _ => .sort .zero) fun | 0 => .bound 1 | _ => .bound 0], 87⟩], true, false, false, true⟩
theorem alike_right : alike.Right where
  said := {
    params := at_both (by simp [alike, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]) ⟨Nat.le_refl _, rfl, nofun⟩
    indices := Pattern.only (at_both (by simp [alike, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]) ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩)
    fields := Pattern.only (Pattern.only_case fun _ => nofun)
    own := by decide
    arms := Pattern.Direct.arms (by decide)
    aims := Pattern.only (Pattern.only_case fun _ => nofun)
    targets := Pattern.only (Pattern.only_case (at_both ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩ ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩))
    ranks := Pattern.only (Pattern.only_case fun _ => nofun)
    arm_ranks := Pattern.Direct.arms (by decide)
    level := nofun }
  distinct := by decide
  apart := by decide
  below := Pattern.only (Pattern.only_case fun _ => nofun)
  arms_below := Pattern.Direct.arms (pattern := alike) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inr (.inr (.inr ⟨fun _ => rfl, _, _, rfl, rfl, rfl⟩))⟩
  k := fun _ => ⟨fun _ => rfl, _, _, rfl, rfl, rfl⟩
  plain := nofun
  single := Pattern.only nofun
theorem alike_fits : alike.Fits world := by
  have over {h : Hypotheses} {inner type kind : Term} (typed : Typed world ((h.with 1 (.sort (.parameter "u"))).with 2 (.free 1)) (inner.placed [.free 1] 1 |>.read 2) type) (bare : inner.frees = []) (is : (type.enclosed 2 false 0).enclosed 1 false 1 = kind) :
      Typed world h (.lambda (.sort (.parameter "u")) (.lambda (.bound 0) inner)) (.pi (.sort (.parameter "u")) (.pi (.bound 0) kind)) :=
    .function .sort (key := 1) (.listed [] (by decide) (by simp [Term.frees, bare]) (by simp)) (.function (level := .parameter "u") (.free (key := 1) (by simp [Hypotheses.with])) (key := 2) (.listed [1] (by decide) (by
      intro term among id is
      rcases List.mem_cons.mp among with rfl | among
      · simpa [Term.frees, Term.placed] using is
      · obtain rfl := List.mem_singleton.mp among
        exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) typed rfl) (by rw [← is]; rfl)
  -- the type of a type and of a value of it, whatever these are for
  have two {h : Hypotheses} {a b : Int} {body : Term} {level : Level} (unlike : a ≠ b) (bare : body.frees = []) (typed : Typed world ((h.with a (.sort (.parameter "u"))).with b (.free a)) body (.sort level)) (closed : ∀ values depth, body.placed values depth = body) : Typed world h (.pi (.sort (.parameter "u")) (.pi (.bound 0) body)) (.sort (.imax (.successor (.parameter "u")) (.imax (.parameter "u") level))) :=
    .function_type .sort (key := a) (.listed [] (by simp) (by simp [Term.frees, bare]) (by simp)) (.function_type (level := .parameter "u") (.free (key := a) (by simp [Hypotheses.with])) (key := b) (.listed [a] (by simp [unlike.symm]) (by
      intro term among id is
      rcases List.mem_cons.mp among with rfl | among
      · simpa [Term.frees, Term.placed] using is
      · obtain rfl := List.mem_singleton.mp among
        exact (Term.placed_frees is).elim (by simp [bare]) (by simp [Term.frees])) (by simp [Hypotheses.with, Term.frees])) (by rw [Term.read, closed, closed]; exact typed))
  have header {h : Hypotheses} : Typed world h (alike.header (alike.kin 0)) (.sort (.imax (.successor (.parameter "u")) (.imax (.parameter "u") (.imax (.successor (.parameter "u")) (.imax (.parameter "u") (.successor .zero)))))) :=
    two (a := 1) (b := 2) (by decide) rfl (two (a := 3) (b := 4) (by decide) rfl .sort fun _ _ => rfl) fun _ _ => rfl
  have called {h : Hypotheses} (type : h 6 = some (alike.header (alike.kin 0))) (one : h 1 = some (.sort (.parameter "u"))) (two : h 2 = some (.free 1)) : Typed world h ((Term.free 6).applied [.free 1, .free 2, .free 1, .free 2]) (.sort .zero) :=
    have first : Typed world h (.apply (.free 6) (.free 1)) (.pi (.free 1) (.pi (.sort (.parameter "u")) (.pi (.bound 0) (.sort .zero)))) := .given (.free type) (.free one)
    have next : Typed world h (.apply (.apply (.free 6) (.free 1)) (.free 2)) (.pi (.sort (.parameter "u")) (.pi (.bound 0) (.sort .zero))) := .given first (.free two)
    have last : Typed world h (.apply (.apply (.apply (.free 6) (.free 1)) (.free 2)) (.free 1)) (.pi (.free 1) (.sort .zero)) := .given next (.free one)
    .given last (.free two)
  exact {
    params := over (inner := .sort .zero) .sort rfl rfl
    indices := Pattern.only fun _ => over (inner := .lambda (.sort (.parameter "u")) (.lambda (.bound 0) (.sort .zero))) (.function .sort (key := 3) (by fresh [1, 2]) (.function (.free (key := 3) rfl) (key := 4) (by fresh_in alike [1, 2, 3]) .sort rfl) rfl) rfl rfl
    fields := Pattern.only (Pattern.only_case nofun)
    arms := Pattern.Direct.arms (pattern := alike) (by decide)
    aims := Pattern.only (Pattern.only_case nofun)
    targets := Pattern.only fun _ shape among => by
      cases List.mem_singleton.mp among
      exact over (inner := .lambda (alike.header (alike.kin 0)) ((Term.bound 0).applied [.bound 2, .bound 1, .bound 2, .bound 1])) (.function header (key := 6) (by fresh_in alike [1, 2]) (called rfl rfl rfl) rfl) rfl rfl
    names := {
      params := at_both (by simp [alike, Term.uses]) (by simp [alike, Term.uses])
      indices := Pattern.only (at_both (by simp [Term.uses]) (by simp [Term.uses]))
      fields := Pattern.only (Pattern.only_case fun _ => nofun)
      arms := Pattern.Direct.arms (by decide)
      aims := Pattern.only (Pattern.only_case fun _ => nofun)
      targets := Pattern.only (Pattern.only_case (at_both (by simp [Term.uses]) (by simp [Term.uses]))) } }
#print axioms alike_right
#print axioms alike_fits
/-- Its recursor takes each proof for the case. -/
theorem alike_one : (alike.facts 0 (alike.kin 0)).k = true ∧ alike.levels = ["motive level", "u"] := ⟨rfl, rfl⟩
end Language.Kernel
