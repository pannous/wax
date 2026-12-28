/- `And`, `Or`, `Exists`, a pair, a list and a tree are such types with parameters, in whatever world they are declared: what `parametric.lean` asks of one is met. -/
import patterns_stand
import derivations
namespace Language.Kernel

variable {world : World}

/-- Proofs of both of two propositions. -/
def both : Pattern := ⟨[], .zero, 1, 2, fun _ => .sort .zero, 0, fun _ => .sort .zero, [.bare 2 [false, false] (fun _ => .bound 1) (fun _ => .zero)], 3, true, true, false⟩
/-- A proof of one of two propositions. -/
def either : Pattern := ⟨[], .zero, 1, 2, fun _ => .sort .zero, 0, fun _ => .sort .zero, [.bare 2 [false] (fun _ => .bound 1) (fun _ => .zero), .bare 3 [false] (fun _ => .bound 0) (fun _ => .zero)], 4, false, false, false⟩
/-- A value of a type and a proof that a property holds of it, as one proposition. -/
def some_of : Pattern := ⟨["u"], .zero, 1, 2, fun | 0 => .sort (.successor (.parameter "u")) | _ => .pi (.bound 0) (.sort .zero), 0, fun _ => .sort .zero, [.bare 2 [false, false] (fun | 0 => .bound 1 | _ => .apply (.bound 1) (.bound 0)) (fun | 0 => .successor (.parameter "u") | _ => .zero)], 3, false, false, true⟩
/-- A list of values of one type: none, or one before a list. -/
def list : Pattern := ⟨["u"], .successor (.parameter "u"), 12, 1, fun _ => .sort (.successor (.parameter "u")), 0, fun _ => .sort .zero, [.bare 13 [] (fun _ => .bound 0) (fun _ => .zero), .bare 14 [false, true] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))], 15, true, false, false⟩
/-- A value of each of two types. -/
def pair : Pattern := ⟨["u"], .successor (.parameter "u"), 16, 2, fun _ => .sort (.successor (.parameter "u")), 0, fun _ => .sort .zero, [.bare 17 [false, false] (fun _ => .bound 1) (fun _ => .successor (.parameter "u"))], 18, true, true, false⟩
/-- A tree with a value at each branching: none, or a tree, a value and a tree. -/
def tree : Pattern := ⟨["u"], .successor (.parameter "u"), 30, 1, fun _ => .sort (.successor (.parameter "u")), 0, fun _ => .sort .zero, [.bare 31 [] (fun _ => .bound 0) (fun _ => .zero), .bare 32 [true, false, true] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))], 33, true, false, false⟩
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
  said := by refine .bare rfl ?_ ?_ ?_ ?_ <;> simp [both, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [both, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inr (.inr ⟨rfl, _, rfl⟩)⟩
  plain := fun _ => ⟨rfl, rfl, _, rfl⟩
  single := fun _ shape one => by cases one; exact ⟨rfl, nofun⟩
theorem both_fits : both.Fits world := .bare rfl (of_two (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    simp only [both, List.mem_singleton] at among
    subst among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl)
  <| by refine .bare rfl ?_ ?_ <;> simp [both, Term.uses]
theorem either_right : either.Right where
  said := by refine .bare rfl ?_ ?_ ?_ ?_ <;> simp [either, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [either, Level.value]
  above := nofun
  anywhere := nofun
  plain := nofun
  single := fun _ shape one => by cases one
theorem either_fits : either.Fits world := .bare rfl (of_two (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    simp only [either, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp low
    · exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    · exact of_two (inner := .bound 0) (.free (key := 2) rfl) rfl rfl)
  <| by refine .bare rfl ?_ ?_ <;> simp [either, Term.uses]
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
    refine .bare rfl ?_ ?_ ?_ ?_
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
  below := fun _ _ _ _ => .inr rfl
  above := fun _ _ => rfl
  anywhere := nofun
  plain := nofun
  single := fun _ shape one => by cases one; exact ⟨rfl, fun _ => ⟨by decide, fun _ => Nat.succ_ne_zero _, .inr (.inr rfl)⟩⟩
theorem some_of_fits : some_of.Fits world := .bare rfl (of_property (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    cases List.mem_singleton.mp among
    match place, low with
    | 0, _ => exact of_property (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_property (inner := .lambda (.bound 1) (.apply (.bound 1) (.bound 0))) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.apply (.free (key := 2) rfl) (.here _) (fun _ is => .named is) (.free (key := 3) rfl) (.here _)) rfl) rfl rfl)
  <| by
    refine .bare rfl ?_ ?_
    · intro place low; match place, low with | 0, _ | 1, _ => simp [some_of, Term.uses]
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [some_of, Term.uses]
#print axioms some_of_right
theorem list_right : list.Right where
  said := by refine .bare rfl ?_ ?_ ?_ ?_ <;> simp [list, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [list, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := fun _ shape one => by cases one
theorem list_fits : list.Fits world := .bare rfl (.function .sort (key := 1) (by fresh []) .sort rfl)
  (fun shape among place low => by
    simp only [list, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · obtain rfl := Nat.lt_one_iff.mp low
      exact .function (domain := .sort (.successor (.parameter "u"))) (body := .bound 0) .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl)
  <| by refine .bare rfl ?_ ?_ <;> simp [list, Term.uses]
#print axioms list_right
theorem tree_right : tree.Right where
  said := by refine .bare rfl ?_ ?_ ?_ ?_ <;> simp [tree, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [tree, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := fun _ shape one => by cases one
theorem tree_fits : tree.Fits world := .bare rfl (.function .sort (key := 1) (by fresh []) .sort rfl)
  (fun shape among place low => by
    simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · obtain rfl := Nat.lt_one_iff.mp low
      exact .function (domain := .sort (.successor (.parameter "u"))) (body := .bound 0) .sort (key := 1) (by fresh []) (.free (key := 1) rfl) rfl)
  <| by refine .bare rfl ?_ ?_ <;> simp [tree, Term.uses]
#print axioms tree_right
theorem pair_right : pair.Right where
  said := by refine .bare rfl ?_ ?_ ?_ ?_ <;> simp [pair, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [pair, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := fun _ => ⟨rfl, rfl, _, rfl⟩
  single := fun _ shape one => by cases one; exact ⟨rfl, nofun⟩
theorem pair_fits : pair.Fits world := .bare rfl (of_two (inner := .sort .zero) .sort rfl rfl)
  (fun shape among place low => by
    cases List.mem_singleton.mp among
    match place, low with
    | 0, _ => exact of_two (inner := .bound 1) (.free (key := 1) rfl) rfl rfl
    | 1, _ => exact of_two (inner := .lambda (.bound 1) (.bound 1)) (.function (.free (key := 1) rfl) (key := 3) (by fresh [1, 2]) (.free (key := 2) rfl) rfl) rfl rfl)
  <| by refine .bare rfl ?_ ?_ <;> simp [pair, Term.uses]
/-- The recursor of `And`, written out: `(a b: Prop) → (motive: And(a, b) → Sort(motive level)) → ((h: a) → (k: b) → motive(both(a, b, h, k))) → (x: And(a, b)) → motive(x)`. -/
theorem both_taken_apart : both.recursor_type = .pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.apply (.apply (.constant 1 []) (.bound 1)) (.bound 0)) (.sort (.parameter "motive level")))
    (.pi (.pi (.bound 2) (.pi (.bound 2) (.apply (.bound 2) (.apply (.apply (.apply (.apply (.constant 2 []) (.bound 4)) (.bound 3)) (.bound 1)) (.bound 0)))))
      (.pi (.apply (.apply (.constant 1 []) (.bound 3)) (.bound 2)) (.apply (.bound 2) (.bound 0)))))) := rfl
/-- And what it computes to at a list's second case: `(T, motive, none, next, first, rest) ↦ next(first, rest, recursor(T, motive, none, next, rest))`. -/
theorem list_next : (list.facts.rules[1]?.map fun rule => rule.lambdas 6) = some (.apply (.apply (.apply (.bound 2) (.bound 1)) (.bound 0)) (.apply (.apply (.apply (.apply (.apply (.constant 15 [.parameter "motive level", .parameter "u"]) (.bound 5)) (.bound 4)) (.bound 3)) (.bound 2)) (.bound 0))) := rfl
/-- At a branching of a tree what is shown of both its trees comes after all it holds: `(T, motive, none, next, left, value, right) ↦ next(left, value, right, recursor(T, motive, none, next, left), recursor(T, motive, none, next, right))`. -/
theorem tree_next : (tree.facts.rules[1]?.map fun rule => rule.lambdas 7) = some ((Term.bound 3).applied ([2, 1, 0].map .bound ++ [2, 0].map fun at_ => .apply ((Term.constant 33 [.parameter "motive level", .parameter "u"]).applied ([6, 5, 4, 3].map .bound)) (.bound at_))) := rfl
/-- And its case is given them where they stand. -/
theorem tree_case : tree.case_type (.bare 32 [true, false, true] (fun _ => .bound 0) (fun _ => .successor (.parameter "u"))) = .pi (.sort (.successor (.parameter "u"))) (.pi (.apply (.constant 30 [.parameter "u"]) (.bound 0)) (.pi (.bound 1) (.pi (.apply (.constant 30 [.parameter "u"]) (.bound 2)) (.apply (.constant 30 [.parameter "u"]) (.bound 3))))) := rfl
end Language.Kernel
