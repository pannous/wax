/- The kernel's `equal`: a pair kept, or both computed and compared by the rules, with the answer kept. -/
import definitional
import multiplying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}

/-- What a term computed with its definitions left folded comes to. -/
abbrev Folds (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
  Calls (checking depth) (key% "computed_folded (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Result world term))
macro "ruling% " name:str : term => `(variable% $name ∈ "equal_by_rules (Checker, Term, Term) -> bool")
/-- Both sides of a comparison after rounds of unfolding. -/
def Unfolding (world : World) (types : List Term) (s : Site) (state : State) (one other : Term) (now : State) : Prop := ∃ types' objects u v left right, Since world types s state.objects types' objects ∧ now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧
  now.read (ruling% "c") = some (.object s.checker) ∧ now.read (ruling% "left") = some u ∧ now.read (ruling% "right") = some v ∧ Held (s.seen objects) left u ∧ Held (s.seen objects) right v ∧ Computes world types' one left ∧ Computes world types' other right
/-- One side unfolded once and computed: `held5` tells of the new one, `computed` what it was made of. -/
syntax "refolds " ident ident ident " then " tacticSeq : tactic
set_option hygiene false in
open Lean in
macro_rules
  | `(tactic| refolds $since $held $computes then $goes) => `(tactic| (
    onward unfolds depth (by omega) (state := State.mk _ _ _ _) (by exact Since.stands $since) (by exact shares) (by exact $held) (And.right $computes)
    rintro found _ ⟨types4, objects4, rfl, since4, rfl | ⟨⟨address, rfl⟩, between, held4, next4⟩⟩
    · turning [read_made, write_made, c_is, left_is, right_is, ↓term_absent.calls]
      onward folds depth (by omega) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact Held.seen since4.sees $held) (And.right (Computes.since $computes since4))
      rintro folded _ ⟨types5, objects5, rfl, since5, result, held5, next5⟩
      have computed := (Computes.since $computes (since4.then since5)).then next5
      ($goes)
    · turning [read_made, write_made, c_is, left_is, right_is, ↓(term_there _).calls]
      onward folds depth (by omega) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact held4) next4.2
      rintro folded _ ⟨types5, objects5, rfl, since5, result, held5, next5⟩
      have computed := ((Computes.since $computes (since4.then since5)).then (next4.since since5)).then next5
      ($goes)))
theorem equal_by_rules_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) (folds : ∀ less, less < depth → Folds world less) (unfolds : ∀ less, less < depth → Step (key% "unfolded (Checker, Term) -> Term?") world less)
    {one other : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) (fits : Fit world types 0 one) (fits' : Fit world types 0 other) :
    Calls (checking depth) (key% "equal_by_rules (Checker, Term, Term) -> bool") [.object s.checker, x, y] state (Comes world types s state (Equals world one other)) := by
  refine Calls.right (function := function% "equal_by_rules (Checker, Term, Term) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  have less : Below world depth := less.under (by omega)
  straight []
  onward proofs_equal_comes depth less (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (by exact hy) fits fits'
  rintro _ _ ⟨types1, objects1, rfl, since1, yes, rfl, means⟩
  straight []
  refine ⟨fun is => ⟨types1, since1, true, rfl, fun _ => means is⟩, fun _ => ?_⟩
  refine Meets.turns (Unfolding world types s state one other) ?_ _ ⟨types1, objects1, x, y, one, other, since1, rfl, rfl, rfl, by reads, by reads, by reads, hx.seen since1.sees, hy.seen since1.sees, .here (since1.fits fits), .here (since1.fits fits')⟩
  rintro ⟨locals, _, _, _⟩ ⟨types1, objects1, u, v, left, right, since1, rfl, rfl, rfl, c_is, left_is, right_is, hu, hv, computes, computes'⟩
  have c_is (objects : List Object) : (State.mk locals state.globals objects state.world).read (ruling% "c") = some (.object s.checker) := c_is
  have left_is (objects : List Object) : (State.mk locals state.globals objects state.world).read (ruling% "left") = some u := left_is
  have right_is (objects : List Object) : (State.mk locals state.globals objects state.world).read (ruling% "right") = some v := right_is
  have joins {types' : List Term} {before objects : List Object} (since : Since world types1 s before types' objects) (is : Equal world (typedBy types') left right) : Equal world (typedBy types') one other := .past (since.later computes.1) (.past is (.turned (since.later computes'.1)))
  turning [read_made, write_made, c_is, left_is, right_is]
  onward same_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hu) (by exact hv)
  rintro _ _ ⟨types2, objects2, rfl, since2, yes, rfl, means⟩
  cases yes
  case true =>
    turning [read_made, write_made, c_is, left_is, right_is]
    exact ⟨types2, since1.then (by exact since2), true, rfl, fun _ => joins (by exact since2) (means rfl ▸ .here _)⟩
  turning [read_made, write_made, c_is, left_is, right_is]
  onward alike_comes depth less (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact hu.seen since2.sees) (by exact hv.seen since2.sees) (since2.fits computes.2) (since2.fits computes'.2)
  rintro _ _ ⟨types3, objects3, rfl, since3, yes, rfl, means⟩
  have next := since2.then since3
  cases yes
  case true =>
    turning [read_made, write_made, c_is, left_is, right_is]
    exact ⟨types3, since1.then (by exact next), true, rfl, fun _ => joins (by exact next) (means rfl)⟩
  turning [read_made, write_made, c_is, left_is, right_is]
  onward unfolding_place_is whole depth (State.mk _ _ _ _) (by exact since3.stands) (by exact hu.seen next.sees)
  rintro _ _ ⟨rfl, place, rfl⟩
  turning [read_made, write_made, c_is, left_is, right_is]
  onward unfolding_place_is whole depth (State.mk _ _ _ _) (by exact since3.stands) (by exact hv.seen next.sees)
  rintro _ _ ⟨rfl, place', rfl⟩
  have since := since1.then next
  have hu := hu.seen next.sees
  have hv := hv.seen next.sees
  have computes := computes.since next
  have computes' := computes'.since next
  by_cases ended : place = 0 ∧ place' = 0
  · obtain ⟨rfl, rfl⟩ := ended
    turning [read_made, write_made, c_is, left_is, right_is, ↓(same_ints _ _).calls, on_value_left, on_rounds_left]
    onward unlike_equal_comes whole depth less (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact hu) (by exact hv) computes.2 computes'.2
    rintro _ _ ⟨types4, objects4, rfl, since4, yes, rfl, means⟩
    exact ⟨types4, _, rfl, since.then since4, yes, rfl, fun is => .past (since4.later computes.1) (.past (means is) (.turned (since4.later computes'.1)))⟩
  turning [read_made, write_made, c_is, left_is, right_is, ↓(same_ints _ _).calls]
  refine (fun rest => ⟨fun a => ⟨fun b => absurd ⟨a, b⟩ ended, fun _ => rest⟩, fun _ => rest⟩) ?_
  by_cases low : place' ≤ place <;> by_cases high : place ≤ place'
  · turning [read_made, write_made, c_is, left_is, right_is, ↓(at_least _ _).calls, low, high]
    refolds since hu computes then
      turning [read_made, write_made, c_is, left_is, right_is, ↓(at_least _ _).calls, low, high]
      have since := (since.then since4).then since5
      have hu := held5
      have hv := hv.seen (since4.then since5).sees
      have computes := computed
      have computes' := computes'.since (since4.then since5)
      clear since4 since5 held5 computed
      refolds since hv computes' then
        turning [read_made, write_made, c_is, left_is, right_is]
        exact ⟨_, _, _, _, _, _, (since.then since4).then since5, rfl, rfl, rfl, by carried (c_is []), by simp [State.read, State.write, lookup_replaced], by carried (right_is []), hu.seen (since4.then since5).sees, held5, computes.since (since4.then since5), computed⟩
  · turning [read_made, write_made, c_is, left_is, right_is, ↓(at_least _ _).calls, low, high]
    refolds since hu computes then
      turning [read_made, write_made, c_is, left_is, right_is, ↓(at_least _ _).calls, low, high]
      exact ⟨_, _, _, _, _, right, (since.then since4).then since5, rfl, rfl, rfl, by carried (c_is []), by carried (left_is []), by carried (right_is []), held5, hv.seen (since4.then since5).sees, computed, computes'.since (since4.then since5)⟩
  · turning [read_made, write_made, c_is, left_is, right_is, ↓(at_least _ _).calls, low, high]
    refolds since hv computes' then
      turning [read_made, write_made, c_is, left_is, right_is]
      exact ⟨_, _, _, _, left, _, (since.then since4).then since5, rfl, rfl, rfl, by carried (c_is []), by carried (left_is []), by carried (right_is []), hu.seen (since4.then since5).sees, held5, computes.since (since4.then since5), computed⟩
  · omega
theorem equal_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) (folds : ∀ less, less < depth → Folds world less) (unfolds : ∀ less, less < depth → Step (key% "unfolded (Checker, Term) -> Term?") world less)
    {one other : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) (fits : Fit world types 0 one) (fits' : Fit world types 0 other) :
    Calls (checking depth) (key% "equal (Checker, Term, Term) -> bool") [.object s.checker, x, y] state (Comes world types s state (Equals world one other)) := by
  refine Calls.right (function := function% "equal (Checker, Term, Term) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  have less : Below world depth := less.under (by omega)
  straight []
  onward same_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact hy)
  rintro _ _ ⟨types1, objects1, rfl, since1, yes, rfl, means⟩
  cases yes
  case true =>
    straight []
    exact ⟨types1, since1, true, rfl, fun _ => means rfl ▸ .here _⟩
  obtain ⟨steps, budget, depth_, fields⟩ := since1.stands.reads
  straight [fields, Site.fields, List.lookup]
  onward kept_pair_comes depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hx.seen since1.sees) (by exact hy.seen since1.sees)
  rintro _ _ ⟨types2, objects2, rfl, since2, yes, rfl, means⟩
  have since := since1.then since2
  cases yes
  case true =>
    straight []
    exact ⟨types2, since, true, rfl, means⟩
  obtain ⟨steps, budget, depth_, fields⟩ := since2.stands.reads
  straight [fields, Site.fields, List.lookup]
  onward kept_pair_comes depth (state := State.mk _ _ _ _) (by exact since2.stands) (by exact hy.seen since.sees) (by exact hx.seen since.sees)
  rintro _ _ ⟨types3, objects3, rfl, since3, yes, rfl, means⟩
  have since := since.then since3
  cases yes
  case true =>
    straight []
    exact ⟨types3, since, true, rfl, fun is => .turned (means is)⟩
  straight []
  onward stepped_comes depth (state := State.mk _ _ _ _) (by exact since3.stands)
  rintro _ _ ⟨types4, objects4, rfl, since4, -⟩
  have since := since.then since4
  straight []
  onward folds depth (by omega) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact hx.seen since.sees) (since.fits fits)
  rintro u _ ⟨types5, objects5, rfl, since5, left, held5, computes⟩
  straight []
  onward folds depth (by omega) (state := State.mk _ _ _ _) (by exact since5.stands) (by exact shares) (by exact hy.seen (since.then since5).sees) ((since.then since5).fits fits')
  rintro v _ ⟨types6, objects6, rfl, since6, right, held6, computes'⟩
  straight []
  onward equal_by_rules_comes whole depth less (fun _ _ => folds _ (by omega)) (fun _ _ => unfolds _ (by omega)) (state := State.mk _ _ _ _) (by exact since6.stands) (by exact shares) (by exact held5.seen since6.sees) (by exact held6) (since6.fits computes.2) computes'.2
  rintro _ _ ⟨types7, objects7, rfl, since7, yes, rfl, means⟩
  have since := ((since.then since5).then since6).then since7
  cases yes
  · straight []
    exact since.no
  have equal : Equal world (typedBy types7) one other := .past ((since6.then since7).later computes.1) (.past (means rfl) (.turned (since7.later computes'.1)))
  obtain ⟨steps, budget, depth_, fields⟩ := since7.stands.reads
  straight [fields, Site.fields, List.lookup]
  onward equality_kept depth (state := State.mk _ _ _ _) (by exact since7.stands) (by exact hx.seen since.sees) (by exact hy.seen since.sees) equal
  rintro _ _ ⟨types8, objects8, rfl, since8, -⟩
  straight []
  exact ⟨types8, since.then since8, true, rfl, fun _ => since8.later equal⟩
rests_on equal_comes
end Language.Kernel
