/- What is judged before it is known to fit: the level of a term whose variables have types. -/
import knotted
import blocks
import given_types
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types : List Term} {s : Site}

/-- `type_of`, of a term whose variables have types: it fits, and so does its type. -/
theorem type_known_comes (whole : world.Whole) (depth : Nat) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (known : term.Known types) :
    Calls (checking depth) (key% "type_of (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state fun types' objects value => ∃ type, Held objects type value ∧ Typed world (typedBy types') term type ∧ Fit world types' 0 term ∧ Fit world types' 0 type ∧ term.Owns s.names) := by
  refine Calls.right (function := function% "type_of (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward judgements whole depth (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) known
  rintro made _ ⟨types1, objects1, rfl, since1, judged⟩
  obtain ⟨type, one, y, z, rfl, there, hy, hz, typed, fits, fits'⟩ := judged.parts
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  exact ⟨types1, since1, type, hz, typed, fits, fits', judged.owns⟩
/-- `level_of`, of a term whose variables have types: it fits, and it lies in a level. -/
theorem level_known_comes (whole : world.Whole) (depth : Nat) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (known : term.Known types) :
    Calls (checking depth) (key% "level_of (Checker, Term) -> Level") [.object s.checker, x] state (Comes world types s state fun types' _ value => ∃ level, value = Level.held level ∧ Ranks world (typedBy types') term level ∧ Fit world types' 0 term ∧ term.Owns s.names) := by
  refine Calls.right (function := function% "level_of (Checker, Term) -> Level") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward type_known_comes whole depth (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) known
  rintro t _ ⟨types1, objects1, rfl, since1, sort, held1, typed, fits, fits1, owns⟩
  straight []
  onward (kernel whole depth).computed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact held1) fits1
  rintro t _ ⟨types2, objects2, rfl, since2, result, held2, computes⟩
  straight []
  ending sort_level_is depth (state := State.mk _ _ _ _) (by exact since2.stands) (by exact held2)
  rintro value _ ⟨rfl, level, rfl, rfl⟩
  exact ⟨types2, _, rfl, since1.then since2, level, rfl, ⟨sort, since2.typed typed, computes.1⟩, since2.fits fits, owns⟩
/-- The same beside objects that change. -/
theorem Beside.level_known (whole : world.Whole) (depth : Nat) {held : List (Nat × Object)} {term : Term} {x : Value} {state : State} (h : Beside world types s held state.objects) (shares : state.globals = s.shared) (hx : Held ((s.by held).seen state.objects) term x) (known : term.Known types) :
    Calls (checking depth) (key% "level_of (Checker, Term) -> Level") [.object s.checker, x] state (ComesBeside world types s held state fun types' _ value => ∃ level, value = Level.held level ∧ Ranks world (typedBy types') term level ∧ Fit world types' 0 term ∧ term.Owns s.names) :=
  h.goes fun places stands sees => level_known_comes whole depth (s := s.with places) stands shares (hx.seen sees) known
rests_on Beside.level_known
end Language.Kernel
