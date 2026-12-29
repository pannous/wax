/- The first item of a list that passes a test, where each test may change what the checker keeps. -/
import changing
import remembering
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- What the test of the item after `done` ones leaves: a no keeps on, a yes is this item's. -/
def Sought (kept passes : Nat → List Object → Prop) (done : Nat) (state : State) (value : Value) (after : State) : Prop :=
  ∃ (yes : Bool) (objects : List Object), value = .truth yes ∧ after = { state with objects := objects } ∧ if yes then passes done objects else kept (done + 1) objects
/-- What a search leaves: the place of the item that passes, or 0 and none does. -/
def Seeks (kept passes : Nat → List Object → Prop) (count : Nat) (state : State) (value : Value) (after : State) : Prop :=
  ∃ objects : List Object, after = { state with objects := objects } ∧ ((value = .int 0 ∧ kept count objects) ∨ ∃ place : Nat, value = .int (place + 1) ∧ place < count ∧ passes place objects)
/-- What `any` leaves. -/
def Finds (kept passes : Nat → List Object → Prop) (count : Nat) (state : State) (value : Value) (after : State) : Prop :=
  ∃ (yes : Bool) (objects : List Object), value = .truth yes ∧ after = { state with objects := objects } ∧ if yes then ∃ place < count, passes place objects else kept count objects

syntax "list_seeks " ident str : command
syntax "list_finds " ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(list_seeks $name $item) => do
    let item := item.getString
    let sought := Syntax.mkStrLit s!"index_where (list<{item}>, ({item}) -> bool) -> position"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_seeks") {depth list : Nat} {items : List Value} {key : String} {held : List (String × Value)} (kept passes : Nat → List Object → Prop) {state : State} (there : ∀ done objects, kept done objects → objects[list]? = some (.list items))
          (each : ∀ less, less < depth → ∀ done item (now : State), items[done]? = some item → kept done now.objects → now.globals = state.globals → now.world = state.world → Calls (checking less) key [item] now (Right (Sought kept passes done now)) held)
          (start : kept 0 state.objects) :
          Calls (checking depth) (key% $sought) [.object list, .function key held] state (Right (Seeks kept passes items.length state)) := by
        refine Calls.right (function := function% $sought) (by known) (by known) (by rfl) fun last _ => ?_
        straight []
        refine Meets.turns (fun now => ∃ (done : Nat) (objects : List Object), now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.read (variable% "at" ∈ $sought) = some (.int done) ∧ now.read (variable% "xs" ∈ $sought) = some (.object list) ∧
          now.read (variable% "fits" ∈ $sought) = some (.function key held) ∧ kept done objects ∧ done ≤ items.length) ?_ _
          ⟨0, _, rfl, rfl, rfl, by reads, by reads, by reads, start, by omega⟩
        rintro ⟨locals, _, _, _⟩ ⟨done, objects, rfl, rfl, rfl, at_is, xs_is, fits_is, is, few⟩
        have listed := there _ _ is
        turning [at_is, xs_is, fits_is]
        refine ($(named "_count") _ (by exact listed) _).mpr ?_
        turning [↓(below _ _).calls, ↓(added _ _).calls, at_is, xs_is, fits_is]
        refine ⟨fun inside => ?_, fun over => by have all : done = items.length := (by omega); subst all; exact ⟨_, rfl, .inl ⟨rfl, is⟩⟩⟩
        onward $(named "_item") _ _ (by exact listed)
        rintro item _ ⟨rfl, -, at_item⟩
        have at_item := at_item (by omega)
        rw [show ((done : Int) + 1 - 1).toNat = done by omega] at at_item
        turning [at_is, xs_is, fits_is]
        refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
        onward each last (by omega) done item (State.mk _ _ _ _) at_item (by exact is) rfl rfl
        rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
        cases yes
        · turning [read_made, write_made]
          exact ⟨done + 1, by simp, xs_is, fits_is, by simpa using is, by omega⟩
        · turning [read_made, write_made]
          exact ⟨_, rfl, .inr ⟨done, rfl, inside, by simpa using is⟩⟩
      rests_on $(named "_seeks"))
  | `(list_finds $name $item) => do
    let item := item.getString
    let any := Syntax.mkStrLit s!"any (list<{item}>, ({item}) -> bool) -> bool"
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    `(theorem $(named "_find") {depth list : Nat} {items : List Value} {key : String} {held : List (String × Value)} (kept passes : Nat → List Object → Prop) {state : State} (there : ∀ done objects, kept done objects → objects[list]? = some (.list items))
          (each : ∀ less, less < depth → ∀ done item (now : State), items[done]? = some item → kept done now.objects → now.globals = state.globals → now.world = state.world → Calls (checking less) key [item] now (Right (Sought kept passes done now)) held)
          (start : kept 0 state.objects) :
          Calls (checking depth) (key% $any) [.object list, .function key held] state (Right (Finds kept passes items.length state)) := by
        refine Calls.right (function := function% $any) (by known) (by known) (by rfl) fun last _ => ?_
        straight []
        onward $(named "_seeks") (state := State.mk _ _ _ _) kept passes there (fun less low => each less (by omega)) start
        rintro _ _ ⟨objects, rfl, ⟨rfl, none⟩ | ⟨place, rfl, within, is⟩⟩
        · straight [↓(above _ _).calls]
          exact ⟨false, _, rfl, rfl, none⟩
        · straight [↓(above _ _).calls]
          exact ⟨true, _, rfl, rfl, place, within, is⟩
      rests_on $(named "_find"))
list_seeks int_list "int"
list_seeks term_list "Term"
list_finds term_list "Term"
list_finds int_list "int"
end Language.Kernel
