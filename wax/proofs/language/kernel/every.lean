/- `all` and `index_where`: every item of a list passes a test. -/
import lists
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-! ### Every item of a list passes a test -/

/-- An ending with a truth that says so much: what holds where it is yes, and where it is no. -/
abbrev Says (yes no : Prop) (_ : List Object) (value : Value) : Prop := ∃ truth, value = .truth truth ∧ (truth = true → yes) ∧ (truth = false → no)
/-- A function value that answers about this item, whatever objects have come since. -/
def Tests (objects : List Object) (test item : Value) (yes no : Prop) : Prop := ∃ key held, test = .function key held ∧
  ∀ (state : State) (more : List Object), state.objects = objects ++ more → Calls exported key [item] state (New state (Says yes no)) held

theorem index_where_is {items : List Value} {list test : Value} (no : Nat → Prop) (state : State) (hl : Items state.objects items list)
    (each : ∀ place item, items[place]? = some item → Tests state.objects test item True (no place)) :
    Calls exported (key% "index_where (list<int>, (int) -> bool) -> position") [list, test] state (New state fun _ value => ∃ found : Int, value = .int found ∧ (found = 0 → ∀ place, place < items.length → no place)) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Meets.loop (fun rest now => ∃ done more, rest + done = items.length ∧ now.read (variable% "at" ∈ "index_where (list<int>, (int) -> bool) -> position") = some (.int done) ∧ now.read (variable% "xs" ∈ "index_where (list<int>, (int) -> bool) -> position") = some list ∧ now.read (variable% "fits" ∈ "index_where (list<int>, (int) -> bool) -> position") = some test ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ more ∧ ∀ place, place < done → no place) ?_ items.length _ ?_
  · rintro rest now ⟨done, more, whole, at_, xs, fits, globals, world, objects, before⟩
    have hl' : Items now.objects items list := by rw [objects]; exact hl.later more
    round_does [at_, xs, fits, ↓ints_count hl', ↓(below _ _).calls, ↓(added _ _).calls]
    refine ⟨fun inside => ?_, fun done_all => ?_⟩
    · have there : items[done]? = some items[done] := List.getElem?_eq_getElem inside
      obtain ⟨key, held, rfl, tests⟩ := each done _ there
      refine (ints_item hl' (by rfl) there (State.write now _ _) rfl _).mpr ?_
      refine ⟨key, held, rfl, (tests (State.write now _ _) more objects).new ?_⟩
      rintro value new ⟨truth, rfl, _, no_is⟩
      round_does [read_objects, locals_read, at_, xs, fits]
      refine ⟨fun _ => ⟨_, more ++ new, rfl, by simp [globals, world, objects], done + 1, rfl, by omega⟩,
        fun is_no => ⟨rest - 1, by omega, done + 1, by omega, by simp, globals, world, ⟨more ++ new, by simp [objects]⟩, fun place low => ?_⟩⟩
      by_cases here : place = done
      · subst here; exact no_is is_no
      · exact before place (by omega)
    · exact ⟨_, more, rfl, by simp [globals, world, objects], 0, rfl, fun _ place low => before place (by omega)⟩
  · exact ⟨0, [], by simp [State.read, List.lookup]⟩

/-- `all` says yes only where the test says yes of every item. -/
theorem all_is {items : List Value} {list test : Value} (yes : Nat → Prop) (state : State) (hl : Items state.objects items list)
    (each : ∀ place item, items[place]? = some item → Tests state.objects test item (yes place) True) :
    Calls exported (key% "all (list<int>, (int) -> bool) -> bool") [list, test] state (New state (Says (∀ place, place < items.length → yes place) True)) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Calls.new (index_where_is yes (State.mk _ _ _ _) hl ?_) ?_
  · intro place item there
    obtain ⟨key, held, rfl, tests⟩ := each place item there
    refine ⟨_, _, rfl, fun after more objects => Calls.of_does (function := _) (by known) (by rfl) ?_⟩
    body_does
    refine ⟨key, held, ⟨rfl, rfl⟩, (tests (State.mk _ _ _ _) more (by exact objects)).new ?_⟩
    rintro value new ⟨truth, rfl, is, _⟩
    body_does [↓(inverted _).calls]
    exact ⟨_, new, rfl, rfl, !truth, rfl, fun _ => trivial, fun no => is (by simpa using no)⟩
  · rintro value more ⟨found, rfl, none_no⟩
    body_does [↓(same_ints _ _).calls]
    exact ⟨_, more, rfl, rfl, decide (found = 0), rfl, fun is => none_no (by simpa using is), fun _ => trivial⟩
end Language.Kernel
