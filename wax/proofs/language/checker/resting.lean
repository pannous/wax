/- The constants of a term, and what a list of ints has. -/
import gathering
import casing
import admitting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The constants of a term, in a list of their own: each is one of the objects before, of an id the term uses, and every such id has one. -/
theorem constants_in_is (depth : Nat) {before : List Object} {term : Term} {x : Value} (state : State) (hx : Held before term x) (sees : Sees before state.objects) (low : before.length ≤ state.objects.length) :
    Calls (checking depth) (key% "constants_in (Term) -> list<Term>") [x] state (Right fun value after => ∃ more place items, value = .object place ∧ after = { state with objects := state.objects ++ more } ∧ state.objects.length ≤ place ∧ (state.objects ++ more)[place]? = some (.list items) ∧
      (∀ item ∈ items, ∃ id, Named before id item ∧ term.uses id) ∧ ∀ id, term.uses id → ∃ item ∈ items, Named before id item) := by
  refine Calls.right (function := function% "constants_in (Term) -> list<Term>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  have start : Gathering "map<int, Term>" (OnlyAt term.uses (Named before)) before (state.objects.length + 3, state.objects.length, state.objects.length + 1, state.objects.length + 2) (fun _ => False) (state.objects ++ [Object.list [], .list [], .list [], .record "map<int, Term>" [("keys", .object state.objects.length), ("values", .object (state.objects.length + 1)), ("slots", .object (state.objects.length + 2))]]) :=
    ⟨Sees.then sees (Sees.more _), by simp; omega, [], [], ⟨by simp, by simp, by simp, ⟨[], Slots.none, by simp⟩, by simp, by simp, by simp, rfl⟩, by simp, by simp⟩
  onward gathered_is hx depth (m := (state.objects.length + 3, state.objects.length, state.objects.length + 1, state.objects.length + 2)) _ term.uses _ (fun _ is => is) (by simpa using start)
  rintro _ ⟨_, _, objects, _⟩ ⟨rfl, went⟩
  obtain ⟨globals_, output, long, same, -, -, keys, values, mapped, all, there_⟩ := went
  simp only at globals_ output; subst globals_ output
  have long : state.objects.length + 4 ≤ objects.length := by simpa using long
  obtain ⟨more, rfl⟩ := begins (before := state.objects) (objects := objects) (by omega) fun address low => by
    rw [same address (by simp; omega) (by simp; omega)]; simp only [List.append_assoc]; exact List.getElem?_append_left low
  have values_is := fun locals post => terms_held_values (State.mk locals state.globals (state.objects ++ more) state.world) mapped post
  have copied : ∀ locals, Calls exported (key% "values (map<int, Term>) -> list<Term>") [.object (state.objects.length + 1 + 1 + 1)] (State.mk locals state.globals (state.objects ++ more) state.world) (Right fun value after => Joined (State.mk locals state.globals (state.objects ++ more) state.world) values value after) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓values_is]
    ending term_list_copy _ (by exact mapped.2.2.1)
    rintro _ _ ⟨more', place, rfl, rfl, low, there⟩
    exact ⟨more', place, rfl, rfl, low, there⟩
  straight []
  onward copied _
  rintro _ _ joined
  straight []
  obtain ⟨more', place, rfl, rfl, high, there⟩ := joined
  have one : keys.length = values.length := mapped.2.2.2.2.2.2.2
  refine ⟨more ++ more', place, rfl, by simp, by simp at high; omega, values, by simpa using there, fun item among => ?_, fun id names => ?_⟩
  · obtain ⟨at_, within, is⟩ := List.mem_iff_getElem.mp among
    exact ⟨_, all at_ _ item (List.getElem?_eq_getElem (by omega)) (by rw [List.getElem?_eq_getElem within]; exact congrArg some is)⟩
  · obtain ⟨at_, within, is⟩ := List.mem_iff_getElem.mp (there_ id (.inr names))
    exact ⟨values[at_], List.getElem_mem _, (all at_ _ _ (by rw [List.getElem?_eq_getElem within, is]) (List.getElem?_eq_getElem (by omega))).1⟩
rests_on constants_in_is

list_sought int_list "int"
/-- Whether a question is true of an item of a list. -/
theorem int_list_any {items : List Value} {list : Nat} {key : String} {held : List (String × Value)} (fits : Nat → Prop) (state : State) (there : state.objects[list]? = some (.list items))
    (asks : ∀ (done : Nat) item (locals : List (String × Value)), items[done]? = some item → Calls exported key [item] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ fits done)) held) :
    Calls exported (key% "any (list<int>, (int) -> bool) -> bool") [.object list, .function key held] state (Right fun value after => after = state ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ ∃ place, place < items.length ∧ fits place)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward int_list_sought fits (State.mk _ _ _ _) (by exact there) asks
  rintro _ _ ⟨rfl, ⟨rfl, none⟩ | ⟨place, rfl, within, is, -⟩⟩
  · straight [↓(above _ _).calls]
    exact none
  · straight [↓(above _ _).calls]
    exact ⟨place, within, is⟩
/-- Whether a list has an int. -/
theorem int_list_contains {ints : List Int} {list : Nat} (x : Int) (state : State) (there : state.objects[list]? = some (.list (ints.map .int))) :
    Calls exported (key% "contains (list<int>, int) -> bool") [.object list, .int x] state (Right fun value after => after = state ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ x ∈ ints)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  have any := fun locals => int_list_any (key := key% "λ (fn λ<int>, int) -> bool" ∈ "contains (list<int>, int) -> bool") (held := [(variable% "item" ∈ "contains (list<int>, int) -> bool", .int x)]) (fun place => ints[place]? = some x) (State.mk locals state.globals state.objects state.world) there fun done item locals is => by
    obtain ⟨n, given, rfl⟩ : ∃ n, ints[done]? = some n ∧ Value.int n = item := by simpa using is
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓(same_ints _ _).calls]
    rw [given]; simp
  ending any _
  rintro _ _ ⟨rfl, yes, rfl, means⟩
  exact ⟨rfl, yes, rfl, means.trans ⟨fun ⟨_, _, is⟩ => List.mem_of_getElem? is, fun among => let ⟨place, is⟩ := List.mem_iff_getElem?.mp among; ⟨place, by simpa using (List.getElem?_eq_some_iff.mp is).1, is⟩⟩⟩
rests_on int_list_contains

/-- What a variable holds, through the ones written since. -/
macro "looks" " [" h:term "]" : term => `(by first | exact $h | (reads [$h:term]; done) | (simp [State.counting, State.read, write_made, lookup_replaced, limitOf, List.lookup]; done) | (have looked := $h; try simp [State.read, limitOf] at looked; simp [State.counting, State.read, write_made, lookup_replaced, limitOf, List.lookup, looked]))
end Language.Kernel
