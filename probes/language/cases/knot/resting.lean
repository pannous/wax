/- `rests_on`: which axioms a declaration names is kept in a map of the environment's own. -/
import gathering
import casing
import admitting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Objects as long whose first are these begin with these. -/
theorem begins {before objects : List Object} (long : before.length ≤ objects.length) (same : ∀ address, address < before.length → objects[address]? = before[address]?) : ∃ more, objects = before ++ more := by
  refine ⟨objects.drop before.length, List.ext_getElem? fun address => ?_⟩
  by_cases low : address < before.length
  · rw [List.getElem?_append_left low, same _ low]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
/-- The constants of a term, in a list of their own: each is one of the objects before, and every id the term names has one. -/
theorem constants_in_is (depth : Nat) {before : List Object} {term : Term} {x : Value} (state : State) (hx : Held before term x) (sees : Sees before state.objects) (low : before.length ≤ state.objects.length) :
    Calls (checking depth) (key% "constants_in (Term) -> list<Term>") [x] state (Right fun value after => ∃ more place items, value = .object place ∧ after = { state with objects := state.objects ++ more } ∧ state.objects.length ≤ place ∧ (state.objects ++ more)[place]? = some (.list items) ∧
      (∀ item ∈ items, ∃ id, Named before id item) ∧ ∀ id, term.names id → ∃ item ∈ items, Named before id item) := by
  refine Calls.right (function := function% "constants_in (Term) -> list<Term>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  have start : Gathering before (state.objects.length + 3, state.objects.length, state.objects.length + 1, state.objects.length + 2) (fun _ => False) (state.objects ++ [Object.list [], .list [], .list [], .record "map<int, Term>" [("keys", .object state.objects.length), ("values", .object (state.objects.length + 1)), ("slots", .object (state.objects.length + 2))]]) :=
    ⟨Sees.then sees (Sees.more _), by simp; omega, [], [], ⟨by simp, by simp, by simp, ⟨[], Slots.none, by simp⟩, by simp, by simp, by simp, rfl⟩, by simp, by simp⟩
  onward gathered_is hx depth (m := (state.objects.length + 3, state.objects.length, state.objects.length + 1, state.objects.length + 2)) _ _ (by simpa using start)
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
    exact ⟨values[at_], List.getElem_mem _, all at_ _ _ (by rw [List.getElem?_eq_getElem within, is]) (List.getElem?_eq_getElem (by omega))⟩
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
/-- The constants of terms, one list of them all. -/
theorem constants_of_all (depth : Nat) {before : List Object} {terms : Nat} {given : List Value} (state : State) (sees : Sees before state.objects) (low : before.length ≤ state.objects.length) (there : state.objects[terms]? = some (.list given))
    (each : ∀ item ∈ given, ∃ term, Held before term item) :
    Calls (checking depth) (key% "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") [.object terms, .function (key% "constants_in (Term) -> list<Term>") []] state (Right fun value after => ∃ more place items, value = .object place ∧ after = { state with objects := state.objects ++ more } ∧
      state.objects.length ≤ place ∧ (state.objects ++ more)[place]? = some (.list items) ∧ (∀ item ∈ items, ∃ id, Named before id item) ∧ ∀ item ∈ given, ∃ term, Held before term item ∧ ∀ id, term.names id → ∃ one ∈ items, Named before id one) := by
  have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
  have terms_low := (List.getElem?_eq_some_iff.mp there).1
  refine Calls.right (function := function% "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(walks _).calls]
  refine (term_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" 1 ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.object terms) ∧ now.read (variable% "out" ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.object state.objects.length) ∧
    now.read (variable% "f" ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.function (key% "constants_in (Term) -> list<Term>") []) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    ∃ more items, now.objects = state.objects ++ .list items :: more ∧ (∀ item ∈ items, ∃ id, Named before id item) ∧ ∀ (place : Nat) item, place < done → given[place]? = some item → ∃ term, Held before term item ∧ ∀ id, term.names id → ∃ one ∈ items, Named before id one)
    given.length (by simp) ?_ ⟨by reads, by reads, by reads, rfl, rfl, [], [], rfl, by simp, fun _ _ no => absurd no (by omega)⟩ ?_⟩
  · rintro done ⟨locals, _, objects, _⟩ within ⟨held_is, out_is, f_is, rfl, rfl, more, items, rfl, named, all⟩
    turning [held_is, out_is, f_is]
    onward term_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
    obtain ⟨term, held⟩ := each item (List.mem_of_getElem? is)
    turning [held_is, out_is, f_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    have low' : before.length ≤ (state.objects ++ Object.list items :: more).length := by rw [List.length_append]; omega
    onward constants_in_is depth _ (by exact held) (by exact Sees.then sees (Sees.more _)) (by exact low')
    rintro _ _ ⟨more', place, found, rfl, rfl, high, found_there, named', all'⟩
    turning [held_is, out_is, f_is]
    have swapped (items' : List Value) (rest : List Object) (y : Object) : (state.objects ++ Object.list items' :: rest).set state.objects.length y = state.objects ++ y :: rest := by simp
    have high : state.objects.length < place := by have : (state.objects ++ Object.list items :: more).length ≤ place := high; rw [List.length_append, List.length_cons] at this; omega
    have found_there : ((state.objects ++ Object.list items :: more) ++ more')[place]? = some (.list found) := found_there
    have counts := fun locals post => term_list_count (State.mk locals state.globals ((state.objects ++ Object.list items :: more) ++ more') state.world) found_there post
    have still_there (items' : List Value) : (state.objects ++ Object.list items' :: (more ++ more'))[place]? = some (.list found) := by
      have := found_there
      rw [List.append_assoc, List.getElem?_append_right (by omega)] at this
      rw [List.getElem?_append_right (by omega)]
      obtain ⟨gap, is⟩ : ∃ gap, place - state.objects.length = gap + 1 := ⟨place - state.objects.length - 1, by omega⟩
      rw [is] at this ⊢; exact this
    turning [↓(walks _).calls]
    refine (counts _ _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun inner now => now.read (variable% "held·" 1 ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.object terms) ∧ now.read (variable% "held·" 2 ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.object place) ∧ now.read (variable% "out" ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.object state.objects.length) ∧
      now.read (variable% "f" ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.function (key% "constants_in (Term) -> list<Term>") []) ∧ now.read (variable% "at·" 1 ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") = some (.int (done + 1)) ∧ now.read (limitOf (variable% "at·" 1 ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>")) = State.read ⟨locals, state.globals, state.objects, state.world⟩ (limitOf (variable% "at·" 1 ∈ "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>")) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ .list (items ++ found.take inner) :: (more ++ more')) found.length (by simp) ?_ ⟨looks [held_is], looks [trivial], looks [out_is], looks [f_is], looks [trivial], looks [trivial], rfl, rfl, by simp [State.counting, write_objects]⟩ ?_⟩
    · rintro inner ⟨locals', _, _, _⟩ low ⟨held_is, found_is, out_is, f_is, at_is, limit_is, rfl, rfl, rfl⟩
      turning [found_is]
      onward term_list_item _ _ (by exact still_there _)
      rintro one _ ⟨rfl, -, one_is⟩
      have one_is := one_is (by omega)
      rw [show ((inner : Int) + 1 - 1).toNat = inner by omega] at one_is
      turning [out_is]
      onward term_list_add one _ (show (state.objects ++ Object.list (items ++ found.take inner) :: (more ++ more'))[state.objects.length]? = some (.list (items ++ found.take inner)) by simp)
      rintro _ _ rfl
      turning [read_made, write_made, State.listed]
      exact ⟨⟨looks [held_is], looks [found_is], looks [out_is], looks [f_is], looks [at_is], looks [limit_is], by rw [List.take_add_one, one_is, List.append_assoc]; rfl⟩, by first | rfl | reads⟩
    · rintro ⟨locals', _, _, _⟩ ⟨held_is, found_is, out_is, f_is, at_is, limit_is, rfl, rfl, rfl⟩
      turning []
      refine ⟨⟨looks [held_is], looks [out_is], looks [f_is], more ++ more', items ++ found, by simp, fun one among => (List.mem_append.mp among).elim (named one) (named' one), fun at_ other low other_is => ?_⟩, looks [at_is], looks [limit_is]⟩
      by_cases last : at_ = done
      · subst last
        rw [is] at other_is; cases other_is
        exact ⟨term, held, fun id names => let ⟨one, among, is⟩ := all' id names; ⟨one, List.mem_append_right _ among, is⟩⟩
      · obtain ⟨term, held, each⟩ := all at_ other (by omega) other_is
        exact ⟨term, held, fun id names => let ⟨one, among, is⟩ := each id names; ⟨one, List.mem_append_left _ among, is⟩⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, out_is, -, rfl, rfl, more, items, rfl, named, all⟩
    turning [out_is]
    exact ⟨named, fun item among => let ⟨place, is⟩ := List.mem_iff_getElem?.mp among; all place item (List.getElem?_eq_some_iff.mp is).1 is⟩
rests_on constants_of_all

/-- While a declaration's list grows: the list is new, and nothing before it changed. -/
def Tallying (r : Roll) (id : Int) (state : State) (place : Nat) (items : List Value) (now : State) : Prop :=
  now.read (variable% "e" ∈ "rests_on (Environment, int, list<Term>, bool) -> int") = some (.object r.record) ∧ now.read (variable% "id" ∈ "rests_on (Environment, int, list<Term>, bool) -> int") = some (.int id) ∧ now.read (variable% "resting" ∈ "rests_on (Environment, int, list<Term>, bool) -> int") = some (.object state.objects.length) ∧
  now.read (variable% "held·" 2 ∈ "rests_on (Environment, int, list<Term>, bool) -> int") = some (.object place) ∧ now.globals = state.globals ∧ now.world = state.world ∧
  ∃ ints : List Int, now.objects[state.objects.length]? = some (.list (ints.map .int)) ∧ (∀ address, address < state.objects.length → now.objects[address]? = state.objects[address]?) ∧ state.objects.length ≤ now.objects.length ∧ now.objects[place]? = some (.list items)
/-- What a declaration rests on is kept in the environment's own map; nothing else of it changes. -/
theorem rests_on_is (depth : Nat) {world : World} {r : Roll} {terms : Nat} {id : Int} {given : List Value} (own : Bool) (state : State) (h : Enrolled world r state.objects) (there : state.objects[terms]? = some (.list given)) (each : ∀ item ∈ given, ∃ term, Held state.objects term item) :
    Calls (checking depth) (key% "rests_on (Environment, int, list<Term>, bool) -> int") [.object r.record, .int id, .object terms, .truth own] state (Right fun value after => value = .int id ∧ Goes world r state after) := by
  obtain ⟨fields, record_there, is⟩ := h.facts .record
  have part := part_is record_there
  have walks (value : Value) : Gives exported (key% "walked (list<Term>) -> list<Term>") [value] value := by word_does []
  have walks' (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.right (function := function% "rests_on (Environment, int, list<Term>, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  cases own
  case' false =>
    obtain ⟨items, listed, logged, -⟩ := h.facts .log
    straight [part, is.log]
    onward declaration_list_item id _ (by exact listed)
    rintro d _ ⟨rfl, among, -⟩
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨declared, -, says, -⟩ := logged (place + 1) d (by omega) (by rw [show ((place : Int) + 1 - 1).toNat = place by omega]; exact at_)
    obtain ⟨address, name, levels, type, kind, rfl, d_there, -⟩ := says
    have d_part := part_is ((hide_sees : Sees (r.seen state.objects) state.objects) d_there (by nofun))
    have failing : Gives exported (key% "FAIL_WORD () -> text") [] (.text "Fail") := by word_does []
    straight [d_part, ↓failing.calls, ↓(same_texts _ _).calls]
    refine ⟨fun _ => ?_, fun _ => ?_⟩
  case' true => straight []
  all_goals
    first
      | (obtain ⟨ints, first⟩ : ∃ ints : List Int, Object.list [Value.int id] = .list (ints.map .int) := ⟨[id], rfl⟩
         rw [first])
      | (obtain ⟨ints, first⟩ : ∃ ints : List Int, Object.list [] = .list (ints.map .int) := ⟨[], rfl⟩
         rw [first])
    onward constants_of_all depth (before := state.objects) _ (by exact Sees.more _) (by simp) (by exact kept _ there) each
    rintro _ _ ⟨more, place, items, rfl, rfl, high, placed, named, -⟩
    have high : state.objects.length < place := by have : (state.objects ++ [Object.list (ints.map .int)]).length ≤ place := high; simp at this; omega
    straight [↓(walks _).calls]
    refine (term_list_count _ (by exact placed) _).mpr ?_
    refine ⟨_, rfl, Meets.times (fun _ => Tallying r id state place items) items.length (by simp) ?_ ⟨by reads, by reads, by reads, by reads, rfl, rfl, ints, by simp [State.counting, write_objects], fun address low => by simp only [State.counting, write_objects, List.append_assoc]; exact List.getElem?_append_left low, by simp [State.counting, write_objects], placed⟩ ?_⟩
    · rintro done ⟨locals, _, objects, _⟩ within ⟨e_is, id_is, resting_is, held_is, rfl, rfl, ints, rest_there, same, long, listed⟩
      turning [held_is]
      onward term_list_item _ _ (by exact listed)
      rintro item _ ⟨rfl, among, -⟩
      obtain ⟨used, used_named⟩ := named item among
      have sees : Sees state.objects objects := fun there seen => by
        rw [same _ (List.getElem?_eq_some_iff.mp there).1]; exact there
      have part := part_is (sees record_there (by nofun))
      turning [e_is, part, is.axioms]
      onward named_id_of _ (by exact sees) used_named
      rintro _ _ ⟨rfl, rfl⟩
      turning []
      obtain ⟨keys, values, mapped, all⟩ := h.facts .axioms
      onward places_get depth used _ (by exact MapHeld.still mapped fun address among => same _ (h.inside .axioms address among))
      rintro found _ ⟨rfl, found_is⟩
      have found_as : found = .nothing ∨ ∃ list ints, found = .object list ∧ list ≠ state.objects.length ∧ objects[list]? = some (.list (List.map Value.int ints)) := by
        rcases found_is with is | ⟨_, -, is⟩
        · exact .inl is
        · obtain ⟨list, ints, rfl, there⟩ := all _ (List.mem_of_getElem? is)
          have there := (hide_sees : Sees (r.seen state.objects) state.objects) there (by nofun)
          exact .inr ⟨list, ints, rfl, by have : list < state.objects.length := (List.getElem?_eq_some_iff.mp there).1; omega, sees there (by nofun)⟩
      have rest_low : state.objects.length < objects.length := (List.getElem?_eq_some_iff.mp rest_there).1
      rcases found_as with rfl | ⟨list, others, rfl, apart, there⟩
      case' inl =>
        turning [↓listed_ints_absent.calls, ↓(walks' _).calls]
        obtain ⟨now, now_is, list, list_is, others, apart, there, rest_there, same, long, listed⟩ : ∃ now, objects ++ [Object.list []] = now ∧ ∃ list, objects.length = list ∧ ∃ others : List Int, list ≠ state.objects.length ∧ now[list]? = some (.list (others.map .int)) ∧ now[state.objects.length]? = some (.list (ints.map .int)) ∧
            (∀ address, address < state.objects.length → now[address]? = state.objects[address]?) ∧ state.objects.length ≤ now.length ∧ now[place]? = some (.list items) :=
          ⟨_, rfl, _, rfl, [], by omega, List.getElem?_concat_length, kept _ rest_there, fun address low => by rw [List.getElem?_append_left (by omega), same _ low], by simp; omega, kept _ listed⟩
        rw [now_is, list_is]
      case' inr =>
        turning [↓(listed_ints_there _).calls, ↓(walks' _).calls]
        obtain ⟨now, now_is⟩ : ∃ now, objects = now := ⟨_, rfl⟩
        rw [now_is] at there rest_there same long listed ⊢
      all_goals
        have counts := fun locals post => int_list_count (State.mk locals state.globals now state.world) there post
        refine (counts _ _).mpr ?_
        refine ⟨_, rfl, Meets.times (fun _ after => Tallying r id state place items after ∧ after.read (variable% "held·" 3 ∈ "rests_on (Environment, int, list<Term>, bool) -> int") = some (.object list) ∧ after.objects[list]? = some (.list (others.map .int)) ∧ after.read (variable% "at·" 1 ∈ "rests_on (Environment, int, list<Term>, bool) -> int") = some (.int (done + 1)) ∧
          after.read (limitOf (variable% "at·" 1 ∈ "rests_on (Environment, int, list<Term>, bool) -> int")) = State.read ⟨locals, state.globals, state.objects, state.world⟩ (limitOf (variable% "at·" 1 ∈ "rests_on (Environment, int, list<Term>, bool) -> int"))) (others.map Value.int).length rfl ?_
          ⟨⟨looks [e_is], looks [id_is], looks [resting_is], looks [held_is], rfl, rfl, ints, rest_there, same, long, listed⟩, looks [trivial], there, looks [trivial], looks [trivial]⟩ ?_⟩
        · rintro inner ⟨locals', _, objects', _⟩ low ⟨⟨e_is, id_is, resting_is, held_is, rfl, rfl, ints, rest_there, same, long, listed⟩, from_is, there, at_is, limit_is⟩
          turning [from_is]
          onward int_list_item _ _ (by exact there)
          rintro item _ ⟨rfl, among, -⟩
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp among
          turning [resting_is]
          onward int_list_contains x _ (by exact rest_there)
          rintro _ _ ⟨rfl, yes, rfl, -⟩
          have rest_low : state.objects.length < objects'.length := (List.getElem?_eq_some_iff.mp rest_there).1
          have long : state.objects.length ≤ objects'.length := long
          cases yes
          · turning [↓(inverted _).calls, resting_is]
            onward int_list_extended _ (a := state.objects.length) (b := objects'.length) (by omega) (by exact kept _ rest_there) (by exact List.getElem?_concat_length)
            rintro _ _ ⟨rfl, rfl⟩
            turning [State.listed]
            exact ⟨⟨⟨looks [e_is], looks [id_is], looks [resting_is], looks [held_is], rfl, rfl, ints ++ [x], by show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_self (by simp; omega)]; simp, fun address low => by show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by omega), same _ low], by show _ ≤ (List.set _ _ _).length; simp; omega, by
                show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_ne (by omega)]; exact kept _ listed⟩, looks [from_is], by show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_ne (Ne.symm apart)]; exact kept _ there, looks [at_is], looks [limit_is]⟩, by first | rfl | reads⟩
          · turning [↓(inverted _).calls, resting_is]
            exact ⟨⟨⟨looks [e_is], looks [id_is], looks [resting_is], looks [held_is], rfl, rfl, ints, rest_there, same, long, listed⟩, looks [from_is], there, looks [at_is], looks [limit_is]⟩, by first | rfl | reads⟩
        · rintro ⟨locals', _, objects', _⟩ ⟨⟨e_is, id_is, resting_is, held_is, rfl, rfl, ints, rest_there, same, long, listed⟩, from_is, there, at_is, limit_is⟩
          turning []
          exact ⟨⟨looks [e_is], looks [id_is], looks [resting_is], looks [held_is], rfl, rfl, ints, rest_there, same, long, listed⟩, looks [at_is], looks [limit_is]⟩
    · rintro ⟨locals, _, objects, _⟩ ⟨e_is, id_is, resting_is, -, rfl, rfl, ints, rest_there, same, long, -⟩
      have sees : Sees state.objects objects := fun there seen => by
        rw [same _ (List.getElem?_eq_some_iff.mp there).1]; exact there
      have part := part_is (sees record_there (by nofun))
      turning [e_is, id_is, resting_is, part, is.axioms]
      obtain ⟨more, rfl⟩ := begins long same
      have grown : Goes world r state (State.mk locals state.globals (state.objects ++ more) state.world) :=
        have went := Enrolled.grows (state := State.mk locals state.globals state.objects state.world) h more rfl
        ⟨went.globals, went.output, went.sees, went.enrolled⟩
      obtain ⟨keys, values, mapped, all⟩ := grown.enrolled.facts .axioms
      onward (places_set depth (.object state.objects.length) id _ (by exact mapped)).keeps
      rintro _ ⟨_, _, _, _⟩ ⟨⟨⟨-, globals_, output, count, apart⟩, keys', values', mapped', entered⟩, rfl⟩
      straight []
      refine there_of id_is ⟨rfl, grown.then (grown.enrolled.goes .axioms globals_ output count (fun address outside => apart _ fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among)) ⟨keys', values', mapped', fun value among => ?_⟩)⟩
      obtain ⟨at_, within, is⟩ := List.mem_iff_getElem.mp among
      rcases entered at_ _ value (List.getElem?_eq_getElem (by rw [mapped'.2.2.2.2.2.2.2]; exact within)) (by rw [List.getElem?_eq_getElem within, is]) with ⟨-, old⟩ | ⟨-, rfl⟩
      · exact all _ (List.mem_of_getElem? old)
      · refine ⟨_, ints, rfl, ?_⟩
        have fresh : r.own state.objects.length = false := by
          by_cases own : r.own state.objects.length = true
          · obtain ⟨p, among⟩ := Roll.own_is.mp own; exact absurd (h.inside p _ among) (by omega)
          · simpa using own
        simpa [Roll.seen, hide, fresh] using rest_there
rests_on rests_on_is
end Language.Kernel
