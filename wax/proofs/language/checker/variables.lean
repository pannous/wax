/- Which variables a term names: the kernel's `free_variables`, `place_among` and `holds`. -/
import turns
import resting
import seeking
import gathering
import adding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- It names none of these variables. -/
def Term.Without (term : Term) (keys : List Int) : Prop := ∀ key ∈ keys, key ∉ term.frees
/-- A list of variables, each as the kernel makes it. -/
def Variables (objects : List Object) (keys : List Int) (value : Value) : Prop := ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧ items.length = keys.length ∧
  ∀ (place : Nat) key, keys[place]? = some key → ∃ item, items[place]? = some item ∧ Varies objects key item
theorem Variables.seen {objects others : List Object} {keys : List Int} {value : Value} (sees : Sees objects others) (h : Variables objects keys value) : Variables others keys value :=
  let ⟨address, items, is, there, long, each⟩ := h
  ⟨address, items, is, sees there (by nofun), long, fun place key at_ => let ⟨item, is, varies⟩ := each place key at_; ⟨item, is, varies.seen sees⟩⟩
theorem Variables.held {objects : List Object} {keys : List Int} {value : Value} (h : Variables objects keys value) : AllHeld objects (keys.map .free) value :=
  let ⟨address, items, is, there, long, each⟩ := h
  ⟨address, items, is, there, by simpa using long, fun place term at_ => by
    obtain ⟨key, given, rfl⟩ : ∃ key, keys[place]? = some key ∧ Term.free key = term := by simpa using at_
    exact let ⟨item, is, varies⟩ := each place key given; ⟨item, is, varies.held⟩⟩

theorem free_shapes {one other : Int} (state : State) : Calls exported (key% "same_shape (Shape, Shape) -> bool") [.case (case% "Free") [.int one], .case (case% "Free") [.int other]] state (New state (Says (one = other) (one ≠ other))) := by
  refine .of_does same_shape_there rfl ?_
  body_does [↓(same_ints _ _).calls]
  exact New.same ⟨_, rfl, by simp, by simp⟩
/-- Compared with a variable: a no to one the kernel made means that it is another. -/
theorem same_variable {term : Term} {key : Int} {x y : Value} (state : State) (hx : Held state.objects term x) (hy : Varies state.objects key y) :
    Calls exported (key% "same (Term, Term) -> bool") [y, x] state (New state (Says (term = .free key) (∀ id, Varies state.objects id x → id ≠ key))) := by
  by_cases free : ∃ id, term = .free id
  · obtain ⟨id, rfl⟩ := free
    obtain ⟨a, shape, hash, rfl, there, shaped⟩ := Held.is.mp hx
    obtain ⟨b, rfl, there'⟩ := hy
    simp only [Shaped] at shaped; subst shaped
    have varied : ∀ id', Varies state.objects id' (.object a) → id' = id ∧ hash = mixed 12 id := by
      rintro id' ⟨_, is, at_⟩
      cases is; rw [there] at at_
      simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq, Value.int.injEq, true_and, and_true] at at_
      obtain ⟨h1, h2, -⟩ := at_; exact ⟨h1.symm, h1 ▸ h2⟩
    refine .of_does same_there rfl ?_
    body_does [State.part, there, there', Term.object, Object.fields, List.lookup, ↓(same_ints _ _).calls, ↓(same_object_is _ _).calls]
    refine ⟨fun hashes => ⟨fun one_object => New.same ⟨_, rfl, fun _ => ?_, by simp [one_object]⟩, fun _ => ?_⟩, fun hashes => New.same ⟨false, rfl, by simp, fun _ id' varies is => hashes ?_⟩⟩
    · subst one_object; rw [there] at there'
      simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq, Value.int.injEq, true_and, and_true] at there'
      rw [there'.1]
    · refine Calls.new (state := State.mk _ _ _ _) (free_shapes _) ?_
      · rintro value more ⟨yes, rfl, is, no⟩
        body_does
        exact ⟨_, _, rfl, rfl, yes, rfl, fun y => by rw [is y], fun n id' varies is => no n (is.symm.trans (varied id' varies).1)⟩
    · obtain ⟨rfl, is⟩ := varied id' varies; subst is; rw [‹id' = key›]
  · refine Calls.new (same_is (.free key) term _ _ state hy.held hx) ?_
    rintro value more ⟨yes, rfl, is, -⟩
    refine ⟨_, more, rfl, rfl, yes, rfl, fun y => (is y).symm, fun _ id varies => (free ?_).elim⟩
    obtain ⟨a, shape, hash, rfl, there, shaped⟩ := Held.is.mp hx
    obtain ⟨_, is, at_⟩ := varies
    cases is; rw [there] at at_
    simp only [Term.object, Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, true_and] at at_
    obtain ⟨rfl, -⟩ := at_
    cases term <;> simp only [Shaped] at shaped <;> first | exact ⟨_, rfl⟩ | (simp at shaped; done) | (obtain ⟨_, _, is, _⟩ := shaped; simp at is; done) | (obtain ⟨_, _, _, is, _⟩ := shaped; simp at is; done) | (obtain ⟨_, _, _, _, is, _⟩ := shaped; simp at is; done)
rests_on same_variable

/-- The first item of a list of terms that passes a test which only makes new objects. -/
theorem term_places {items : List Value} {list test : Value} (yes no : Nat → Prop) (state : State) (hl : Items state.objects items list)
    (each : ∀ place item, items[place]? = some item → Tests state.objects test item (yes place) (no place)) :
    Calls exported (key% "index_where (list<Term>, (Term) -> bool) -> position") [list, test] state (New state fun _ value => (value = .int 0 ∧ ∀ place < items.length, no place) ∨ ∃ place : Nat, value = .int (place + 1) ∧ place < items.length ∧ yes place) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Meets.loop (fun rest now => ∃ done more, rest + done = items.length ∧ now.read (variable% "at" ∈ "index_where (list<Term>, (Term) -> bool) -> position") = some (.int done) ∧ now.read (variable% "xs" ∈ "index_where (list<Term>, (Term) -> bool) -> position") = some list ∧ now.read (variable% "fits" ∈ "index_where (list<Term>, (Term) -> bool) -> position") = some test ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ more ∧ ∀ place, place < done → no place) ?_ items.length _ ?_
  · rintro rest now ⟨done, more, whole, at_, xs, fits, globals, world, objects, before⟩
    have hl' : Items now.objects items list := by rw [objects]; exact hl.later more
    round_does [at_, xs, fits, ↓count_terms _ _ _ hl', ↓(below _ _).calls, ↓(added _ _).calls]
    refine ⟨fun inside => ?_, fun done_all => ?_⟩
    · have there : items[done]? = some items[done] := List.getElem?_eq_getElem inside
      obtain ⟨key, held, rfl, tests⟩ := each done _ there
      refine (pick_term _ _ _ hl' done _ there (State.write now _ _) rfl _).mpr ?_
      refine ⟨key, held, rfl, (tests (State.write now _ _) more objects).new ?_⟩
      rintro value new ⟨truth, rfl, yes_is, no_is⟩
      round_does [read_objects, locals_read, at_, xs, fits]
      refine ⟨fun is => ⟨_, more ++ new, rfl, by simp [globals, world, objects], .inr ⟨done, rfl, inside, yes_is is⟩⟩,
        fun is_no => ⟨rest - 1, by omega, done + 1, by omega, by simp, globals, world, ⟨more ++ new, by simp [objects]⟩, fun place low => ?_⟩⟩
      by_cases here : place = done
      · subst here; exact no_is is_no
      · exact before place (by omega)
    · exact ⟨_, more, rfl, by simp [globals, world, objects], .inl ⟨rfl, fun place low => before place (by omega)⟩⟩
  · exact ⟨0, [], by simp [State.read, List.lookup]⟩

/-- Where among these variables a term stands, counted from 1, or 0. -/
theorem place_among_is {term : Term} {x list : Value} {keys : List Int} (state : State) (hx : Held state.objects term x) (hl : Variables state.objects keys list) :
    Calls exported (key% "place_among (Term, list<Term>) -> int") [x, list] state (New state fun _ value =>
      (value = .int 0 ∧ ∀ id, Varies state.objects id x → id ∉ keys) ∨ ∃ (place : Nat) (key : Int), value = .int (place + 1) ∧ keys[place]? = some key ∧ term = .free key) := by
  obtain ⟨address, items, rfl, there, long, each⟩ := hl
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Calls.new (term_places (fun place => ∃ key, keys[place]? = some key ∧ term = .free key) (fun place => ∀ id, Varies state.objects id x → keys[place]? ≠ some id) (State.mk _ _ _ _) ⟨address, rfl, there⟩ ?_) ?_
  · intro done item at_
    obtain ⟨key, given⟩ : ∃ key, keys[done]? = some key := ⟨_, List.getElem?_eq_getElem (long ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩
    obtain ⟨_, is, varies⟩ := each done key given
    rw [at_] at is; cases is
    refine ⟨_, _, rfl, fun after more objects => Calls.of_does (function := _) (by known) (by rfl) ?_⟩
    body_does
    obtain ⟨_, _, _, _⟩ := after; subst objects
    refine Calls.new (same_variable (State.mk _ _ _ _) (by exact hx.later more) (by exact varies.seen (Sees.more more))) ?_
    rintro value new ⟨yes, rfl, is, no⟩
    body_does
    exact ⟨_, new, rfl, rfl, yes, rfl, fun y => ⟨key, given, is y⟩, fun n id variesx h => no n id (variesx.seen (Sees.more more)) (by rw [given] at h; exact (Option.some.inj h).symm)⟩
  · rintro value more (⟨rfl, none⟩ | ⟨place, rfl, _, key, given, is⟩)
    · body_does
      exact ⟨_, more, rfl, rfl, .inl ⟨rfl, fun id varies among => by obtain ⟨place, low, at_⟩ := List.mem_iff_getElem.mp among; exact none place (by omega) id varies (by rw [List.getElem?_eq_getElem low, at_])⟩⟩
    · body_does
      exact ⟨_, more, rfl, rfl, .inr ⟨place, rfl, key, given, is⟩⟩
rests_on place_among_is

/-- The free variables of a term, in a list of their own. -/
def FreesListed (term : Term) (state : State) (value : Value) (after : State) : Prop := ∃ (more : List Object) (place : Nat) (ids : List Int), value = .object place ∧ after = { state with objects := state.objects ++ more } ∧
  (state.objects ++ more)[place]? = some (.list (ids.map .int)) ∧ ∀ id ∈ term.frees, id ∈ ids
theorem free_variables_is (depth : Nat) {term : Term} {x : Value} (state : State) (hx : Held state.objects term x) :
    Calls (checking depth) (key% "free_variables (Term) -> list<int>") [x] state (Right (FreesListed term state)) := by
  obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
  have frees := fun locals => frees (State.mk locals state.globals state.objects state.world) fun there _ => there
  refine Calls.right (function := function% "free_variables (Term) -> list<int>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [frees, ↓(inverted _).calls]
  refine ⟨fun none => ⟨_, _, [], rfl, rfl, by simp, by simp [frees_none none]⟩, fun _ => ?_⟩
  have start : Gathering "map<int, bool>" (OnlyAt (· ∈ term.frees) fun _ value => value = .truth true) state.objects (state.objects.length + 3, state.objects.length, state.objects.length + 1, state.objects.length + 2) (fun _ => False) (state.objects ++ [Object.list [], .list [], .list [], .record "map<int, bool>" [("keys", .object state.objects.length), ("values", .object (state.objects.length + 1)), ("slots", .object (state.objects.length + 2))]]) :=
    ⟨Sees.more _, by simp, [], [], ⟨by simp, by simp, by simp, ⟨[], Slots.none, by simp⟩, by simp, by simp, by simp, rfl⟩, by simp, by simp⟩
  onward variables_gathered_is (m := (state.objects.length + 3, state.objects.length, state.objects.length + 1, state.objects.length + 2)) hx depth _ (· ∈ term.frees) (State.mk _ _ _ _) (fun _ is => is) (by simpa using start)
  rintro _ ⟨_, _, objects, _⟩ ⟨rfl, went⟩
  obtain ⟨globals_, output, long, same, -, -, keys, values, mapped, all, there_⟩ := went
  simp only at globals_ output; subst globals_ output
  have long : state.objects.length + 4 ≤ objects.length := by simpa using long
  obtain ⟨more, rfl⟩ := begins (before := state.objects) (objects := objects) (by omega) fun address low => by
    rw [same address (by simp; omega) (by simp; omega)]; simp only [List.append_assoc]; exact List.getElem?_append_left low
  have keys_is := fun locals post => truths_held_keys (State.mk locals state.globals (state.objects ++ more) state.world) mapped post
  have copied : ∀ locals, Calls exported (key% "keys (map<int, bool>) -> list<int>") [.object (state.objects.length + 1 + 1 + 1)] (State.mk locals state.globals (state.objects ++ more) state.world) (Right fun value after => Joined (State.mk locals state.globals (state.objects ++ more) state.world) (keys.map .int) value after) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓keys_is]
    ending int_list_copy _ (by exact mapped.2.1)
    rintro _ _ ⟨more', place, rfl, rfl, low, there⟩
    exact ⟨more', place, rfl, rfl, low, there⟩
  straight []
  onward copied _
  rintro _ _ joined
  straight []
  obtain ⟨more', place, rfl, rfl, high, there⟩ := joined
  exact ⟨more ++ more', place, keys, rfl, by simp, by simpa using there, fun id names => there_ id (.inr names)⟩
rests_on free_variables_is

/-- Whether a term names one of these variables: a no means that it names none. -/
def NamesAny (term : Term) (keys : List Int) (state : State) (value : Value) (after : State) : Prop := ∃ yes more, value = .truth yes ∧ after = { state with objects := state.objects ++ more } ∧ (yes = false → term.Without keys)
theorem holds_is (depth : Nat) {term : Term} {x list : Value} {keys : List Int} (state : State) (hx : Held state.objects term x) (hl : Variables state.objects keys list) :
    Calls (checking depth) (key% "holds (Term, list<Term>) -> bool") [x, list] state (Right (NamesAny term keys state)) := by
  obtain ⟨shape, shaped, reads, frees⟩ := held_reads hx
  have frees := fun locals => frees (State.mk locals state.globals state.objects state.world) fun there _ => there
  refine Calls.right (function := function% "holds (Term, list<Term>) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [frees]
  refine ⟨fun _ => ?_, fun none => ⟨_, [], rfl, by simp, fun _ key _ => by simp [frees_none none]⟩⟩
  onward free_variables_is depth (State.mk _ _ _ _) (by exact hx)
  rintro _ _ ⟨more, place, ids, rfl, rfl, there, names⟩
  straight []
  have each : ∀ less, less < depth → ∀ (done : Nat) item (now : State), (ids.map Value.int)[done]? = some item → (∃ more', now.objects = state.objects ++ more ++ more' ∧ ∀ place < done, ∀ id, ids[place]? = some id → id ∉ keys) → now.globals = state.globals → now.world = state.world →
      Calls (checking less) (key% "λ (fn λ<list<Term>>, int) -> bool" ∈ "holds (Term, list<Term>) -> bool") [item] now (Right (Sought (fun done objects => ∃ more', objects = state.objects ++ more ++ more' ∧ ∀ place < done, ∀ id, ids[place]? = some id → id ∉ keys)
        (fun _ objects => ∃ more', objects = state.objects ++ more ++ more') done now)) [(variable% "variables" ∈ "holds (Term, list<Term>) -> bool", list)] := by
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more', rfl, before⟩ rfl rfl
    obtain ⟨id, given, rfl⟩ : ∃ id, ids[done]? = some id ∧ Value.int id = item := by simpa using at_
    simp only [↓calls_stay]; refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine Calls.new (state := State.mk _ _ _ _) (free_made id _) fun value new varies => ?_
    straight []
    refine Calls.new (place_among_is (State.mk _ _ _ _) (by exact varies.held) (by simpa using hl.seen (Sees.more (objects := state.objects) (more ++ (more' ++ new))))) ?_
    rintro _ new' (⟨rfl, none⟩ | ⟨place, key, rfl, given', is⟩)
    · straight [↓(above _ _).calls]
      refine ⟨false, _, rfl, rfl, ⟨more' ++ (new ++ new'), by simp⟩, fun place low id' here => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact before place low id' here
      · rw [given] at here; cases here; exact none _ (by exact varies)
    · straight [↓(above _ _).calls]
      exact ⟨true, _, rfl, rfl, more' ++ (new ++ new'), by simp⟩
  onward int_list_find (state := State.mk _ _ _ _) (items := ids.map .int) _ _ (fun _ _ ⟨more, is, _⟩ => is ▸ kept _ there) (fun less low done item now at_ is globals_ world_ => each less low done item now at_ is globals_ world_) ⟨[], by simp, by omega⟩
  rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
  straight []
  cases yes with
  | true => obtain ⟨_, _, more', rfl⟩ := is; exact ⟨true, more ++ more', rfl, by simp, by nofun⟩
  | false =>
    obtain ⟨more', rfl, none⟩ := is
    refine ⟨false, more ++ more', rfl, by simp, fun _ key among named => ?_⟩
    obtain ⟨place, low, at_⟩ := List.mem_iff_getElem.mp (names key named)
    exact none place (by simpa using low) key (by rw [List.getElem?_eq_getElem low, at_]) among
rests_on holds_is
end Language.Kernel
