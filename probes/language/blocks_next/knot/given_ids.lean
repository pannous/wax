/- The ids declarations made together are given, and the environment kept where an attempt gives something. -/
import licensing
import new_lists
import nesting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {r : Roll}

macro "sifting% " name:str : term => `(variable% $name ∈ "filter (list<int>, (int) -> bool) -> list<int>")
/-- Some of these ints, as a test picks them. -/
theorem ints_sifted {items : List Value} {list : Nat} {state : State} {key : String} {caught : List (String × Value)} (there : state.objects[list]? = some (.list items))
    (each : ∀ item ∈ items, ∀ more locals, ∃ yes, Calls exported key [item] (State.mk locals state.globals (state.objects ++ more) state.world) (Right fun value after => value = .truth yes ∧ after = State.mk locals state.globals (state.objects ++ more) state.world) caught) :
    Calls exported (key% "filter (list<int>, (int) -> bool) -> list<int>") [.object list, .function key caught] state (Right fun value after => ∃ picked, value = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list picked] }) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  obtain ⟨locals0, globals, objects, world⟩ := state
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (int_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (sifting% "held·") = some (.object list) ∧ now.read (sifting% "fits") = some (.function key caught) ∧ now.read (sifting% "out") = some (.object objects.length) ∧ now.globals = globals ∧ now.world = world ∧
    ∃ picked, now.objects = objects ++ [.list picked]) items.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, [], by simp [State.counting, write_objects]⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, fits_is, out_is, rfl, rfl, picked, rfl⟩
    have held_reads : ∀ objects globals world, (State.mk locals globals objects world).read (sifting% "held·") = some (.object list) := fun _ _ _ => held_is
    have fits_reads : ∀ objects globals world, (State.mk locals globals objects world).read (sifting% "fits") = some (.function key caught) := fun _ _ _ => fits_is
    have out_reads : ∀ objects globals world, (State.mk locals globals objects world).read (sifting% "out") = some (.object _) := fun _ _ _ => out_is
    turning [held_is, fits_is, out_is]
    onward int_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, among, -⟩
    turning [held_is, fits_is, out_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    obtain ⟨yes, asks⟩ := each item among [.list picked] _
    onward asks
    rintro _ _ ⟨rfl, rfl⟩
    cases yes
    · turning [read_made, write_made]
      exact ⟨⟨by carried held_is, by carried fits_is, by carried out_is⟩, rfl⟩
    · turning [out_reads, read_made, write_made]
      onward int_list_add _ _ (by exact List.getElem?_concat_length)
      rintro _ _ rfl
      turning [read_made, write_made, State.listed]
      exact ⟨⟨by carried held_is, by carried fits_is, by carried out_is⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, fits_is, out_is, rfl, rfl, picked, rfl⟩
    turning [out_is]
rests_on ints_sifted

macro "giving% " name:str : term => `(variable% $name ∈ "ids_given (Environment, list<text>) -> list<int>")
/-- One id for each of these names; which it is the environment finds out as each is declared. -/
theorem ids_given_is (depth : Nat) {names : List String} {list : Nat} (state : State) (h : Enrolled world r state.objects) (there : state.objects[list]? = some (.list (names.map .text))) :
    Calls (checking depth) (key% "ids_given (Environment, list<text>) -> list<int>") [.object r.record, .object list] state (Right fun value after => ∃ (ids : List Int) (more : List Object), value = .object state.objects.length ∧ ids.length = names.length ∧ (r.waits = false → ∀ id ∈ ids, world.declared id = none) ∧
      after = { state with objects := state.objects ++ .list (ids.map .int) :: more }) := by
  have walks (value : Value) : Gives exported (key% "walked (list<text>) -> list<text>") [value] value := by word_does []
  obtain ⟨locals0, globals, objects, output⟩ := state
  /- the next id is put at the end of those given -/
  have ends (n : Int) (ids : List Int) (more all : List Object) (locals : List (String × Value)) (all_is : all = objects ++ .list (ids.map .int) :: more) (place : Nat) (last : place = all.length) :
      Calls exported (key% "+= (list<int>, list<int>) -> list<int>") [.object objects.length, .object place] (State.mk locals globals (all ++ [.list [.int n]]) output)
        (Right fun value after => value = .object objects.length ∧ after = State.mk locals globals (objects ++ .list ((ids ++ [n]).map .int) :: (more ++ [.list [.int n]])) output) := by
    subst last all_is
    refine (int_list_extended (a := objects.length) (b := (objects ++ .list (ids.map .int) :: more).length) (items := ids.map .int) (others := [.int n]) (State.mk locals globals (objects ++ .list (ids.map .int) :: more ++ [.list [.int n]]) output) (by simp) (by simp) (by exact List.getElem?_concat_length)).so ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [State.listed, write_objects, List.set_append]⟩
  refine Calls.right (function := function% "ids_given (Environment, list<text>) -> list<int>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(walks _).calls]
  refine (text_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" 1 ∈ "ids_given (Environment, list<text>) -> list<int>") = some (.object list) ∧ now.read (giving% "e") = some (.object r.record) ∧ now.read (giving% "ids") = some (.object objects.length) ∧ now.globals = globals ∧ now.world = output ∧
    ∃ (ids : List Int) (more : List Object), ids.length = done ∧ (r.waits = false → ∀ id ∈ ids, world.declared id = none) ∧ now.objects = objects ++ .list (ids.map .int) :: more) _ rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, [], [], rfl, by simp, by simp [State.counting, write_objects]⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, e_is, ids_is, rfl, rfl, ids, more, rfl, new, rfl⟩
    have e_reads : ∀ objects globals world, (State.mk locals globals objects world).read (giving% "e") = some (.object r.record) := fun _ _ _ => e_is
    have ids_reads : ∀ objects' globals world, (State.mk locals globals objects' world).read (giving% "ids") = some (.object objects.length) := fun _ _ _ => ids_is
    turning [held_is]
    onward text_list_item _ (State.mk _ _ _ _) (by exact kept _ there)
    rintro item _ ⟨rfl, among, -⟩
    obtain ⟨name, -, rfl⟩ := List.mem_map.mp among
    have enrolled : Enrolled world r (objects ++ .list (ids.map .int) :: more) := h.beside _
    turning [e_reads, ids_reads, read_made, write_made]
    onward promise_of_is depth name (State.mk _ _ _ _) (by exact enrolled)
    rintro _ _ ⟨rfl, rfl | ⟨n, _, rfl, -, -, -, waits⟩⟩
    · obtain ⟨fields, record_there, is⟩ := enrolled.facts .record
      obtain ⟨items, listed, -, known, -⟩ := enrolled.facts .log
      have counts := fun more' locals globals world post => declaration_list_count (State.mk locals globals (objects ++ .list (ids.map .int) :: more ++ more') world) (kept more' listed) post
      have part := fun more' => part_is (kept more' record_there)
      have part0 := part_is record_there
      turning [e_reads, ids_reads, read_made, write_made, ↓id_absent.calls, part0, is.log]
      refine (declaration_list_count _ (by exact listed) _).mpr ?_
      turning [e_reads, ids_reads, read_made, write_made]
      refine Calls.go (ints_sifted (items := ids.map .int) (state := State.mk _ _ _ _) (by exact (by simp : (objects ++ .list (ids.map .int) :: more)[objects.length]? = some (.list (ids.map .int)))) ?_) (by easily) ?_
      · intro item inside more' locals
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp inside
        refine ⟨decide (m > items.length), Calls.plainly (function := _) (by known) (by rfl) ?_⟩
        straight [part, is.log, ↓counts, ↓(above _ _).calls]
      rintro _ _ ⟨picked, rfl, rfl⟩
      have picks : ∀ place, place = (objects ++ .list (ids.map .int) :: more).length → (objects ++ .list (ids.map .int) :: more ++ [.list picked])[place]? = some (.list picked) := by rintro _ rfl; exact List.getElem?_concat_length
      turning []
      refine (int_list_count (State.mk _ _ _ _) (by exact picks _ (by simp)) _).mpr ?_
      turning [↓(added _ _).calls]
      onward ends _ ids (more ++ [.list picked]) _ _ (by simp) _ (by simp; try omega)
      rintro _ _ ⟨rfl, rfl⟩
      turning [read_made, write_made]
      refine ⟨⟨by carried held_is, by carried e_is, ids ++ [_], by simp, fun calm id among => ?_, by rw [List.map_append]; rfl⟩, rfl⟩
      rcases List.mem_append.mp among with old | is
      · exact new calm id old
      · obtain rfl := List.mem_singleton.mp is
        exact Option.eq_none_iff_forall_ne_some.mpr fun declared is => by have := known _ _ is; omega
    · turning [e_reads, ids_reads, read_made, write_made, ↓(id_there _).calls]
      onward ends _ ids more _ _ rfl _ (by simp)
      rintro _ _ ⟨rfl, rfl⟩
      turning [read_made, write_made]
      exact ⟨⟨by carried held_is, by carried e_is, ids ++ [_], by simp, fun calm => absurd (waits.symm.trans calm) (by nofun), by rw [List.map_append]; rfl⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, e_is, ids_is, rfl, rfl, ids, more, long, new, rfl⟩
    turning [ids_is]
    exact ⟨ids, by simpa using long, new, rfl⟩
rests_on ids_given_is

/-- How far an environment reaches is told without a change to it. -/
theorem mark_is {state : State} (h : Enrolled world r state.objects) : Calls exported (key% "mark (Environment) -> Reach") [.object r.record] state (Right fun value after => ∃ one two three : Int, value = .object state.objects.length ∧
    after = { state with objects := state.objects ++ [.record "Reach" [("size", .int one), ("courses", .int two), ("kept", .int three)]] }) := by
  obtain ⟨locals, globals, objects, output⟩ := state
  obtain ⟨fields, record_there, is⟩ := h.facts .record
  obtain ⟨_, listed, -⟩ := h.facts .log
  obtain ⟨_, courses⟩ := h.facts .courses
  obtain ⟨_, kepts⟩ := h.facts .kept
  have part := part_is record_there
  have one := fun locals post => declaration_list_count (State.mk locals globals objects output) listed post
  have two := fun locals post => int_list_count (State.mk locals globals objects output) courses post
  have three := fun locals post => int_list_count (State.mk locals globals objects output) kepts post
  have makes (a b c : Int) (locals : List (String × Value)) : Calls exported (key% "Reach (int, int, int) -> Reach") [.int a, .int b, .int c] (State.mk locals globals objects output) (Right fun value after => value = .object objects.length ∧ after = State.mk locals globals (objects ++ [.record "Reach" [("size", .int a), ("courses", .int b), ("kept", .int c)]]) output) := by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part, is.log, is.courses, is.kept, ↓one, ↓two, ↓three]
  ending makes _ _ _ _
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, _, _, rfl, rfl⟩
rests_on mark_is

/-- What an attempt gives is given on; where it gives nothing or fails nothing is claimed of what is left. -/
syntax "gives_kept " ident str : command
set_option hygiene false in
open Lean in
macro_rules
  | `(gives_kept $name $item) => do
    let of := item.getString
    let signature := Syntax.mkStrLit s!"kept_if_given (Environment, () -> {of}?) -> {of}?"
    let absent := Syntax.mkStrLit s!"missing ({of}?) -> bool"
    `(theorem $name {world : World} {r : Roll} (depth : Nat) {key : String} {held : List (String × Value)} {gives : Value → State → Prop} (state : State) (h : Enrolled world r state.objects)
          (some_ : ∀ {value after}, gives value after → ∃ address, value = .object address) (loose : ∀ {value after locals}, gives value after → gives value { after with locals })
          (attempt : ∀ less, less < depth → ∀ more locals, Calls (checking less) key [] (State.mk locals state.globals (state.objects ++ more) state.world) (Right gives) held) :
          Calls (checking depth) (key% $signature) [.object r.record, .function key held] state (Right gives) := by
        have there_is (address : Nat) : Gives exported (key% $absent) [.object address] (.truth false) := by word_does []
        obtain ⟨locals0, globals, objects, output⟩ := state
        refine Calls.right (function := function% $signature) (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        onward mark_is (state := State.mk _ _ _ _) (by exact h)
        rintro _ _ ⟨one, two, three, rfl, rfl⟩
        straight []
        refine ⟨key, held, ⟨rfl, rfl⟩, ?_⟩
        refine Calls.go (attempt depth (by omega) _ _) (Post.tried_easy (by easily) fun now => Meets.failing (forms := [_]) (by rfl) (by rfl) (raises_never (by rfl)) (by easily)) ?_
        rintro value ⟨_, _, _, _⟩ given
        obtain ⟨address, rfl⟩ := some_ given
        straight [Outcome.caught, ↓(there_is _).calls]
        exact loose given)
gives_kept kept_if_given_is "list<Declaration>"
rests_on kept_if_given_is
end Language.Kernel
