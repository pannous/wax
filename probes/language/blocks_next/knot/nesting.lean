/- What stands for a container of a block's types, `list(Tree)`: which terms are containers, and what a term is with a type of the block for each. -/
import enclosing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site}

/-- A block being made plain: its parameters' variables with their types, the variable for each type written in it, and for each type added, its variable and the container it stands for. -/
structure Nesting where
  parameters : List (Int × Term)
  types : List Int
  added : List (Int × Term)
/-- The variables of all its types. -/
def Nesting.keys (nesting : Nesting) : List Int := nesting.types ++ nesting.added.map (·.1)
/-- The variables a container may name. -/
def Nesting.scope (nesting : Nesting) : List Int := nesting.parameters.map (·.1) ++ nesting.keys
/-- A type declared before, at its parameters, which name only what every type of the block may: a container. -/
def Nesting.Contains (nesting : Nesting) (world : World) (container : Term) : Prop := ∃ id levels args block, container = (Term.constant id levels).applied args ∧ world.block id = some block ∧ args.length = block.parameters ∧
  ∀ arg ∈ args, ∀ key ∈ arg.frees, key ∈ nesting.scope

/-! ### The record -/

/-- The record of a nesting being undone, whose three lists change, and the variables it holds. -/
structure Undoing (nesting : Nesting) (s : Site) (held : List (Nat × Object)) (sight : List Object) (u : Nat) (w p : Value) (T C A : Nat) : Prop where
  record : ∃ fields, (u, .record "Unnesting" fields) ∈ held ∧ ∀ name, fields.lookup name = [("c", Value.object s.checker), ("block", w), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)].lookup name
  parameters : Variables sight (nesting.parameters.map (·.1)) p
  types : ∃ variables, (T, .list variables) ∈ held ∧ variables.length = nesting.keys.length ∧ ∀ (place : Nat) key, nesting.keys[place]? = some key → ∃ item, variables[place]? = some item ∧ Varies sight key item
theorem Undoing.moved {nesting : Nesting} {held held' : List (Nat × Object)} {sight others : List Object} {u : Nat} {w p : Value} {T C A : Nat} (h : Undoing nesting s held sight u w p T C A) (among_ : ∀ place ∈ [u, T], ∀ object, (place, object) ∈ held → (place, object) ∈ held') (sees : Sees sight others) : Undoing nesting s held' others u w p T C A :=
  let ⟨record, parameters, variables, is, long, each⟩ := h
  ⟨let ⟨fields, is, reads⟩ := record; ⟨fields, among_ _ (by simp) _ is, reads⟩, parameters.seen sees, variables, among_ _ (by simp) _ is, long, fun place key at_ => let ⟨item, is, varies⟩ := each place key at_; ⟨item, is, varies.seen sees⟩⟩
theorem Undoing.seen {nesting : Nesting} {held : List (Nat × Object)} {sight others : List Object} {u : Nat} {w p : Value} {T C A : Nat} (sees : Sees sight others) (h : Undoing nesting s held sight u w p T C A) : Undoing nesting s held others u w p T C A := h.moved (fun _ _ _ is => is) sees
/-- The fields of its record, as they stand now. -/
theorem Undoing.reads {nesting : Nesting} {held : List (Nat × Object)} {sight objects : List Object} {u : Nat} {w p : Value} {T C A : Nat} (h : Undoing nesting s held sight u w p T C A) (beside : Beside world types s held objects) (now : State) (field : String) (still : now.objects = objects) :
    now.part field (.object u) = [("c", Value.object s.checker), ("block", w), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)].lookup field :=
  let ⟨_, among_, is⟩ := h.record; (part_is (beside.is among_) now field still).trans (is field)
/-- The variables of all its types stand in a list. -/
theorem Undoing.variables {nesting : Nesting} {held : List (Nat × Object)} {objects : List Object} {u : Nat} {w p : Value} {T C A : Nat} (h : Undoing nesting s held ((s.by held).seen objects) u w p T C A) (beside : Beside world types s held objects) : Variables objects nesting.keys (.object T) :=
  let ⟨variables, among_, long, each⟩ := h.types
  ⟨T, variables, rfl, beside.is among_, long, fun place key at_ => let ⟨item, is, varies⟩ := each place key at_; ⟨item, is, varies.seen hide_sees⟩⟩

/-- What a call gives is all that this says. -/
theorem _root_.Language.Forms.Calls.so {program : Program} {key : String} {values : List Value} {state : State} {gives gives' : Value → State → Prop} {held : List (String × Value)} (h : Calls program key values state (Right gives) held) (goes : ∀ value after, gives value after → gives' value after) :
    Calls program key values state (Right gives') held := h.then fun outcome after is => by cases outcome <;> first | exact goes _ _ is | trivial | exact is.elim
/-- A list just made of terms that hold. -/
theorem AllHeld.fresh {objects : List Object} (pairs : List (Term × Value)) (each : ∀ pair ∈ pairs, Held objects pair.1 pair.2) : AllHeld (objects ++ [.list (pairs.map (·.2))]) (pairs.map (·.1)) (.object objects.length) := by
  refine ⟨_, _, rfl, List.getElem?_concat_length, by simp, fun place term at_ => ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨pair, is, rfl⟩ := at_
  exact ⟨pair.2, by simp [is], (each pair (List.mem_of_getElem? is)).seen (Sees.more _)⟩
/-- The parts of a term, in a list. -/
theorem parts_is {term : Term} {x : Value} (state : State) (hx : Held state.objects term x) : Calls exported (key% "parts (Term) -> list<Term>") [x] state (New state fun objects value => AllHeld objects term.parts value) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  cases term with
  | apply | projection =>
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    body_does [facts]
    exact ⟨_, _, rfl, rfl, by first | exact AllHeld.fresh [(_, _), (_, _)] (by simpa using ⟨hf, ha⟩) | exact AllHeld.fresh [(_, _)] (by simpa using ha)⟩
  | lambda | pi =>
    obtain ⟨_, ⟨binder, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    body_does [facts]
    exact ⟨_, _, rfl, rfl, AllHeld.fresh [(_, _), (_, _)] (by simpa using ⟨hf, ha⟩)⟩
  | letIn =>
    obtain ⟨_, ⟨binder, f, a, c, rfl, hf, ha, hc⟩, facts⟩ := hx.read
    body_does [facts]
    exact ⟨_, _, rfl, rfl, AllHeld.fresh [(_, _), (_, _), (_, _)] (by simpa using ⟨hf, ha, hc⟩)⟩
  | constant | large =>
    obtain ⟨_, ⟨name, list, rfl, items⟩, facts⟩ := hx.read
    body_does [facts]
    exact ⟨_, _, rfl, rfl, AllHeld.fresh [] (by simp)⟩
  | _ =>
    obtain ⟨_, rfl, facts⟩ := hx.read
    body_does [facts]
    exact ⟨_, _, rfl, rfl, AllHeld.fresh [] (by simp)⟩
rests_on parts_is

/-! ### Which container a term applies -/

/-- What `container_of` finds of a term: nothing, or the container that it applies to the rest of its arguments. -/
def Contained (world : World) (nesting : Nesting) (term : Term) (_ : List Term) (objects : List Object) (value : Value) : Prop :=
  value = .nothing ∨ ∃ container rest, term = container.applied rest ∧ nesting.Contains world container ∧ Held objects container value
theorem Variables.joined {objects : List Object} {keys more : List Int} {items others : List Value} {place : Nat} (there : objects[place]? = some (.list (items ++ others))) (long : items.length = keys.length) (long' : others.length = more.length)
    (each : ∀ (place : Nat) key, keys[place]? = some key → ∃ item, items[place]? = some item ∧ Varies objects key item) (each' : ∀ (place : Nat) key, more[place]? = some key → ∃ item, others[place]? = some item ∧ Varies objects key item) : Variables objects (keys ++ more) (.object place) := by
  refine ⟨place, _, rfl, there, by simp [long, long'], fun at_ key is => ?_⟩
  rcases Nat.lt_or_ge at_ keys.length with low | high
  · rw [List.getElem?_append_left low] at is
    rw [List.getElem?_append_left (by omega)]; exact each at_ key is
  · rw [List.getElem?_append_right high] at is
    rw [List.getElem?_append_right (by omega), long]; exact each' _ key is
macro "container% " name:str : term => `(variable% $name ∈ "container_of (Unnesting, Term) -> Term?")
/-- Whether a parameter names a variable that none of these is. -/
theorem names_other_is (depth : Nat) {term : Term} {x list : Value} {keys : List Int} (state : State) (hx : Held state.objects term x) (hl : Variables state.objects keys list) :
    Calls (checking depth) (key% "λ (fn λ<list<Term>>, Term) -> bool" ∈ "container_of (Unnesting, Term) -> Term?") [x] state (Right fun value after => ∃ yes more, value = .truth yes ∧ after = { state with objects := state.objects ++ more } ∧ (yes = false → ∀ key ∈ term.frees, key ∈ keys)) [(container% "in_scope", list)] := by
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward free_variables_is depth (State.mk _ _ _ _) (by exact hx)
  rintro _ _ ⟨more, place, ids, rfl, rfl, there, names⟩
  straight []
  have each : ∀ less, less < depth → ∀ (done : Nat) item (now : State), (ids.map Value.int)[done]? = some item → (∃ more', now.objects = state.objects ++ more ++ more' ∧ ∀ place < done, ∀ id, ids[place]? = some id → id ∈ keys) → now.globals = state.globals → now.world = state.world →
      Calls (checking less) (key% "λ (fn λ<list<Term>>, int) -> bool" ∈ "λ (fn λ<list<Term>>, Term) -> bool") [item] now (Right (Sought (fun done objects => ∃ more', objects = state.objects ++ more ++ more' ∧ ∀ place < done, ∀ id, ids[place]? = some id → id ∈ keys)
        (fun _ objects => ∃ more', objects = state.objects ++ more ++ more') done now)) [(container% "in_scope", list)] := by
    rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more', rfl, before⟩ rfl rfl
    obtain ⟨id, given, rfl⟩ : ∃ id, ids[done]? = some id ∧ Value.int id = item := by simpa using at_
    simp only [↓calls_stay]; refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine Calls.new (state := State.mk _ _ _ _) (free_made id _) fun value new varies => ?_
    straight []
    refine Calls.new (place_among_is (State.mk _ _ _ _) (by exact varies.held) (by simpa using hl.seen (Sees.more (objects := state.objects) (more ++ (more' ++ new))))) ?_
    rintro _ new' (⟨rfl, none⟩ | ⟨place, key, rfl, given', is⟩)
    · straight [↓(same_ints _ _).calls]
      exact ⟨true, _, rfl, rfl, more' ++ (new ++ new'), by simp⟩
    · straight [↓(same_ints _ _).calls]
      refine ⟨false, _, by simp; omega, rfl, ⟨more' ++ (new ++ new'), by simp⟩, fun place' low id' here => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact before place' low id' here
      · rw [given] at here; cases here; cases is; exact List.mem_of_getElem? given'
  ending int_list_find (state := State.mk _ _ _ _) (items := ids.map .int) _ _ (fun _ _ ⟨more, is, _⟩ => is ▸ kept _ there) (fun less low done item now at_ is globals_ world_ => each less low done item now at_ is globals_ world_) ⟨[], by simp, by omega⟩
  rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
  cases yes with
  | true => obtain ⟨_, _, more', rfl⟩ := is; exact ⟨true, more ++ more', rfl, by simp, by nofun⟩
  | false =>
    obtain ⟨more', rfl, all⟩ := is
    refine ⟨false, more ++ more', rfl, by simp, fun _ key named => ?_⟩
    obtain ⟨place, low, at_⟩ := List.mem_iff_getElem.mp (names key named)
    exact all place (by simpa using low) key (by rw [List.getElem?_eq_getElem low, at_])
rests_on names_other_is
/-- What holds whether a search finds an item or not. -/
theorem found_either {yes : Bool} {count : Nat} {holds : Prop} (h : if yes then ∃ place, place < count ∧ holds else holds) : holds := by
  cases yes with
  | false => exact h
  | true => exact h.elim fun _ is => is.2
set_option hygiene false in
/-- Each argument asked whether it names a type of the block: only new objects are made. -/
macro "holds_types " each:ident undoing:ident beside:ident : tactic => `(tactic| (
  rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more, rfl⟩ rfl rfl
  have within := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨item', at_', hy⟩ := $each done _ (List.getElem?_eq_getElem (by omega))
  cases at_.symm.trans at_'
  obtain ⟨since, beside⟩ := Beside.makes $beside more
  have undoing' := Undoing.seen since.sees $undoing
  have reads := fun locals name => undoing'.reads beside (State.mk locals state.globals _ state.world) name rfl
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads, List.lookup]
  ending holds_is depth (State.mk _ _ _ _) (by exact (hy.seen since.sees).seen hide_sees) (undoing'.variables beside)
  rintro _ _ ⟨yes, more', rfl, rfl, -⟩
  exact ⟨yes, _, rfl, rfl, by cases yes <;> exact ⟨more ++ more', by simp⟩⟩))
/-- `container_of`: a container that it gives is one, and the term applies it. -/
theorem container_of_goes (whole : world.Whole) (depth : Nat) {nesting : Nesting} {held : List (Nat × Object)} {u : Nat} {w p : Value} {T C A : Nat} {term : Term} {x : Value} {state : State} (h : Beside world types s held state.objects) (undoing : Undoing nesting s held ((s.by held).seen state.objects) u w p T C A)
    (hx : Held ((s.by held).seen state.objects) term x) : Calls (checking depth) (key% "container_of (Unnesting, Term) -> Term?") [.object u, x] state (ComesBeside world types s held state (Contained world nesting term)) := by
  obtain ⟨steps, budget, depth_, fields, there, is⟩ := h.stands.checking.recorded
  have reads := fun locals name => undoing.reads h (State.mk locals state.globals state.objects state.world) name rfl
  have environment_ : ∀ locals, (State.mk locals state.globals state.objects state.world).part "environment" (.object s.checker) = some s.environment := fun locals => (part_is there _ _ rfl).trans (is _)
  refine Calls.right (function := function% "container_of (Unnesting, Term) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads, environment_, List.lookup]
  onward head_is term x (State.mk _ _ _ _) (by exact hide_sees) hx
  rintro f _ ⟨rfl, hf⟩
  straight []
  onward inductive_facts_is depth (State.mk _ _ _ _) (by exact h.stands.shows) h.stands.tells hf
  rintro facts _ ⟨rfl, rfl | ⟨⟨declared, known⟩, block, blocks, says⟩⟩
  · straight [↓facts_absent.calls]
    exact ⟨types, .here h.stands, h, .inl rfl⟩
  obtain ⟨address, written_, written, levels, families, constants, indices, counts, ids, rfl, facts_there_, block_is, block_there, -⟩ := says
  straight [↓(facts_there _).calls]
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h) fun places stands sees => arguments_comes stands (hx.seen sees)
  rintro given _ ⟨types1, objects1, rfl, since1, h1, given_⟩
  have parameters_ : ∀ objects, Sees ((s.by held).seen state.objects) objects → ∀ locals, (State.mk locals state.globals objects state.world).part "block" (.object address) = some (.object written) ∧ (State.mk locals state.globals objects state.world).part "parameters" (.object written) = some (.int block.parameters) :=
    fun objects sees locals => ⟨(part_is (sees facts_there_ (by nofun)) _ _ rfl).trans block_is, (part_is (sees block_there (by nofun)) _ _ rfl).trans rfl⟩
  have read1 := fun locals => parameters_ objects1 (Sees.then since1.sees hide_sees) locals
  have counts1 := fun locals => given_.counts (State.mk locals state.globals objects1 state.world) hide_sees
  straight [fun locals => (read1 locals).1, fun locals => (read1 locals).2, ↓counts1, ↓(below _ _).calls]
  refine ⟨fun _ => ⟨types1, since1, h1, .inl rfl⟩, fun enough => ?_⟩
  have enough : block.parameters ≤ term.arguments.length := by omega
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => taken_comes stands enough (given_.seen sees)
  rintro taken _ ⟨types2, objects2, rfl, since2, h2, taken_⟩
  obtain ⟨list, items, rfl, listed, long, each⟩ := id taken_
  have long : items.length = block.parameters := by rw [long]; simp [enough]
  have undoing2 := (undoing.seen since1.sees).seen since2.sees
  straight []
  refine Calls.go (term_list_find (state := State.mk _ _ _ _) (fun _ objects => ∃ more, objects = objects2 ++ more) (fun _ objects => ∃ more, objects = objects2 ++ more) (by rintro _ _ ⟨more, rfl⟩; exact kept _ (hide_sees listed (by nofun))) ?_ (by exact ⟨[], by simp⟩)) (by easily) ?_
  · holds_types each undoing2 h2
  rintro _ _ ⟨yes, objects3, rfl, rfl, is⟩
  obtain ⟨more3, rfl⟩ : ∃ more, objects3 = objects2 ++ more := found_either is
  obtain ⟨since3, h3⟩ := h2.makes more3
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ⟨types2, since1.then (since2.then since3), h3, .inl rfl⟩, fun _ => ?_⟩
  have sees3 : Sees ((s.by held).seen state.objects) ((s.by held).seen (objects2 ++ more3)) := (since1.then (since2.then since3)).sees
  have since23 := since2.then since3
  have read3 := fun locals => parameters_ (objects2 ++ more3) (Sees.then sees3 hide_sees) locals
  straight [fun locals => (read3 locals).1, fun locals => (read3 locals).2]
  onward Beside.goes (state := State.mk _ _ _ _) (by exact h3) fun places stands sees => dropped_comes stands enough ((given_.seen since23.sees).seen sees)
  rintro dropped _ ⟨types4, objects4, rfl, since4, h4, dropped_⟩
  obtain ⟨list', items', rfl, listed', long', each'⟩ := id dropped_
  have undoing4 := (undoing2.seen since3.sees).seen since4.sees
  straight []
  refine Calls.go (term_list_find (state := State.mk _ _ _ _) (fun _ objects => ∃ more, objects = objects4 ++ more) (fun _ objects => ∃ more, objects = objects4 ++ more) (by rintro _ _ ⟨more, rfl⟩; exact kept _ (hide_sees listed' (by nofun))) ?_ (by exact ⟨[], by simp⟩)) (by easily) ?_
  · holds_types each' undoing4 h4
  rintro _ _ ⟨yes, objects5, rfl, rfl, is⟩
  obtain ⟨more5, rfl⟩ : ∃ more, objects5 = objects4 ++ more := found_either is
  obtain ⟨since5, h5⟩ := h4.makes more5
  have undoing5 := undoing4.seen since5.sees
  have reads5 := fun locals name => undoing5.reads h5 (State.mk locals state.globals _ state.world) name rfl
  straight []
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun _ => ?_⟩
  straight [reads5, List.lookup]
  obtain ⟨parameters_list, variables, rfl, parameters_there, parameters_long, parameters_each⟩ := id undoing5.parameters
  obtain ⟨variables', among_, long_, varies_⟩ := id undoing5.types
  onward term_list_joined (State.mk _ _ _ _) (by exact hide_sees parameters_there (by nofun)) (by exact h5.is among_)
  rintro scope _ ⟨more6, place6, rfl, rfl, high6, there6⟩
  obtain ⟨since6, h6⟩ := h5.makes more6
  have scope_ : Variables (objects4 ++ more5 ++ more6) nesting.scope (.object place6) := Variables.joined there6 parameters_long long_
    (fun place key at_ => let ⟨item, is, varies⟩ := parameters_each place key at_; ⟨item, is, (varies.seen since6.sees).seen hide_sees⟩) (fun place key at_ => let ⟨item, is, varies⟩ := varies_ place key at_; ⟨item, is, (varies.seen since6.sees).seen hide_sees⟩)
  have since46 := since3.then (since4.then (since5.then since6))
  generalize objects4 ++ more5 ++ more6 = objects6 at since46 h6 scope_ there6
  have taken6 := taken_.seen since46.sees
  straight []
  refine Calls.go (term_list_find (state := State.mk _ _ _ _) (fun done objects => ∃ more, objects = objects6 ++ more ∧ ∀ place < done, ∀ arg, (term.arguments.take block.parameters)[place]? = some arg → ∀ key ∈ arg.frees, key ∈ nesting.scope) (fun _ objects => ∃ more, objects = objects6 ++ more)
    (by rintro _ _ ⟨more, rfl, -⟩; exact kept _ (hide_sees (since46.sees listed (by nofun)) (by nofun))) ?_ (by exact ⟨[], by simp, by omega⟩)) (by easily) ?_
  · rintro less _ done item ⟨locals, _, _, _⟩ at_ ⟨more, rfl, before⟩ rfl rfl
    have within := (List.getElem?_eq_some_iff.mp at_).1
    have term_is := List.getElem?_eq_getElem (l := term.arguments.take block.parameters) (i := done) (by simp; omega)
    obtain ⟨item', at_', hy⟩ := each done _ term_is
    generalize (term.arguments.take block.parameters)[done]'_ = arg at term_is hy
    cases at_.symm.trans at_'
    refine (names_other_is less (State.mk _ _ _ _) (by exact ((hy.seen since46.sees).seen hide_sees).later _) (by exact scope_.seen (Sees.more _))).so ?_
    rintro _ _ ⟨yes, more', rfl, rfl, names⟩
    refine ⟨yes, _, rfl, rfl, ?_⟩
    cases yes with
    | true => exact ⟨more ++ more', by simp⟩
    | false =>
      refine ⟨more ++ more', by simp, fun place low arg' here => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with low | rfl
      · exact before place low arg' here
      · cases term_is.symm.trans here; exact names rfl
  rintro _ _ ⟨yes, objects7, rfl, rfl, is⟩
  straight []
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun no => ?_⟩
  obtain rfl : yes = false := no
  obtain ⟨more7, rfl, names⟩ := is
  obtain ⟨since7, h7⟩ := h6.makes more7
  have since47 := since46.then since7
  have since := since1.then (since2.then since47)
  have x_ : Held ((s.by held).seen (objects6 ++ more7)) term x := hx.seen since.sees
  onward head_is term x (State.mk _ _ _ _) (by exact hide_sees) x_
  rintro head _ ⟨rfl, head_⟩
  straight []
  ending Beside.goes (state := State.mk _ _ _ _) (by exact h7) fun places stands sees => apply_comes stands (head_.seen sees) ((taken_.seen since47.sees).seen sees)
  rintro value _ ⟨types8, objects8, rfl, since8, h8, container_⟩
  refine ⟨types8, objects8, rfl, since.then since8, h8, .inr ⟨term.head.applied (term.arguments.take block.parameters), term.arguments.drop block.parameters, ?_, ?_, container_⟩⟩
  · rw [← Term.applied_append, List.take_append_drop, term.taken_apart]
  · have real : term.head.id ≠ 0 := fun none => by rw [none, whole.unnamed] at known; cases known
    obtain ⟨id, levels, is⟩ : ∃ id levels, term.head = .constant id levels := by
      revert real; cases term.head <;> simp [Term.id]
    rw [is] at blocks ⊢
    refine ⟨id, levels, _, block, rfl, blocks, by simp [enough], fun arg among_ key named => ?_⟩
    obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among_
    exact names place (by simp at low; omega) _ (List.getElem?_eq_getElem low) key named
rests_on container_of_goes
/-- `nests` only answers. -/
theorem nests_goes (whole : world.Whole) {nesting : Nesting} {held : List (Nat × Object)} {u : Nat} {w p : Value} {T C A : Nat} : ∀ (depth : Nat) {types : List Term} {term : Term} {x : Value} {state : State}, Beside world types s held state.objects → Undoing nesting s held ((s.by held).seen state.objects) u w p T C A →
    Held ((s.by held).seen state.objects) term x → Calls (checking depth) (key% "nests (Unnesting, Term) -> bool") [.object u, x] state (ComesBeside world types s held state fun _ _ value => ∃ yes, value = .truth yes) := by
  intro depth
  induction depth using Nat.strongRecOn with | _ depth deeper => ?_
  intro types term x state h undoing hx
  refine Calls.right (function := function% "nests (Unnesting, Term) -> bool") (by known) (by known) (by rfl) fun last is_ => ?_
  straight []
  onward container_of_goes whole last (state := State.mk _ _ _ _) (by exact h) (by exact undoing) (by exact hx)
  rintro found _ ⟨types1, objects1, rfl, since1, h1, found_⟩
  rcases found_ with rfl | ⟨container, rest, -, -, container_⟩
  · straight [↓(term_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
    onward Beside.goes (state := State.mk _ _ _ _) (by exact h1) fun places stands sees => stands.makes (parts_is (State.hiding _ (State.mk _ _ _ _)) ((hx.seen since1.sees).seen sees)) fun sees held => held.seen sees
    rintro parts _ ⟨types2, objects2, rfl, since2, h2, list, items, rfl, listed, long, each⟩
    have since := since1.then since2
    straight []
    ending term_list_find (state := State.mk _ _ _ _) (fun _ objects => ∃ types', Since world types (s.by held) state.objects types' objects ∧ Beside world types' s held objects ∧ Sees ((s.by held).seen objects2) ((s.by held).seen objects)) (fun _ objects => ∃ types', Since world types (s.by held) state.objects types' objects ∧ Beside world types' s held objects)
      (by rintro _ _ ⟨types', since', h', sees⟩; exact hide_sees (sees listed (by nofun)) (by nofun)) (by
        rintro less low done item ⟨locals, _, _, _⟩ at_ ⟨types3, since3, h3, sees3⟩ rfl rfl
        have within := (List.getElem?_eq_some_iff.mp at_).1
        obtain ⟨item', at_', hy⟩ := each done _ (List.getElem?_eq_getElem (by omega))
        cases at_.symm.trans at_'
        refine Calls.right (function := _) (by known) (by known) (by rfl) fun before is' => ?_
        straight []
        ending deeper before (by omega) (state := State.mk _ _ _ _) (by exact h3) (by exact undoing.seen since3.sees) (by exact hy.seen sees3)
        rintro _ _ ⟨types4, objects4, rfl, since4, h4, yes, rfl⟩
        have sees4 : Sees _ _ := Sees.then sees3 since4.sees
        exact ⟨yes, _, rfl, rfl, by cases yes with | false => exact ⟨types4, since3.then since4, h4, sees4⟩ | true => exact ⟨types4, since3.then since4, h4⟩⟩) (by exact ⟨types2, since, h2, fun there _ => there⟩)
    rintro _ _ ⟨yes, objects', rfl, rfl, is⟩
    obtain ⟨types', since', h'⟩ : ∃ types', Since world types (s.by held) state.objects types' objects' ∧ Beside world types' s held objects' := by
      cases yes with
      | false => exact is.elim fun types' is => ⟨types', is.1, is.2.1⟩
      | true => exact is.elim fun _ is => is.2
    exact ⟨types', objects', rfl, since', h', yes, rfl⟩
  · obtain ⟨address, _, _, rfl, -⟩ := Held.is.mp container_
    straight [↓(term_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls]
    exact ⟨types1, since1, h1⟩
rests_on nests_goes
end Language.Kernel
