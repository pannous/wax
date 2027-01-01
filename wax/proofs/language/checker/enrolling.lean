/- A declaration entered into its environment: under a new id, or in the place of the promise it keeps. -/
import enrolled
import refused
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-! ### Words -/

/-- A list with the items of another after its own. -/
syntax "list_extended " ident str : command
set_option hygiene false in  -- rintro takes `rfl` for the equality only by its bare name
open Lean in
macro_rules
  | `(list_extended $name $item) => do
    let of := item.getString
    let named (part : String) := Lean.mkIdentFrom name (name.getId.appendAfter part)
    let walked := Syntax.mkStrLit s!"walked (list<{of}>) -> list<{of}>"
    let extend := Syntax.mkStrLit s!"extend (list<{of}>, list<{of}>) -> ø"
    let plus := Syntax.mkStrLit s!"+= (list<{of}>, list<{of}>) -> list<{of}>"
    `(theorem $(named "_extended") {a b : Nat} {items others : List Value} (state : State) (apart : a ≠ b) (there : state.objects[a]? = some (.list items)) (beside : state.objects[b]? = some (.list others)) :
          Calls exported (key% $plus) [.object a, .object b] state (Right fun value after => value = .object a ∧ after = state.listed a (items ++ others)) := by
        have walks (value : Value) : Gives exported (key% $walked) [value] value := by word_does []
        have low := (List.getElem?_eq_some_iff.mp there).1
        have extended : ∀ locals, Calls exported (key% $extend) [.object a, .object b] (State.mk locals state.globals state.objects state.world) (Right fun _ after => after = (State.mk locals state.globals state.objects state.world).listed a (items ++ others)) := by
          intro locals
          refine Calls.plainly (function := _) (by known) (by rfl) ?_
          straight [↓(walks _).calls]
          refine ($(named "_count") _ (by exact beside) _).mpr ?_
          refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "xs" ∈ $extend) = some (.object a) ∧ now.read (variable% "held·" ∈ $extend) = some (.object b) ∧ now.globals = state.globals ∧ now.world = state.world ∧
            now.objects = state.objects.set a (.list (items ++ others.take done))) others.length rfl ?_ ⟨by reads, by reads, rfl, rfl, by simpa [State.counting, write_objects] using (set_there there).symm⟩ ?_⟩
          · rintro done ⟨locals, _, _, _⟩ within ⟨xs_is, held_is, rfl, rfl, rfl⟩
            turning [xs_is, held_is]
            onward $(named "_item") _ _ (by show (List.set _ _ _)[_]? = _; rw [List.getElem?_set_ne apart]; exact beside)
            rintro item _ ⟨rfl, -, is⟩
            have is := is (by omega)
            rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
            turning [xs_is, held_is]
            onward $(named "_add") _ _ (List.getElem?_set_self low)
            rintro _ _ rfl
            turning [read_made, write_made, State.listed]
            exact ⟨⟨xs_is, held_is, by rw [List.take_add_one, is, List.append_assoc]; rfl⟩, rfl⟩
          · rintro ⟨locals, _, _, _⟩ ⟨xs_is, held_is, rfl, rfl, rfl⟩
            turning [State.listed]
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight []
        onward extended _
        rintro _ _ rfl
        straight [State.listed])
list_extended int_list "int"
list_extended declaration_list "Declaration"
list_set declaration_list "Declaration"

/-- Two lists of texts that compare as equal are. -/
theorem texts_same {a b : Nat} {one other : List String} (state : State) (there : state.objects[a]? = some (.list (one.map .text))) (beside : state.objects[b]? = some (.list (other.map .text))) :
    Calls exported (key% "!= (list<text>, list<text>) -> bool") [.object a, .object b] state (Right fun value after => after = state ∧ ∃ yes, value = .truth yes ∧ (yes = false → one = other)) := by
  have counts := fun locals post => text_list_count (State.mk locals state.globals state.objects state.world) there post
  have counts' := fun locals post => text_list_count (State.mk locals state.globals state.objects state.world) beside post
  have same : ∀ locals, Calls exported (key% "== (list<text>, list<text>) -> bool") [.object a, .object b] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes ∧ (yes = true → one = other)) := by
    intro locals
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓counts, ↓counts', ↓(differ _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls]
    intro long
    refine Meets.each (fun done now => now.read (variable% "xs" ∈ "== (list<text>, list<text>) -> bool") = some (.object a) ∧ now.read (variable% "ys" ∈ "== (list<text>, list<text>) -> bool") = some (.object b) ∧ now.read (variable% "first·" ∈ "== (list<text>, list<text>) -> bool") = some (.int 1) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ∧ ∀ before : Nat, before < done → one[before]? = other[before]?) one.length (by omega) ?_ ⟨by reads, by reads, by reads, rfl, rfl, rfl, fun _ no => absurd no (by omega)⟩ ?_
    · rintro done ⟨locals, _, _, _⟩ within ⟨xs_is, ys_is, first_is, rfl, rfl, rfl, behind⟩
      turning [xs_is, ys_is, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls]
      onward text_list_item _ _ (by exact there)
      rintro x _ ⟨rfl, -, x_is⟩
      have x_is := x_is (by omega)
      rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at x_is
      obtain rfl : .text one[done] = x := by simpa using x_is
      turning [xs_is, ys_is, first_is]
      onward text_list_item _ _ (by exact beside)
      rintro y _ ⟨rfl, -, y_is⟩
      have y_is := y_is (by omega)
      have within' : done < other.length := by omega
      rw [show (1 + ((done : Int) + 1) - 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within'] at y_is
      obtain rfl : .text other[done] = y := by simpa using y_is
      turning [xs_is, ys_is, first_is, ↓(same_texts _ _).calls, ↓(inverted _).calls]
      intro same
      refine ⟨fun before less => ?_, by simp [limitOf]⟩
      by_cases last : before = done
      · subst last; rw [List.getElem?_eq_getElem within, List.getElem?_eq_getElem within', same]
      · exact behind before (by omega)
    · rintro ⟨locals, _, _, _⟩ ⟨xs_is, ys_is, first_is, rfl, rfl, rfl, behind⟩
      turning []
      refine List.ext_getElem? fun place => ?_
      by_cases within : place < one.length
      · exact behind place within
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward same _
  rintro _ _ ⟨rfl, yes, rfl, is⟩
  straight [↓(inverted _).calls]
  cases yes
  · exact .inr rfl
  · exact .inl ⟨rfl, is rfl⟩
rests_on texts_same

theorem id_missing : Gives exported (key% "missing (int?) -> bool") [.nothing] (.truth true) := by word_does []
theorem id_given (n : Int) : Gives exported (key% "missing (int?) -> bool") [.int n] (.truth false) := by word_does []
theorem id_absent : Gives exported (key% "present (int?) -> bool") [.nothing] (.truth false) := by word_does [↓id_missing.calls, ↓(inverted _).calls]
theorem id_there (n : Int) : Gives exported (key% "present (int?) -> bool") [.int n] (.truth true) := by
  have fails (value : Value) : Gives exported (key% "failed (int) -> bool") [value] (.truth false) := by word_does []
  word_does [↓(id_given n).calls, ↓(inverted _).calls, ↓(fails _).calls]
theorem id_taken (n : Int) : Gives exported (key% "! (int?) -> int") [.int n] (.int n) := by word_does [↓(id_given n).calls]

/-! ### Names -/

@[simp] theorem boxed {value : Value} (state : State) : exported.operate state "box" [value] = (state, .value value) := by cases value <;> rfl
/-- What a call gives, said in other words. -/
theorem _root_.Language.Forms.Calls.rightly {program : Program} {key : String} {values : List Value} {state : State} {gives says : Value → State → Prop} {held : List (String × Value)} (h : Calls program key values state (Right gives) held)
    (so : ∀ value after, gives value after → says value after) : Calls program key values state (Right says) held := h.then (by rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | exact so _ after given)
map_get ids int_list "text" "int"
variable {world : World} {r : Roll}
/-- What a map of names gives for this one. -/
def Naming.Gives (objects : List Object) (m : MapPlaces) (name : String) (value : Value) : Prop := ∃ (keys : List String) (values : List Value), MapOf "map<text, int>" objects keys values m.1 m.2 ∧ Got keys values name value
theorem Naming.Gives.still {objects others : List Object} {m : MapPlaces} {name : String} {value : Value} (h : Naming.Gives objects m name value) (same : ∀ address ∈ spread m, others[address]? = objects[address]?) : Naming.Gives others m name value :=
  let ⟨keys, values, mapped, got⟩ := h; ⟨keys, values, MapHeld.still mapped same, got⟩
/-- A map stands for one list of keys and one of values. -/
theorem MapHeld.once {κ : Type} [Keyed κ] {kind : String} {keys keys' : List κ} {values values' : List Value} {map : Nat} {places : Nat × Nat × Nat} {objects : List Object} {said said' : List Value → Prop} (held : ∀ one other : κ, Keyed.held one = Keyed.held other → one = other)
    (h : MapHeld kind objects keys values map places said) (g : MapHeld kind objects keys' values' map places said') : keys = keys' ∧ values = values' :=
  ⟨List.map_inj_right (fun _ _ is => held _ _ is) |>.mp (by simpa using h.2.1.symm.trans g.2.1), by simpa using h.2.2.1.symm.trans g.2.2.1⟩
theorem Naming.Gives.one {objects : List Object} {m : MapPlaces} {name : String} {value other : Value} (h : Naming.Gives objects m name value) (g : Naming.Gives objects m name other) : value = other := by
  obtain ⟨keys, values, mapped, got⟩ := h
  obtain ⟨_, _, mapped', got'⟩ := g
  obtain ⟨rfl, rfl⟩ := MapHeld.once (fun _ _ is => by cases is; rfl) mapped mapped'
  exact Got.one mapped.2.2.2.1.choose_spec.1.2.2 got got'
/-- The id a name has among these, or nothing. -/
theorem name_got (depth : Nat) {fits : String → Int → Prop} {m : MapPlaces} (name : String) (state : State) (h : Naming.Names fits state.objects m) :
    Calls (checking depth) (key% "get (map<text, int>, text) -> int?") [.object m.1, .text name] state (Right fun value after => after = state ∧ Naming.Gives state.objects m name value ∧ (value = .nothing ∨ ∃ n : Int, value = .int n)) := by
  obtain ⟨keys, values, is, all, -⟩ := h
  refine (ids_got depth name state is).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨rfl, got⟩ := given
  exact ⟨rfl, ⟨keys, values, is, got⟩, got.imp (·.1) fun ⟨_, _, there⟩ => all _ (List.mem_of_getElem? there)⟩
/-- What the scopes give for a name: the one being read, those outside, core's own, in this order. -/
def Roll.Called (r : Roll) (objects : List Object) (name : String) (value : Value) : Prop :=
  Naming.Gives objects r.ids name value ∧ value ≠ .nothing ∨ Naming.Gives objects r.ids name .nothing ∧ (Naming.Gives objects r.outer name value ∧ value ≠ .nothing ∨ Naming.Gives objects r.outer name .nothing ∧ Naming.Gives objects r.core name value)
theorem Roll.Called.one {objects : List Object} {name : String} {value other : Value} (h : r.Called objects name value) (g : r.Called objects name other) : value = other := by
  rcases h with ⟨h, some_⟩ | ⟨h, ⟨h2, some_⟩ | ⟨h2, h3⟩⟩ <;> rcases g with ⟨g, some_'⟩ | ⟨g, ⟨g2, some_'⟩ | ⟨g2, g3⟩⟩ <;>
    first | exact h.one g | exact h2.one g2 | exact h3.one g3 | exact absurd (h.one g) some_ | exact absurd (g.one h) some_' | exact absurd (h2.one g2) some_ | exact absurd (g2.one h2) some_'
theorem named_told (depth : Nat) (name : String) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "named_id (Environment, text) -> int?") [.object r.record, .text name] state (Right fun value after => after = state ∧ r.Called state.objects name value ∧ (value = .nothing ∨ ∃ n : Int, value = .int n)) := by
  obtain ⟨fields, there, is⟩ := h.facts .record
  have part := part_is there
  refine Calls.right (function := function% "named_id (Environment, text) -> int?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part, is.ids]
  onward name_got depth name _ (by exact h.facts .ids)
  rintro _ _ ⟨rfl, own, rfl | ⟨n, rfl⟩⟩
  case' inr =>
    straight [↓(id_there _).calls]
    exact .inl ⟨own, nofun⟩
  straight [↓id_absent.calls, part, is.outer]
  onward name_got depth name _ (by exact h.facts .outer)
  rintro _ _ ⟨rfl, outside, rfl | ⟨n, rfl⟩⟩
  case' inr =>
    straight [↓(id_there _).calls]
    exact .inr ⟨own, .inl ⟨outside, nofun⟩⟩
  straight [↓id_absent.calls, part, is.core]
  onward name_got depth name _ (by exact h.facts .core)
  rintro value _ ⟨rfl, core_, given⟩
  exact ⟨rfl, .inr ⟨own, .inr ⟨outside, core_⟩⟩, given⟩
theorem named_id_is (depth : Nat) (name : String) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "named_id (Environment, text) -> int?") [.object r.record, .text name] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ n : Int, value = .int n)) :=
  (named_told depth name state h).rightly fun _ _ ⟨is, _, given⟩ => ⟨is, given⟩
/-- A promise of this id waits for a declaration of this name. -/
def Roll.Promised (r : Roll) (objects : List Object) (name : String) (id : Int) : Prop :=
  r.Called objects name (.int id) ∧ ∃ (keys : List Int) (values : List Value), MapOf "map<int, bool>" objects keys values r.promised.1 r.promised.2 ∧ id ∈ keys
theorem Roll.Promised.still {objects others : List Object} {name : String} {id : Int} (h : r.Promised objects name id) (same : ∀ p, ∀ address ∈ r.places p, others[address]? = objects[address]?) : r.Promised others name id := by
  obtain ⟨called, keys, values, mapped, among⟩ := h
  refine ⟨?_, keys, values, MapHeld.still mapped (same .promised), among⟩
  rcases called with ⟨h, some_⟩ | ⟨h, ⟨h2, some_⟩ | ⟨h2, h3⟩⟩
  · exact .inl ⟨h.still (same .ids), some_⟩
  · exact .inr ⟨h.still (same .ids), .inl ⟨h2.still (same .outer), some_⟩⟩
  · exact .inr ⟨h.still (same .ids), .inr ⟨h2.still (same .outer), h3.still (same .core)⟩⟩
theorem Roll.Promised.one {objects : List Object} {name : String} {id other : Int} (h : r.Promised objects name id) (g : r.Promised objects name other) : id = other := by
  have := h.1.one g.1; simpa using this
/-- What is declared has an id, and 0 is none. -/
theorem Enrolled.nonzero {objects : List Object} {id : Int} {declared : Declared} (h : Enrolled world r objects) (known : world.declared id = some declared) : id ≠ 0 := by
  obtain ⟨_, _, _, all, _⟩ := h.facts .log
  have := (all id declared known).1; omega
/-- What the scopes give for a name fits it: none, or an id declared and told of under that name. -/
theorem Enrolled.fitting {objects : List Object} {name : String} {id : Int} (h : Enrolled world r objects) (called : r.Called objects name (.int id)) : r.Fits world name id := by
  have given {m : MapPlaces} (names : Naming.Names (r.Fits world) objects m) (gives : Naming.Gives objects m name (.int id)) : r.Fits world name id := by
    obtain ⟨keys, values, mapped, -, each⟩ := names
    obtain ⟨_, _, mapped', got⟩ := gives
    obtain ⟨rfl, rfl⟩ := MapHeld.once (fun _ _ is => by cases is; rfl) mapped mapped'
    rcases got with ⟨no, _⟩ | holds
    · cases no
    · exact each _ _ holds
  rcases called with ⟨is, -⟩ | ⟨-, ⟨is, -⟩ | ⟨-, is⟩⟩
  · exact given (h.facts .ids) is
  · exact given (h.facts .outer) is
  · exact given (h.facts .core) is
/-- An id is found under no name but those told of. -/
theorem Enrolled.means {objects : List Object} {name : String} {id : Int} (h : Enrolled world r objects) (called : r.Called objects name (.int id)) (nonzero : id ≠ 0) : r.means name id :=
  ((h.fitting called).resolve_left nonzero).2
/-- A promise found is an assumption of the world, and none is found only where none waits. -/
theorem promise_told (depth : Nat) (name : String) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "promise_of (Environment, text) -> int?") [.object r.record, .text name] state (Right fun value after => after = state ∧ (value = .nothing ∧ (∀ id, ¬ r.Promised state.objects name id) ∨
      ∃ (id : Int) (declared : Declared), value = .int id ∧ world.declared id = some declared ∧ declared.kind = .postulate ∧ (world.block id = none ∧ world.text ≠ some (.constant id [])) ∧ r.waits id ∧ r.means name id ∧ r.Promised state.objects name id)) := by
  obtain ⟨fields, there, is⟩ := h.facts .record
  obtain ⟨keys, values, promised, all⟩ := h.facts .promised
  have part := part_is there
  refine Calls.right (function := function% "promise_of (Environment, text) -> int?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward named_told depth name _ (by exact h)
  rintro _ _ ⟨rfl, called, rfl | ⟨n, rfl⟩⟩
  · straight [↓id_absent.calls]
    exact fun id waits => by have := called.one waits.1; cases this
  straight [↓(id_there _).calls, part, is.promised]
  onward truths_has depth n _ (by exact promised)
  rintro _ _ ⟨rfl, found, rfl, is⟩
  cases found
  · straight []
    rintro id ⟨called', keys', values', promised', among⟩
    have same := called.one called'; cases same
    obtain ⟨rfl, -⟩ := MapHeld.once (fun _ _ is => by cases is; rfl) promised promised'
    exact absurd (is.mpr among) (by simp)
  · straight []
    obtain ⟨⟨before, known, assumed, blockless⟩, waits⟩ := all _ (is.mp rfl)
    exact ⟨before, known, assumed, blockless, waits, h.means called (h.nonzero known), called, keys, values, promised, is.mp rfl⟩
theorem promise_of_is (depth : Nat) (name : String) (state : State) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "promise_of (Environment, text) -> int?") [.object r.record, .text name] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ (id : Int) (declared : Declared), value = .int id ∧ world.declared id = some declared ∧ declared.kind = .postulate ∧ world.block id = none ∧ r.waits id ∧ r.means name id)) :=
  (promise_told depth name state h).rightly fun _ _ ⟨is, given⟩ => ⟨is, given.imp (·.1) fun ⟨id, declared, a, b, c, d, e, f, _⟩ => ⟨id, declared, a, b, c, d.1, e, f⟩⟩
rests_on promise_of_is

/-! ### The entry -/

/-- The environment goes on in this world, everything outside it seen as before. -/
structure Goes (world : World) (r : Roll) (state after : State) : Prop where
  globals : after.globals = state.globals
  output : after.world = state.world
  sees : Sees (r.seen state.objects) (r.seen after.objects)
  enrolled : Enrolled world r after.objects
theorem Goes.then {first last : World} {state now after : State} (one : Goes first r state now) (two : Goes last r now after) : Goes last r state after :=
  ⟨two.globals.trans one.globals, two.output.trans one.output, Sees.then one.sees two.sees, two.enrolled⟩
/-- On to where something else is known of the lists. -/
theorem Goes.on {first last : World} {keeps : Rests → Prop} {state now after : State} (one : Goes first r state now) (two : Goes last (r.keeping keeps) now after) : Goes last (r.keeping keeps) state after :=
  ⟨two.globals.trans one.globals, two.output.trans one.output, Sees.then one.sees two.sees, two.enrolled⟩
theorem Goes.known {keeps : Rests → Prop} {state after : State} (h : Goes world r state after) (follows : ∀ kept, r.keeps kept → keeps kept) : Goes world (r.keeping keeps) state after :=
  ⟨h.globals, h.output, h.sees, h.enrolled.known follows⟩
/-- One part changed. -/
theorem Enrolled.goes {state after : State} (h : Enrolled world r state.objects) (p : Part) (globals : after.globals = state.globals) (output : after.world = state.world) (long : after.objects.length = state.objects.length)
    (same : ∀ address, address ∉ r.places p → after.objects[address]? = state.objects[address]?) (now : Fact world (r.seen state.objects) after.objects r p) : Goes world r state after :=
  ⟨globals, output, by rw [Roll.seen_same p long same]; exact fun there _ => there, h.changed p long same now⟩
theorem set_apart {objects : List Object} {address other : Nat} {object : Object} (apart : other ∉ [address]) : (objects.set address object)[other]? = objects[other]? := List.getElem?_set_ne (fun is => apart (by simp [is]))
/-- The same places, where this id waits for no declaration. -/
abbrev Roll.unwaited (r : Roll) (id : Int) : Roll := { r with waits := fun other => r.waits other ∧ other ≠ id }
/-- No promise of this id is left. -/
def Unpromised (world : World) (r : Roll) (objects : List Object) (id : Int) : Prop := ∃ (keys : List Int) (values : List Value), MapOf "map<int, bool>" objects keys values r.promised.1 r.promised.2 ∧ id ∉ keys ∧ ∀ other ∈ keys, r.Waits world other
theorem Unpromised.still {objects objects' : List Object} {id : Int} (h : Unpromised world r objects id) (same : ∀ address ∈ r.places .promised, objects'[address]? = objects[address]?) : Unpromised world r objects' id :=
  let ⟨keys, values, is, rest⟩ := h; ⟨keys, values, MapHeld.still is same, rest⟩
theorem Unpromised.unwaited {objects : List Object} {id : Int} (h : Unpromised world r objects id) : Unpromised world (r.unwaited id) objects id :=
  let ⟨keys, values, is, gone, all⟩ := h; ⟨keys, values, is, gone, fun other among => ⟨(all other among).1, (all other among).2, fun same => gone (same ▸ among)⟩⟩
theorem Enrolled.unwaited {objects : List Object} {id : Int} (h : Enrolled world r objects) (free : Unpromised world r objects id) : Enrolled world (r.unwaited id) objects :=
  let ⟨keys, values, is, _, all⟩ := free.unwaited; h.waits ⟨keys, values, is, all⟩
/-- What is not declared waits for no declaration. -/
theorem Enrolled.unknown {objects : List Object} {id : Int} (h : Enrolled world r objects) (none : world.declared id = .none) : Unpromised world r objects id :=
  let ⟨keys, values, is, all⟩ := h.facts .promised
  ⟨keys, values, is, fun among => (by obtain ⟨⟨_, known, _⟩, _⟩ := all id among; rw [none] at known; cases known), all⟩
theorem Goes.unwaited {state after : State} {id : Int} (h : Goes world r state after) (free : Unpromised world r after.objects id) : Goes world (r.unwaited id) state after := ⟨h.globals, h.output, h.sees, h.enrolled.unwaited free⟩
theorem Goes.waiting {waits : Int → Prop} {state after : State} (h : Goes world r state after) (more : ∀ id, r.waits id → waits id) : Goes world { r with waits } state after := ⟨h.globals, h.output, h.sees, h.enrolled.waiting more⟩
/-- With its log telling of one more declaration the environment is that of the larger world. -/
theorem Enrolled.with {state after : State} {id : Int} {declared : Declared} {block : Option Block} (h : Enrolled world r state.objects) (globals : after.globals = state.globals) (output : after.world = state.world) (long : after.objects.length = state.objects.length)
    (same : ∀ address, address ∉ r.places .log → after.objects[address]? = state.objects[address]?) (log : Fact (world.with id declared block) (r.seen state.objects) after.objects r .log) (room : world.Free id declared) (free : Unpromised world r state.objects id) : Goes (world.with id declared block) r state after := by
  have seen := Roll.seen_same .log long same
  have apart : ∀ p, p ≠ .log → ∀ address ∈ r.places p, after.objects[address]? = state.objects[address]? := fun p other address among => same _ fun mine => other (h.single _ _ _ among mine)
  refine ⟨globals, output, by rw [seen]; exact fun there _ => there, h.single, fun q address among => long ▸ h.inside q address among, fun q => ?_⟩
  rw [seen]
  by_cases is : q = .log
  · exact is ▸ log
  · exact ((h.facts q).still (fun there _ => there) (apart q is)).with room is fun _ => free.still (apart .promised nofun)
rests_on Enrolled.with
theorem there_of {α : Type} {found : Option α} {value : α} {next : α → Prop} (is : found = some value) (goes : next value) : There found next := by subst is; exact goes
/-- A call leaves the variables of its caller as they are. -/
theorem _root_.Language.Forms.Calls.keeps {program : Program} {key : String} {values : List Value} {state : State} {gives : Value → State → Prop} {held : List (String × Value)} (h : Calls program key values state (Right gives) held) :
    Calls program key values state (Right fun value after => gives value after ∧ after.locals = state.locals) held := by
  rcases h with far | ⟨function, after, outcome, known, fits, ends, ended, holds⟩
  · exact .inl far
  · refine .inr ⟨function, after, outcome, known, fits, ends, ended, ?_⟩
    revert holds; cases called outcome <;> first | exact fun is => ⟨is, rfl⟩ | exact id
/-- A name given an id. -/
theorem name_put (depth : Nat) {m : MapPlaces} (p : Part) (is : p = .ids ∧ m = r.ids ∨ p = .core ∧ m = r.core) (n : Int) (name : String) (state : State) (fit : r.Fits world name n) (h : Enrolled world r state.objects) :
    Calls (checking depth) (key% "set (int, map<text, int>, text) -> ø") [.int n, .object m.1, .text name] state (Right fun _ after => Goes world r state after) := by
  have names : Naming.Names (r.Fits world) state.objects m := by
    rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.facts .ids
    · exact h.facts .core
  obtain ⟨keys, values, mapped, all, each⟩ := names
  refine (ids_set depth (.int n) name state mapped).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨elsewhere, keys', values', mapped', entered⟩ := given
  have among : r.places p = spread m := by rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have now : Naming.Names (r.Fits world) after.objects m := ⟨keys', values', mapped', fun value one => by
    obtain ⟨place, within, is⟩ := List.mem_iff_getElem.mp one
    have there : values'[place]? = some value := by rw [List.getElem?_eq_getElem within, is]
    have within' : place < keys'.length := by rw [mapped'.2.2.2.2.2.2.2]; exact within
    rcases entered place _ _ (List.getElem?_eq_getElem within') there with ⟨_, old⟩ | ⟨_, rfl⟩
    · exact all _ (List.mem_of_getElem? old)
    · exact ⟨n, rfl⟩, fun other id ⟨place, key, there⟩ => by
    rcases entered place _ _ key there with ⟨before, old⟩ | ⟨rfl, same⟩
    · exact each _ _ ⟨place, before, old⟩
    · cases same; exact fit⟩
  refine h.goes p elsewhere.globals elsewhere.world elsewhere.count (fun address apart => elsewhere.same _ fun one => apart ?_) ?_
  · rw [among]; simp only [spread, List.mem_cons] at one ⊢; exact .inr one
  · rcases is with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact now
rests_on name_put

/-- New objects beside the old. -/
theorem Enrolled.grows {state after : State} (h : Enrolled world r state.objects) (more : List Object) (is : after = { state with objects := state.objects ++ more }) : Goes world r state after := by
  subst is
  refine ⟨rfl, rfl, ?_, h.beside more⟩
  rw [Roll.seen, Roll.seen, hide_more fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among]; exact Sees.more _
/-- The id past the log's end is given to nothing yet. -/
theorem Enrolled.past {objects : List Object} {items : List Value} (h : Enrolled world r objects) (listed : objects[r.log]? = some (.list items)) : world.declared (items.length + 1) = none := by
  obtain ⟨items', listed', -, all, -⟩ := h.facts .log
  rw [listed] at listed'; cases listed'
  cases is : world.declared (items.length + 1)
  · rfl
  · have := (all _ _ is).2; omega
/-- An id that is not declared has no block. -/
theorem Enrolled.blockless {objects : List Object} {id : Int} (h : Enrolled world r objects) (none_ : world.declared id = none) : world.block id = none := by
  obtain ⟨_, _, _, _, blocks, -⟩ := h.facts .log
  cases is : world.block id
  · rfl
  · obtain ⟨_, known⟩ := blocks _ _ is; rw [none_] at known; cases known
/-- A declaration written at the end of the log. -/
theorem Enrolled.appended {state after : State} {items : List Value} {declared : Declared} {block : Option Block} {value : Value} (h : Enrolled world r state.objects) (listed : state.objects[r.log]? = some (.list items))
    (says : Declares (r.seen state.objects) declared value) (founds : Founds (world.with (items.length + 1) declared block) (r.seen state.objects) (items.length + 1) value) (is : after = state.listed r.log (items ++ [value])) : Goes (world.with (items.length + 1) declared block) r state after := by
  subst is
  have none_ := h.past listed
  have inside := (List.getElem?_eq_some_iff.mp listed).1
  obtain ⟨items', listed', each, all, blocks, count⟩ := h.facts .log
  rw [listed] at listed'; cases listed'
  refine h.with rfl rfl (by simp [State.listed]) (fun address apart => set_apart apart) ⟨items ++ [value], by simp [State.listed, inside], fun id found high at_ => ?_, fun id found known => ?_, World.with_blocks blocks, by simp only [World.with, List.length_append, List.length_singleton]; omega⟩ ⟨fun before known => (by rw [none_] at known; cases known), h.blockless none_⟩ ?_
  · by_cases last : id = items.length + 1
    · subst last
      rw [show ((items.length : Int) + 1 - 1).toNat = items.length by omega, List.getElem?_append_right (by omega)] at at_
      obtain rfl : value = found := by simpa using at_
      exact ⟨declared, World.with_here, says, founds⟩
    · have low : (id - 1).toNat < items.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
      rw [List.getElem?_append_left low] at at_
      obtain ⟨before, known, says, founds⟩ := each id found high at_
      exact ⟨before, by rw [World.with_apart last, known], says, founds.apart last⟩
  · by_cases last : id = items.length + 1
    · subst last; exact ⟨by omega, by simp⟩
    · rw [World.with_apart last] at known; have := all _ _ known; simp; omega
  · obtain ⟨keys, values, promised, each⟩ := h.facts .promised
    refine ⟨keys, values, promised, fun among => ?_, each⟩
    obtain ⟨⟨_, known, _⟩, _⟩ := each _ among
    exact absurd known (by simp [none_])
rests_on Enrolled.appended
/-- A declaration written in the place of its promise. -/
theorem Enrolled.kept_promise {state after : State} {items : List Value} {id : Int} {declared before : Declared} {block : Option Block} {value : Value} (h : Enrolled world r state.objects) (listed : state.objects[r.log]? = some (.list items)) (known : world.declared id = some before)
    (room : world.Free id declared) (free : Unpromised world r state.objects id) (says : Declares (r.seen state.objects) declared value) (founds : Founds (world.with id declared block) (r.seen state.objects) id value) (is : after = state.listed r.log (items.set (id - 1).toNat value)) : Goes (world.with id declared block) r state after := by
  subst is
  have inside := (List.getElem?_eq_some_iff.mp listed).1
  obtain ⟨items', listed', each, all, blocks, count⟩ := h.facts .log
  rw [listed] at listed'; cases listed'
  have within := all _ _ known
  refine h.with rfl rfl (by simp [State.listed]) (fun address apart => set_apart apart) ⟨items.set (id - 1).toNat value, by simp [State.listed, inside], fun other found high at_ => ?_, fun other found is => ?_, World.with_blocks blocks, by simp only [World.with, List.length_set]; omega⟩ room free
  · by_cases same : other = id
    · subst same
      rw [List.getElem?_set_self (by omega)] at at_
      obtain rfl := Option.some.inj at_
      exact ⟨declared, World.with_here, says, founds⟩
    · rw [List.getElem?_set_ne (by omega)] at at_
      obtain ⟨before, known, says, founds⟩ := each other found high at_
      exact ⟨before, by rw [World.with_apart same, known], says, founds.apart same⟩
  · by_cases same : other = id
    · subst same; simp; omega
    · rw [World.with_apart same] at is; have := all _ _ is; simp; omega
rests_on Enrolled.kept_promise
/-- Its record written again says what it said. -/
theorem Enrolled.recorded {state after : State} {fields : List (String × Value)} (h : Enrolled world r state.objects) (is : Fields world (r.seen state.objects) r fields) (same : after = { state with objects := state.objects.set r.record (.record "Environment" fields) }) : Goes world r state after := by
  subst same
  exact h.goes .record rfl rfl (by simp) (fun address apart => set_apart apart) ⟨fields, by simp [h.inside .record r.record (by simp [Roll.places])], is⟩
rests_on Enrolled.recorded
end Language.Kernel
