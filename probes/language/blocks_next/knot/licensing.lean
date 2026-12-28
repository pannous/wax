/- A declaration checked and let in: what the kernel asks of it is what the rules ask, and the environment goes on in the world that has it. -/
import declaring
import admitting
import resting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {r : Roll}

/-! ### An environment beside a check -/

theorem Fact.shown {seen objects : List Object} {p : Part} (h : Fact world seen objects r p) : ∀ address ∈ r.places p, ∃ object, objects[address]? = some object ∧ object ≠ .hidden := by
  have spreads : ∀ {κ : Type} [Keyed κ] {kind : String} {keys : List κ} {values : List Value} {m : MapPlaces}, MapOf kind objects keys values m.1 m.2 → ∀ address ∈ spread m, ∃ object, objects[address]? = some object ∧ object ≠ .hidden := by
    rintro κ _ kind keys values m ⟨a, b, c, ⟨slots, _, d⟩, _⟩ address among
    simp only [spread, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl
    · exact ⟨_, a, by nofun⟩
    · exact ⟨_, b, by nofun⟩
    · exact ⟨_, c, by nofun⟩
    · exact ⟨_, d, by nofun⟩
  intro address among
  cases p
  case record => obtain ⟨fields, there, _⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case log => obtain ⟨items, there, _⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case kept => obtain ⟨items, there⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case courses => obtain ⟨items, there⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
  case counts | beside =>
    obtain ⟨one, member, rfl⟩ := List.mem_map.mp among
    exact ⟨_, h.2 one member⟩
  case taken => obtain ⟨_, _, mapped⟩ := h; exact spreads (m := r.taken) mapped _ among
  case called => obtain ⟨_, _, mapped⟩ := h; exact spreads (m := r.called) mapped _ among
  case heldAs => obtain ⟨_, _, mapped⟩ := h; exact spreads (m := r.heldAs) mapped _ among
  case promised => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.promised) mapped _ among
  case ids => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.ids) mapped _ among
  case outer => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.outer) mapped _ among
  case core => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.core) mapped _ among
  case axioms => obtain ⟨_, _, mapped, _⟩ := h; exact spreads (m := r.axioms) mapped _ among
/-- What changes nothing that stood leaves the environment as it is. -/
theorem Enrolled.unchanged {state after : State} (h : Enrolled world r state.objects) (sees : Sees state.objects after.objects) (globals : after.globals = state.globals) (output : after.world = state.world) : Goes world r state after := by
  have same : ∀ p, ∀ address ∈ r.places p, after.objects[address]? = state.objects[address]? := fun p address among => by
    obtain ⟨object, there, shown⟩ := (h.facts p).shown address among
    rw [there]; exact sees there shown
  have seen : Sees (r.seen state.objects) (r.seen after.objects) := by
    intro address object there shown
    have stands := sees (hide_sees there shown) shown
    have unowned : r.own address = false := by
      cases own : r.own address
      · rfl
      · simp only [Roll.seen, hide, List.getElem?_mapIdx, hide_sees there shown, own, Option.map_some, ↓reduceIte, Option.some.injEq] at there; exact absurd there.symm shown
    simp [Roll.seen, hide, List.getElem?_mapIdx, stands, unowned]
  refine ⟨globals, output, seen, h.single, fun p address among => ?_, fun p => (h.facts p).still seen (same p)⟩
  obtain ⟨object, there, shown⟩ := (h.facts p).shown address among
  exact (List.getElem?_eq_some_iff.mp (sees there shown)).1

/-- What checks of all environments share stands beside this one: the rows and the constants kept once. -/
structure Equipped (r : Roll) (shared : List (String × Value)) (objects : List Object) : Prop where
  rows : ∃ rows, shared.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows (r.seen objects) rows
  constants : Constants (r.seen objects) shared
theorem Equipped.after {state after : State} (h : Equipped r state.globals state.objects) (goes : Goes world r state after) : Equipped r after.globals after.objects := by
  rw [goes.globals]; exact ⟨h.rows.imp fun _ is => ⟨is.1, is.2.seen goes.sees⟩, h.constants.seen goes.sees⟩
theorem Enrolled.ready {shared : List (String × Value)} {objects : List Object} (h : Enrolled world r objects) (equipped : Equipped r shared objects) : Ready world r.own (.object r.record) shared objects :=
  ⟨fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; (h.facts p).shown address among, h.tells, equipped.rows, equipped.constants⟩

/-! ### Level parameters named once -/

/-- A variable read does not ask what else the state holds. -/
theorem read_onto {state : State} {globals : List (String × Value)} {objects : List Object} {world : Language.Host.World} {key : String} : (State.mk state.locals globals objects world).read key = state.read key := rfl
/-- What stood before two additions stands after them. -/
theorem later_still {objects more others : List Object} {address : Nat} {object : Object} (there : objects[address]? = some object) : (objects ++ more ++ others)[address]? = some object := kept _ (kept _ there)
/-- The first names of a list. -/
theorem names_taken {names : List String} {address : Nat} {count : Int} (low : 0 ≤ count) (fits : count ≤ names.length) (state : State) (there : state.objects[address]? = some (.list (names.map .text))) :
    Calls exported (key% "take (list<text>, int) -> list<text>") [.object address, .int count] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ Items after.objects ((names.take count.toNat).map .text) value) := by
  have ends (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list (names.map .text))) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (count - 1))])) (post : Post) :
      Calls exported (key% "slice_end (list<text>, Range) -> int") [.object address, .object range] now post ↔ post (.value (.int count)) now := by
    have counts := fun locals post => text_list_count (State.mk locals now.globals now.objects now.world) at_ post
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    have less : count - 1 < (names.length : Int) := by omega
    straight [part_is is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls, List.lookup, less]
  have slices (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list (names.map .text))) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (count - 1))])) :
      Calls exported (key% "slice (list<text>, Range) -> list<text>") [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list ((names.map .text).take count.toNat)] }) := by
    have ends := fun locals post => ends (State.mk locals now.globals now.objects now.world) range at_ is post
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is is, List.lookup, ↓ends, ↓(subtracted _ _).calls, slice_operates at_ low (by simpa using fits)]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(subtracted _ _).calls]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.ends_so (slices _ _ (by exact kept _ there) (by simp)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, by simp only [List.append_assoc]; rfl, _, rfl, by simp [List.map_take]⟩
/-- Past `levels_distinct` no level parameter is named twice. -/
theorem levels_distinct_is {names : List String} {levels : Value} (state : State) (named : Items state.objects (names.map .text) levels) :
    Calls exported (key% "levels_distinct (list<text>) -> ø") [levels] state (Right fun _ after => (∃ more, after = { state with objects := state.objects ++ more }) ∧ names.Nodup) := by
  obtain ⟨address, rfl, there⟩ := named
  have parameter : Gives exported (key% "LEVEL_PARAMETER () -> text") [] (.text "level parameter") := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (text_list_count _ (by exact there) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.each (fun done now => now.read (variable% "levels" ∈ "levels_distinct (list<text>) -> ø") = some (.object address) ∧ now.read (variable% "first·" ∈ "levels_distinct (list<text>) -> ø") = some (.int 1) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    (∃ more, now.objects = state.objects ++ more) ∧ (names.take done).Nodup) names.length (by simp) ?round ⟨by reads, by reads, rfl, rfl, ⟨[], by simp [State.counting, State.write]⟩, by simp⟩ ?finish
  case round =>
    rintro done ⟨locals, _, _, _⟩ within ⟨levels_is, first_is, rfl, rfl, ⟨more, rfl⟩, single⟩
    turning [levels_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward names_taken (names := names) (by omega) (by omega) _ (by exact kept _ there)
    rintro before _ ⟨extra, rfl, before_is⟩
    turning [read_onto, levels_is]
    have named (item : Value) (item_is : 0 < 1 + ((done : Int) + 1) - 1 → (names.map Value.text)[(1 + ((done : Int) + 1) - 1 - 1).toNat]? = some item) : item = .text names[done] := by
      have item_is := item_is (by omega)
      rw [show ((1 + ((done : Int) + 1) - 1) - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at item_is
      exact (Option.some.inj item_is).symm
    onward text_list_item _ _ (by exact later_still there)
    rintro item _ ⟨rfl, _, item_is⟩
    obtain rfl := named _ item_is
    turning []
    refine (text_contained _ _ (by exact before_is) _).mpr ?_
    turning [↓parameter.calls, read_onto, levels_is, first_is, limitOf]
    refine ⟨fun _ => ?_, fun absent => ?_⟩
    · onward text_list_item _ _ (by exact later_still there)
      rintro item _ ⟨rfl, _, item_is⟩
      obtain rfl := named _ item_is
      turning [↓(text_is _).calls, ↓(texts_joined _ _).calls]
      exact (refused_right _ _ _ fun _ _ => False).go (by easily) fun _ _ no => no.elim
    · rw [List.take_succ_eq_append_getElem within]
      refine ⟨⟨more ++ extra, by simp⟩, List.nodup_append.mpr ⟨single, List.pairwise_singleton _ _, ?_⟩⟩
      have absent : ¬ names[done] ∈ names.take done := by rwa [show (1 + ((done : Int) + 1)).toNat - 1 - 1 = done by omega] at absent
      intro a among b is same
      obtain rfl := List.mem_singleton.mp is
      exact absent (same ▸ among)
  case finish =>
    rintro ⟨locals, _, _, _⟩ ⟨levels_is, first_is, rfl, rfl, ⟨more, rfl⟩, single⟩
    turning []
    exact by simpa using single
rests_on levels_distinct_is

/-! ### What a declaration offers -/

/-- A kind of declaration that is checked by itself, what a constant of it computes by, whether it is a law, and the value it gives. -/
inductive Offered (objects : List Object) : Value → Kind → Bool → Option Term → Prop
  | postulate : Offered objects (.case (case% "Axiom") []) .postulate false none
  | definition : Held objects value x → Offered objects (.case (case% "Defined") [x]) (.value value) false (some value)
  | law : Held objects value x → Offered objects (.case (case% "Theorem") [x]) (.value value) true (some value)
  | opaque : Held objects value x → Offered objects (.case (case% "Opaque") [x]) .opaque false (some value)
  | joined : Offered objects (.case (case% "Row") [.text "text.join"]) (.texts .joined) false none
  | compared : Offered objects (.case (case% "Row") [.text "text.equal"]) (.texts .equal) false none
  | row (operation : String) : operation ≠ "text.join" → operation ≠ "text.equal" → Offered objects (.case (case% "Row") [.text operation]) .postulate false none
variable {declared : Declared} {law : Bool} {offered : Option Term} {d : Value}
theorem Offered.seen {objects others : List Object} {kind : Value} {is : Kind} (sees : Sees objects others) (h : Offered objects kind is law offered) : Offered others kind is law offered := by
  cases h with
  | definition held => exact .definition (held.seen sees)
  | law held => exact .law (held.seen sees)
  | «opaque» held => exact .opaque (held.seen sees)
  | row operation one other => exact .row operation one other
  | _ => constructor
theorem Offered.named {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) : ∃ name parts, kind = .case name parts ∧ name ∈ [case% "Axiom", case% "Defined", case% "Theorem", case% "Opaque", case% "Row"] := by
  cases h <;> exact ⟨_, _, rfl, by simp⟩
/-- A law is what is declared by a proof. -/
theorem Offered.lawful {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) : (∃ proof, kind = .case (case% "Theorem") [proof]) ∧ law = true ∨ (∃ name parts, kind = .case name parts ∧ name ≠ case% "Theorem") ∧ law = false := by
  cases h with
  | law => exact .inl ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact .inr ⟨⟨_, _, rfl, by simp⟩, rfl⟩
theorem Offered.kinded {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) : Kinded objects kind is := by
  cases h with
  | definition held => exact .definition held
  | law held => exact .theorem_ held
  | row operation one other => exact .row operation one other
  | _ => constructor
/-- Those that unfold a constant see the value its declaration gives. -/
theorem Offered.direct {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) (good : Term → Prop) (all : ∀ value, offered = some value → good value) : Direct good is := by
  cases h with
  | definition | law => exact .value (all _ rfl)
  | _ => constructor
/-- The value is this declaration, a law or not, with this value given. -/
def Offers (objects : List Object) (declared : Declared) (law : Bool) (offered : Option Term) (d : Value) : Prop := ∃ address name levels type kind, d = .object address ∧
  objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", levels), ("type", type), ("kind", kind)]) ∧ Items objects (declared.levels.map .text) levels ∧ Held objects declared.type type ∧ Offered objects kind declared.kind law offered
theorem Offers.declares {objects : List Object} (h : Offers objects declared law offered d) : Declares objects declared d :=
  let ⟨address, name, levels, type, kind, is, there, names, held, offers⟩ := h; ⟨address, name, levels, type, kind, is, there, names, held, offers.kinded⟩
theorem Offers.seen {objects others : List Object} (sees : Sees objects others) (h : Offers objects declared law offered d) : Offers others declared law offered d :=
  let ⟨address, name, levels, type, kind, is, there, names, held, offers⟩ := h; ⟨address, name, levels, type, kind, is, sees there (by nofun), names.seen sees, held.seen sees, offers.seen sees⟩
theorem Offers.founds {objects : List Object} (h : Offers objects declared law offered d) (id : Int) : Founds world objects id d := by
  obtain ⟨address, name, levels, type, kind, is, there, _, _, offers⟩ := h
  exact ⟨address, _, levels, type, kind, is, there, fun facts same => by subst same; obtain ⟨_, _, one, among⟩ := offers.named; cases one; simp at among⟩
/-- The value is the term a declaration gives, or nothing where it gives none. -/
def Offering (objects : List Object) (offered : Option Term) (value : Value) : Prop := value = .nothing ∧ offered = none ∨ ∃ term address, offered = some term ∧ value = .object address ∧ Held objects term value
theorem Offering.of {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : Offering objects (some term) value := by
  obtain ⟨address, is⟩ := h.address; exact .inr ⟨term, address, rfl, is, h⟩
theorem value_given_is (state : State) (h : Offers state.objects declared law offered d) :
    Calls exported (key% "value_given (Declaration) -> Term?") [d] state (Right fun value after => after = state ∧ Offering state.objects offered value) := by
  obtain ⟨address, name, levels, type, kind, rfl, there, _, _, offers⟩ := h
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  generalize declared.kind = is at offers
  cases offers with
  | definition held => straight [part_is there, List.lookup]; exact .of held
  | law held => straight [part_is there, List.lookup]; exact .of held
  | «opaque» held => straight [part_is there, List.lookup]; exact .of held
  | _ => straight [part_is there, List.lookup]; exact .inl ⟨rfl, rfl⟩
rests_on value_given_is
/-- The values of a list of two of which the last may be missing. -/
theorem both_compact {list address : Nat} {value : Value} (state : State) (there : state.objects[list]? = some (.list [.object address, value])) {rest : List Value} (is : value = .nothing ∧ rest = [] ∨ (∃ address, value = .object address) ∧ rest = [value]) :
    Calls exported (key% "compact (list<Term?>) -> list<Term>") [.object list] state (Right fun given after => given = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list (.object address :: rest)] }) := by
  have there_is (address : Nat) : Gives exported (key% "missing (Term?) -> bool") [.object address] (.truth false) := by word_does []
  have missing : Gives exported (key% "missing (Term?) -> bool") [.nothing] (.truth true) := by word_does []
  have walks (value : Value) : Gives exported (key% "walked (list<Term?>) -> list<Term?>") [value] value := by word_does []
  have counts : ∀ (now : State) (_ : now.objects[list]? = some (.list [.object address, value])) (post : Post), Calls exported (key% "# (list<Term?>) -> int") [.object list] now post ↔ post (.value (.int 2)) now := fun now there post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [count_operates there]
  have items : ∀ (now : State) (_ : now.objects[list]? = some (.list [.object address, value])) (at_ : Nat), at_ < 2 → Calls exported (key% "# (list<Term?>, int) -> Term?") [.object list, .int (at_ + 1)] now (Right fun given after => after = now ∧ given = if at_ = 0 then .object address else value) := fun now there at_ low => by
    have counts := fun locals post => counts (State.mk locals now.globals now.objects now.world) there post
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
    refine ⟨fun low => absurd low (by omega), fun _ => item_right fun value inside is => ⟨rfl, ?_⟩⟩
    rcases at_ with _ | _ | _ <;> simp_all <;> omega
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (counts _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "held·" ∈ "compact (list<Term?>) -> list<Term>") = some (.object list) ∧ now.read (variable% "out" ∈ "compact (list<Term?>) -> list<Term>") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects ++ [.list (if done = 0 then [] else if done = 1 then [.object address] else .object address :: rest)]) 2 (by simp) ?round ⟨by reads, by reads, rfl, rfl, rfl⟩ ?finish⟩
  case round =>
    rintro done ⟨locals, _, _, _⟩ within ⟨held_is, out_is, rfl, rfl, rfl⟩
    turning [held_is, out_is]
    onward items _ (by exact kept _ there) done within
    rintro item _ ⟨rfl, rfl⟩
    rcases done with _ | _ | _
    · turning [↓(there_is _).calls, ↓(inverted _).calls]
      refine there_of out_is ?_
      onward term_list_add _ _ (by exact List.getElem?_concat_length)
      rintro _ _ rfl
      turning [State.listed, read_onto]
      exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
    · rcases is with ⟨rfl, rfl⟩ | ⟨⟨second, rfl⟩, rfl⟩
      · turning [↓missing.calls, ↓(inverted _).calls]
        exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
      · turning [↓(there_is _).calls, ↓(inverted _).calls]
        refine there_of out_is ?_
        onward term_list_add _ _ (by exact List.getElem?_concat_length)
        rintro _ _ rfl
        turning [State.listed, read_onto]
        exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
    · omega
  case finish =>
    rintro ⟨locals, _, _, _⟩ ⟨held_is, out_is, rfl, rfl, rfl⟩
    turning []
    exact there_of out_is rfl
rests_on both_compact

/-! ### A good declaration becomes part of the environment -/

theorem certified_is (depth : Nat) (core : Bool) (state : State) (h : Enrolled world r state.objects) (offers : Offers (r.seen state.objects) declared law offered d) :
    Calls (checking depth) (key% "certified (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] state (Right fun value after => ∃ id : Int, value = .int id ∧ id ≠ 0 ∧ world.Free id declared ∧ Goes (world.with id declared) r state after) := by
  refine Calls.right (function := function% "certified (Environment, Declaration, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward (added_is (block := none) depth core (State.mk _ _ _ _) (by exact h) (by exact offers.declares) (by exact fun id => offers.founds id)).keeps
  rintro _ ⟨locals, globals, objects, output⟩ ⟨⟨id, rfl, nonzero, -, free, goes⟩, rfl⟩
  have offers := (offers.seen goes.sees).seen hide_sees
  have again := offers
  obtain ⟨address, name, levels, type, kind, rfl, d_there, _, held, offered_is⟩ := again
  have gives := fun locals => value_given_is (State.mk locals globals objects output) (by exact offers)
  straight [part_is d_there, List.lookup]
  onward gives _
  rintro value _ ⟨rfl, given⟩
  obtain ⟨at_, rfl⟩ := held.address
  straight []
  obtain ⟨rest, is, each⟩ : ∃ rest : List Value, (value = .nothing ∧ rest = [] ∨ (∃ address, value = .object address) ∧ rest = [value]) ∧ ∀ item ∈ rest, ∃ term, Held objects term item := by
    rcases given with ⟨rfl, _⟩ | ⟨term, a, _, rfl, given⟩
    · exact ⟨[], .inl ⟨rfl, rfl⟩, by simp⟩
    · exact ⟨[.object a], .inr ⟨⟨a, rfl⟩, rfl⟩, fun item among => ⟨term, by obtain rfl := List.mem_singleton.mp among; exact given⟩⟩
  onward both_compact (address := at_) (value := value) (State.mk _ _ _ _) (by exact List.getElem?_concat_length) is
  rintro _ _ ⟨rfl, rfl⟩
  have grown := goes.enrolled.grows (state := State.mk [] globals objects output) [.list [.object at_, value], .list (.object at_ :: rest)] rfl
  have rests := fun own locals => rests_on_is depth own (id := id) (terms := objects.length + 1) (given := .object at_ :: rest) (State.mk locals globals (objects ++ [.list [.object at_, value]] ++ [.list (.object at_ :: rest)]) output) (by rw [List.append_assoc]; exact grown.enrolled) (by simp) fun item among => by
    rcases List.mem_cons.mp among with rfl | among
    · exact ⟨_, (held.later _).later _⟩
    · obtain ⟨term, is⟩ := each _ among; exact ⟨term, (is.later _).later _⟩
  have d_last := kept [.list (.object at_ :: rest)] (kept [.list [.object at_, value]] d_there)
  generalize declared.kind = computing at offered_is
  cases offered_is <;>
  · straight [part_is d_last, List.lookup]
    ending rests _ _
    rintro _ _ ⟨rfl, is⟩
    rw [List.append_assoc] at is
    exact ⟨id, rfl, nonzero, free, is.globals.trans goes.globals, is.output.trans goes.output, Sees.then goes.sees (Sees.then grown.sees is.sees), is.enrolled⟩
rests_on certified_is

/-! ### The rule that lets a declaration in -/

/-- The value of a declaration with its judgement, or neither. -/
def OfferJudged (world : World) (types : List Term) (objects : List Object) (offered : Option Term) (value : Value) : Prop :=
  value = .nothing ∧ offered = none ∨ ∃ term address, offered = some term ∧ value = .object address ∧ Judgement world term types objects value
theorem declaration_rule_comes (whole : world.Whole) (depth : Nat) {types : List Term} {s : Site} {state : State} {t v : Value} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (offers : Offers (s.seen state.objects) declared law offered d)
    (first : Judgement world declared.type types (s.seen state.objects) t) (second : OfferJudged world types (s.seen state.objects) offered v) :
    Calls (checking depth) (key% "declaration_rule (Checker, Declaration, Checked, Checked?) -> ø") [.object s.checker, d, t, v] state (Comes world types s state fun types' _ _ => Licensed world (typedBy types') declared.type law offered) := by
  obtain ⟨sort, one, x1, y1, rfl, there1, hx1, hy1, typed1, fits1, fits_sort⟩ := first.parts
  obtain ⟨address, name, levels, type, kind, rfl, d_there, names, held, offers⟩ := offers
  have there_is (address : Nat) : Gives exported (key% "missing (Checked?) -> bool") [.object address] (.truth false) := by word_does []
  have missing : Gives exported (key% "missing (Checked?) -> bool") [.nothing] (.truth true) := by word_does []
  have whole_is (address : Nat) : Gives exported (key% "! (Checked?) -> Checked") [.object address] (.object address) := by word_does [↓(there_is _).calls]
  refine Calls.right (function := function% "declaration_rule (Checker, Declaration, Checked, Checked?) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there1 (by nofun)), List.lookup]
  onward (kernel whole depth).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy1) fits_sort
  rintro z _ ⟨types1, objects1, rfl, since1, sorted, held1, computes⟩
  straight []
  onward sort_level_is depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact held1)
  rintro _ _ ⟨rfl, level, rfl, rfl⟩
  obtain ⟨simple, simpler, same⟩ := simplified_is level
  have d_now := hide_sees (since1.sees d_there (by nofun)) (by nofun)
  have licensed : ∀ (law_ : law = true → level.Same .zero) {types' objects'} (since : Since world types s state.objects types' objects'), Later (typedBy types1) (typedBy types') → (∀ value, offered = some value → ∃ given, Typed world (typedBy types') value given ∧ Equal world (typedBy types') given declared.type) → Licensed world (typedBy types') declared.type law offered :=
    fun law_ _ _ since later valued => ⟨⟨sort, level, since.typed typed1, computes.1.later later, law_⟩, valued⟩
  rcases offers.lawful with ⟨⟨proof, rfl⟩, rfl⟩ | ⟨⟨name, parts, rfl, other⟩, rfl⟩
  case' inl =>
    straight [part_is d_now, List.lookup, ↓(inverted _).calls, ↓simpler.calls, ↓(is_zero_is _).calls]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun zero => ?_⟩
    have law_ : true = true → level.Same .zero := fun _ given => (same given).symm.trans ((Level.zero_is simple).mp zero given)
  case' inr =>
    straight [part_is d_now, List.lookup, other]
    have law_ : false = true → level.Same .zero := nofun
  all_goals
    rcases second with ⟨rfl, rfl⟩ | ⟨term, a, rfl, rfl, judged⟩
    · straight [↓missing.calls, ↓(inverted _).calls]
      exact ⟨types1, since1, licensed law_ since1 (fun is => is) nofun⟩
    · obtain ⟨given, two, x2, y2, same2, there2, hx2, hy2, typed2, fits2, fits_given⟩ := (judged.since since1).parts
      cases same2
      straight [↓(there_is _).calls, ↓(inverted _).calls, ↓(whole_is _).calls, part_is (hide_sees there2 (by nofun)), part_is d_now, List.lookup]
      onward (kernel whole depth).equal (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hy2) (by exact held.seen since1.sees) fits_given (since1.fits fits1)
      rintro _ _ ⟨types2, objects2, rfl, since2, alike, rfl, means⟩
      cases alike
      · straight [↓(inverted _).calls]
        exact ⟨refused_never (by rfl), by easily⟩
      · straight [↓(inverted _).calls]
        obtain ⟨⟨more, rfl⟩, _⟩ := id since2
        exact ⟨_, since1.then since2, licensed law_ (since1.then since2) (typedBy_later _ _) fun _ is => by cases is; exact ⟨given, since2.typed typed2, means rfl⟩⟩
rests_on declaration_rule_comes

/-! ### A declaration checked and let in -/

/-- Let in under an id: it is the declaration's own or that of its promise, the environment goes on in the world that has it, a world as settled as before, and the rules license it, no variable supposed. -/
def LetIn (world : World) (r : Roll) (id : Int) (declared : Declared) (law : Bool) (offered : Option Term) (state after : State) : Prop :=
  world.Free id declared ∧ Licensed world .none declared.type law offered ∧ (world.with id declared).Settled ∧ Goes (world.with id declared) r state after
/-- A whole term without free variables is whole where nothing is supposed. -/
theorem Fit.bare {types : List Term} {term : Term} : ∀ {depth}, Fit world types depth term → term.holdsFree = false → Fit world [] depth term := by
  induction term with
  | free => exact fun _ none => by simp [Term.holdsFree] at none
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ h none; simp only [Term.holdsFree, Bool.or_eq_false_iff] at none; exact ⟨ih h.1 none.1, jh h.2 none.2⟩
  | letIn _ _ _ ih jh kh => intro _ h none; simp only [Term.holdsFree, Bool.or_eq_false_iff] at none; exact ⟨ih h.1 none.1.1, jh h.2.1 none.1.2, kh h.2.2 none.2⟩
  | projection _ _ _ ih => exact fun h none => ⟨h.1, ih h.2 none⟩
  | _ => exact fun h _ => h
theorem declared_comes (settled : world.Settled) (depth : Nat) (core : Bool) (state : State) (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d) :
    Calls (checking depth) (key% "declared (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] state (Right fun value after => ∃ id : Int, value = .int id ∧ LetIn world r id declared law offered state after) := by
  have offers' := offers
  obtain ⟨address, name, levels, type, kind, rfl, d_there, names, held, offered_is⟩ := offers
  have d_there := hide_sees d_there (by nofun)
  have names := names.seen hide_sees
  have held := held.seen hide_sees
  have there_is (address : Nat) : Gives exported (key% "missing (Term?) -> bool") [.object address] (.truth false) := by word_does []
  have missing : Gives exported (key% "missing (Term?) -> bool") [.nothing] (.truth true) := by word_does []
  have whole_is (address : Nat) : Gives exported (key% "! (Term?) -> Term") [.object address] (.object address) := by word_does [↓(there_is _).calls]
  refine Calls.right (function := function% "declared (Environment, Declaration, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is d_there, List.lookup]
  onward levels_distinct_is (State.mk _ _ _ _) (by exact names)
  rintro _ _ ⟨⟨more, rfl⟩, distinct⟩
  have goes := h.grows (after := State.mk state.locals state.globals (state.objects ++ more) state.world) more rfl
  have equipped := equipped.after goes
  have offers := offers'.seen goes.sees
  have d_there := kept more d_there
  have held := held.later more
  straight [part_is d_there, List.lookup]
  onward closed_is name (State.mk _ _ _ _) (by exact held)
  rintro _ _ ⟨rfl, bound, closed⟩
  straight []
  onward value_given_is (State.mk _ _ _ _) (by exact offers.seen hide_sees)
  rintro value _ ⟨rfl, given⟩
  have enrolled := goes.enrolled
  obtain ⟨fields, there, is⟩ := enrolled.facts .record
  obtain ⟨key, strict_is, ending, answers⟩ := is.strict
  have asks := fun value now post => (ends_as_before (depth := depth) (values := [value]) (held := []) ending).trans ((answers value).calls now post)
  have whole := settled.whole
  rcases given with ⟨rfl, absent⟩ | ⟨term, a, present, rfl, value_held⟩
  case' inl =>
    straight [↓missing.calls, ↓(inverted _).calls, part_is there, strict_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, (asks _ _ _).mpr ?_⟩
    straight [↓(inverted _).calls]
  case' inr =>
    straight [↓(there_is _).calls, ↓(whole_is _).calls, ↓(inverted _).calls, part_is d_there, List.lookup]
    onward closed_is name (State.mk _ _ _ _) (by exact value_held)
    rintro _ _ ⟨rfl, value_bound, value_closed⟩
    straight [part_is there, strict_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, (asks _ _ _).mpr ?_⟩
    straight [↓(inverted _).calls]
  all_goals
    straight [part_is d_there, List.lookup]
    onward checker_comes (world := world) (state := State.mk _ _ _ _) (by exact (enrolled.ready equipped).plain) (by rw [hide_none]; exact names.seen (Sees.more more))
    rintro _ _ ⟨s, more', rfl, environment_is, shared_is, rfl, stands, sees, -⟩
    rw [hide_none] at sees
    have shares := shared_is.symm
    have d_sees := sees d_there (by nofun)
    straight [part_is (hide_sees d_sees (by nofun)), List.lookup]
    onward judgements whole depth (state := State.mk _ _ _ _) (by exact stands) (by exact shares) (by exact held.seen sees) (closed_known closed)
    rintro t _ ⟨types1, objects1, rfl, since1, first⟩
  case' inl.refine_2.refine_2 =>
    straight [↓missing.calls]
    have second : OfferJudged world types1 (s.seen objects1) offered .nothing := .inl ⟨rfl, absent⟩
    have since2 := Since.here since1.stands
    have goods : ∀ value, offered = some value → Fit world [] 0 value ∧ value.Founded world := fun _ is => by rw [absent] at is; cases is
  case' inr.refine_2.refine_2 =>
    straight [↓(there_is _).calls, ↓(whole_is _).calls]
    onward judgements whole depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact (value_held.seen sees).seen since1.sees) (Term.Known.later (closed_known value_closed) since1)
    rintro v _ ⟨types2, objects2, rfl, since2, judged⟩
    obtain ⟨_, v_at, _, _, rfl, _, _, _, typed, fits, _⟩ := id judged.parts
    have second : OfferJudged world types2 (s.seen objects2) offered (.object v_at) := .inr ⟨term, v_at, present, rfl, judged⟩
    have goods : ∀ value, offered = some value → Fit world [] 0 value ∧ value.Founded world := fun _ is => by rw [present] at is; cases is; exact ⟨fits.bare value_closed, typed.founded⟩
  all_goals
    straight []
    have so_far := since1.then since2
    onward declaration_rule_comes whole depth (state := State.mk _ _ _ _) (by exact so_far.stands) (by exact shares) (by exact ((offers.seen hide_sees).seen sees).seen so_far.sees) (by exact first.since since2) (by exact second)
    rintro _ _ ⟨types3, objects3, rfl, since3, licensed⟩
    straight []
    have went := goes.enrolled.unchanged (after := State.mk state.locals state.globals objects3 state.world) (Sees.then sees (Sees.then (so_far.then since3).sees hide_sees)) rfl rfl
    ending certified_is depth core (State.mk _ _ _ _) (by exact went.enrolled) (by exact offers.seen went.sees)
    rintro _ _ ⟨id, rfl, nonzero, free, last⟩
    obtain ⟨_, _, _, _, _, _, _, _, typed, fits, _⟩ := first.parts
    have all := (goes.then went).then ⟨last.globals, last.output, last.sees, last.enrolled⟩
    exact ⟨id, rfl, free, licensed.unsupposed whole.no_variables (fits.bare closed).names_none (fun value is => (goods value is).1.names_none), settled.with nonzero free (fits.bare closed) typed.founded (offered_is.direct _ goods), all.globals, all.output, all.sees, all.enrolled⟩
rests_on declared_comes
/-- A run of `declared` that ends lets in a declaration the rules license. -/
theorem declared_right (settled : world.Settled) (core : Bool) {state after : State} {value : Value} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d)
    (runs : Runs exported state (key% "declared (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] after (.value value)) : ∃ id : Int, value = .int id ∧ LetIn world r id declared law offered state after ∧ Equipped r after.globals after.objects := by
  have is := Calls.finished (fun depth => declared_comes settled depth core state h equipped offers) runs
  obtain ⟨id, given, let_in⟩ := is
  obtain ⟨free, licensed, settled, goes⟩ := _root_.id let_in
  exact ⟨id, given, let_in, equipped.after goes⟩
rests_on declared_right

/-! ### A declaration promised -/

/-- A map whose keys are ids, one more of them put in. -/
theorem promised_put {objects objects' : List Object} {keys keys' : List Int} {values values' : List Value} {id : Int} {declared : Declared} (known : world.declared id = some declared) (assumed : declared.kind = .postulate)
    (blockless : world.block id = none) (waits : r.waits = true) (all : ∀ other ∈ keys, r.Waits world other) (is : MapOf "map<int, bool>" objects' keys' values' r.promised.1 r.promised.2) (entered : Entered keys values id value keys' values') :
    Fact world (r.seen objects) objects' r .promised := by
  refine ⟨keys', values', is, fun other among => ?_⟩
  obtain ⟨place, within, at_⟩ := List.mem_iff_getElem.mp among
  rcases entered place _ _ (List.getElem?_eq_getElem within) (List.getElem?_eq_getElem (by rw [← is.2.2.2.2.2.2.2]; exact within)) with ⟨old, _⟩ | ⟨new, _⟩
  · exact at_ ▸ all _ (List.mem_of_getElem? old)
  · rw [← at_, new]; exact ⟨⟨declared, known, assumed, blockless⟩, waits⟩
/-- A run of `promise` that ends lets in the axiom it is given, and marks no other declaration as promised. -/
theorem promise_comes (waits : r.waits = true) (settled : world.Settled) (depth : Nat) (core named : Bool) (state : State) (assumed : declared.kind = .postulate) (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d) :
    Calls (checking depth) (key% "promise (Environment, Declaration, bool, bool) -> ø") [.object r.record, d, .truth core, .truth named] state (Right fun _ after => ∃ id : Int, LetIn world r id declared law offered state after) := by
  refine Calls.right (function := function% "promise (Environment, Declaration, bool, bool) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward (declared_comes settled depth core (State.mk _ _ _ _) (by exact h) (by exact equipped) (by exact offers)).keeps
  rintro _ ⟨locals, globals, objects, output⟩ ⟨⟨id, rfl, free, licensed, after_settled, goes⟩, rfl⟩
  have known : (world.with id declared).declared id = some declared := World.with_here
  obtain ⟨_, there, is⟩ := goes.enrolled.facts .record
  have part := part_is there
  obtain ⟨keys, values, promised, all⟩ := goes.enrolled.facts .promised
  straight [part, is.promised]
  onward (truths_set depth (.truth true) id _ (by exact promised)).keeps
  rintro _ ⟨_, globals2, objects2, output2⟩ ⟨⟨elsewhere, keys', values', promised', entered⟩, rfl⟩
  have marked := goes.enrolled.goes (after := ⟨state.locals, globals2, objects2, output2⟩) .promised elsewhere.globals elsewhere.world elsewhere.count (fun address outside => elsewhere.same _ fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among)) (promised_put known assumed free.2 waits all promised' entered)
  have so_far := goes.then marked
  cases named
  · straight []
    exact ⟨id, free, licensed, after_settled, so_far.globals, so_far.output, so_far.sees, so_far.enrolled⟩
  · obtain ⟨_, there, is⟩ := so_far.enrolled.facts .record
    have part := part_is there
    obtain ⟨keys, values, called⟩ := so_far.enrolled.facts .called
    straight [part, is.called]
    onward truths_set depth (.truth true) id _ (by exact called)
    rintro _ after ⟨elsewhere, keys', values', called', -⟩
    straight []
    have last := so_far.then (so_far.enrolled.goes (after := after) .called elsewhere.globals elsewhere.world elsewhere.count (fun address outside => elsewhere.same _ fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among)) ⟨keys', values', called'⟩)
    exact ⟨id, free, licensed, after_settled, last.globals, last.output, last.sees, last.enrolled⟩
rests_on promise_comes
/-- A run of `promise` that ends lets in an axiom the rules license, and marks only that one as promised. -/
theorem promise_right (waits : r.waits = true) (settled : world.Settled) (core named : Bool) {state after : State} {value : Value} (assumed : declared.kind = .postulate) (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d)
    (runs : Runs exported state (key% "promise (Environment, Declaration, bool, bool) -> ø") [.object r.record, d, .truth core, .truth named] after (.value value)) : ∃ id : Int, LetIn world r id declared law offered state after ∧ Equipped r after.globals after.objects := by
  obtain ⟨id, let_in⟩ := Calls.finished (fun depth => promise_comes waits settled depth core named state assumed h equipped offers) runs
  obtain ⟨free, licensed, settled, goes⟩ := _root_.id let_in
  exact ⟨id, let_in, equipped.after goes⟩
rests_on promise_right
end Language.Kernel
