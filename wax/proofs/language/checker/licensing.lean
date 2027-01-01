/- A declaration checked and let in: what the kernel asks of it is what the rules ask, and the environment goes on in the world that has it. -/
import declaring
import admitting
import noting
import row_types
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
  case bridges => obtain ⟨items, there⟩ := h; simp only [Roll.places, List.mem_singleton] at among; subst among; exact ⟨_, there, by nofun⟩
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
  case axioms => obtain ⟨_, ⟨_, _, mapped, _⟩, _⟩ := h; exact spreads (m := r.axioms) mapped _ among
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
theorem Equipped.seen {state after : State} (h : Equipped r state.globals state.objects) (globals : after.globals = state.globals) (sees : Sees (r.seen state.objects) (r.seen after.objects)) : Equipped r after.globals after.objects := by
  rw [globals]; exact ⟨h.rows.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.constants.seen sees⟩
theorem Equipped.after {state after : State} (h : Equipped r state.globals state.objects) (goes : Goes world r state after) : Equipped r after.globals after.objects := by
  rw [goes.globals]; exact ⟨h.rows.imp fun _ is => ⟨is.1, is.2.seen goes.sees⟩, h.constants.seen goes.sees⟩
/-- Whatever is known of the lists and awaited. -/
theorem Equipped.keeping {keeps : Rests → Prop} {waits : Int → Prop} {shared : List (String × Value)} {objects : List Object} (h : Equipped r shared objects) : Equipped { r with waits, keeps } shared objects := ⟨h.rows, h.constants⟩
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
      Calls exported (key% "excerpt (list<text>, Range) -> list<text>") [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list ((names.map .text).take count.toNat)] }) := by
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
/-- A declaration computes as an operation on texts where it is written as that row. -/
theorem Offered.rows {objects : List Object} {kind : Value} {is : Kind} (h : Offered objects kind is law offered) :
    (∃ operation, kind = .case (case% "Row") [.text operation] ∧ ((operation = "text.join" ∧ is = .texts .joined) ∨ (operation = "text.equal" ∧ is = .texts .equal) ∨ operation ≠ "text.join" ∧ operation ≠ "text.equal" ∧ ∀ of, is ≠ .texts of)) ∨
      (∃ name parts, kind = .case name parts ∧ name ≠ case% "Row") ∧ ∀ of, is ≠ .texts of := by
  cases h with
  | joined => exact .inl ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  | compared => exact .inl ⟨_, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  | row operation one other => exact .inl ⟨_, rfl, .inr (.inr ⟨one, other, nofun⟩)⟩
  | _ => exact .inr ⟨⟨_, _, rfl, by simp⟩, nofun⟩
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
theorem Offers.founds {objects : List Object} (h : Offers objects declared law offered d) (id : Int) (bare : world.block id = none) : Founds world objects id d := by
  obtain ⟨address, name, levels, type, kind, is, there, _, _, offers⟩ := h
  exact ⟨address, _, levels, type, kind, is, there, fun facts same => by subst same; obtain ⟨_, _, one, among⟩ := offers.named; cases one; simp at among, fun _ => bare⟩
/-- The value is the term a declaration gives, or nothing where it gives none. -/
def Offering (objects : List Object) (offered : Option Term) (value : Value) : Prop := value = .nothing ∧ offered = none ∨ ∃ term address, offered = some term ∧ value = .object address ∧ Held objects term value
theorem Offering.of {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : Offering objects (some term) value := by
  obtain ⟨address, is⟩ := h.address; exact .inr ⟨term, address, rfl, is, h⟩
theorem value_given_told {seen : List Object} (state : State) (sees : Sees seen state.objects) (h : Offers seen declared law offered d) :
    Calls exported (key% "value_given (Declaration) -> Term?") [d] state (Right fun value after => after = state ∧ Offering seen offered value) := by
  obtain ⟨address, name, levels, type, kind, rfl, there, _, _, offers⟩ := h
  have there := sees there (by nofun)
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  generalize declared.kind = is at offers
  cases offers with
  | definition held => straight [part_is there, List.lookup]; exact .of held
  | law held => straight [part_is there, List.lookup]; exact .of held
  | «opaque» held => straight [part_is there, List.lookup]; exact .of held
  | _ => straight [part_is there, List.lookup]; exact .inl ⟨rfl, rfl⟩
theorem value_given_is (state : State) (h : Offers state.objects declared law offered d) :
    Calls exported (key% "value_given (Declaration) -> Term?") [d] state (Right fun value after => after = state ∧ Offering state.objects offered value) := value_given_told state (fun there _ => there) h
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
/-- The id of a list of one that may be missing. -/
theorem one_compact {list : Nat} {value : Value} {ids : List Int} (state : State) (there : state.objects[list]? = some (.list [value])) (is : value = .nothing ∧ ids = [] ∨ ∃ id, value = .int id ∧ ids = [id]) :
    Calls exported (key% "compact (list<int?>) -> list<int>") [.object list] state (Right fun given after => given = .object state.objects.length ∧ after = { state with objects := state.objects ++ [.list (ids.map .int)] }) := by
  have there_is (id : Int) : Gives exported (key% "missing (int?) -> bool") [.int id] (.truth false) := by word_does []
  have missing : Gives exported (key% "missing (int?) -> bool") [.nothing] (.truth true) := by word_does []
  have walks (value : Value) : Gives exported (key% "walked (list<int?>) -> list<int?>") [value] value := by word_does []
  have counts : ∀ (now : State) (_ : now.objects[list]? = some (.list [value])) (post : Post), Calls exported (key% "# (list<int?>) -> int") [.object list] now post ↔ post (.value (.int 1)) now := fun now there post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [count_operates there]
  have items : ∀ (now : State) (_ : now.objects[list]? = some (.list [value])) (at_ : Nat), at_ < 1 → Calls exported (key% "# (list<int?>, int) -> int?") [.object list, .int (at_ + 1)] now (Right fun given after => after = now ∧ given = value) := fun now there at_ low => by
    have counts := fun locals post => counts (State.mk locals now.globals now.objects now.world) there post
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
    refine ⟨fun low => absurd low (by omega), fun _ => item_right fun value inside is => ⟨rfl, ?_⟩⟩
    obtain rfl : at_ = 0 := by omega
    simp_all
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (counts _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "held·" ∈ "compact (list<int?>) -> list<int>") = some (.object list) ∧ now.read (variable% "out" ∈ "compact (list<int?>) -> list<int>") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects ++ [.list (if done = 0 then [] else ids.map .int)]) 1 (by simp) ?round ⟨by reads, by reads, rfl, rfl, rfl⟩ ?finish⟩
  case round =>
    rintro done ⟨locals, _, _, _⟩ within ⟨held_is, out_is, rfl, rfl, rfl⟩
    turning [held_is, out_is]
    onward items _ (by exact kept _ there) done within
    rintro item _ ⟨rfl, rfl⟩
    obtain rfl : done = 0 := by omega
    rcases is with ⟨rfl, rfl⟩ | ⟨id, rfl, rfl⟩
    · turning [↓missing.calls, ↓(inverted _).calls]
      exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
    · turning [↓(there_is _).calls, ↓(inverted _).calls]
      refine there_of out_is ?_
      onward int_list_add _ _ (by exact List.getElem?_concat_length)
      rintro _ _ rfl
      turning [State.listed, read_onto]
      exact ⟨⟨held_is, out_is⟩, by simp [limitOf]⟩
  case finish =>
    rintro ⟨locals, _, _, _⟩ ⟨held_is, out_is, rfl, rfl, rfl⟩
    turning []
    exact there_of out_is rfl
rests_on one_compact

/-! ### A good declaration becomes part of the environment -/

/-- The declaration is written as an axiom. -/
def Axiomatic (objects : List Object) (d : Value) : Prop := ∃ address fields, d = .object address ∧ objects[address]? = some (.record "Declaration" fields) ∧ fields.lookup "kind" = some (.case (case% "Axiom") [])
/-- The lists once this id's declaration, which names what these terms name, is noted: one that keeps a promise does not rest on what was promised. The id waits for no declaration. -/
abbrev Roll.rested (r : Roll) (world : World) (id : Int) (terms : List Term) (own : Prop) : Roll :=
  { r with waits := fun other => r.waits other ∧ other ≠ id, keeps := fun now => ∃ (kept : Rests) (wide : Bool), r.keeps kept ∧ (wide = true ↔ own) ∧ (world.declared id ≠ none → r.waits id ∧ ∀ used, Uses terms used → ¬ kept.Finds used id) ∧ kept.Noted id ⟨Uses terms, wide = true⟩ now }
/-- The name a declaration has now it had before. -/
theorem Bears.before {before now : List Object} {name : String} (offers : Offers before declared law offered d) (sees : Sees before now) (is : Bears now d name) : Bears before d name := by
  obtain ⟨_, _, _, _, _, rfl, there, -⟩ := offers
  obtain ⟨_, _, same, there', is⟩ := is
  cases same
  rw [sees there (by nofun)] at there'; cases there'
  exact ⟨_, _, rfl, there, is⟩
theorem certified_is (depth : Nat) (core : Bool) (state : State) (h : Enrolled world r state.objects) (offers : Offers (r.seen state.objects) declared law offered d) (unmet : ∀ name, Bears (r.seen state.objects) d name → ∀ id, world.declared id = none → r.means name id) :
    Calls (checking depth) (key% "certified (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] state (Right fun value after => ∃ id : Int, value = .int id ∧ id ≠ 0 ∧ world.Free id declared ∧
      Goes (world.with id declared) (r.rested world id (declared.type :: offered.toList) (Axiomatic (r.seen state.objects) d ∨ r.Fails after.objects id)) state after) := by
  obtain ⟨kept_, known_, h⟩ := h.exactly
  refine Calls.right (function := function% "certified (Environment, Declaration, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  have again := offers
  obtain ⟨address, name, levels, type, kind, rfl, d_there, _, held, -⟩ := again
  have d_seen := d_there
  have d_there := hide_sees d_there (by nofun)
  have gives := fun locals => value_given_told (seen := r.seen state.objects) (State.mk locals state.globals state.objects state.world) hide_sees offers
  straight [part_is d_there, List.lookup]
  onward gives _
  rintro value _ ⟨rfl, given⟩
  obtain ⟨at_, rfl⟩ := held.address
  straight []
  obtain ⟨rest, is, each, back⟩ : ∃ rest : List Value, (value = .nothing ∧ rest = [] ∨ (∃ address, value = .object address) ∧ rest = [value]) ∧ (∀ item ∈ rest, ∃ term ∈ offered.toList, Held (r.seen state.objects) term item) ∧ ∀ term ∈ offered.toList, ∃ item ∈ rest, Held (r.seen state.objects) term item := by
    rcases given with ⟨rfl, rfl⟩ | ⟨term, a, rfl, rfl, given⟩
    · exact ⟨[], .inl ⟨rfl, rfl⟩, by simp, by simp⟩
    · exact ⟨[.object a], .inr ⟨⟨a, rfl⟩, rfl⟩, by simpa using given, by simpa using given⟩
  onward (both_compact (address := at_) (value := value) (State.mk _ _ _ _) (by exact List.getElem?_concat_length) is).keeps
  rintro _ ⟨_, _, _, _⟩ ⟨⟨rfl, same⟩, rfl⟩
  cases same
  have parts_there : (state.objects ++ [Object.list [Value.object at_, value]] ++ [Object.list (Value.object at_ :: rest)])[state.objects.length + 1]? = some (.list (.object at_ :: rest)) := by simp
  have grown := h.grows (after := State.mk state.locals state.globals (state.objects ++ ([Object.list [Value.object at_, value]] ++ [Object.list (Value.object at_ :: rest)])) state.world) _ rfl
  rw [← List.append_assoc] at grown
  have telling : Conveys (r.seen (state.objects ++ [Object.list [Value.object at_, value]] ++ [Object.list (Value.object at_ :: rest)])) (declared.type :: offered.toList) (.object at_ :: rest) := by
    refine ⟨fun item among => ?_, fun term among => ?_⟩
    · rcases List.mem_cons.mp among with rfl | among
      · exact ⟨_, List.mem_cons_self, held.seen grown.sees⟩
      · obtain ⟨term, inside, is⟩ := each _ among; exact ⟨term, List.mem_cons_of_mem _ inside, is.seen grown.sees⟩
    · rcases List.mem_cons.mp among with rfl | among
      · exact ⟨_, List.mem_cons_self, held.seen grown.sees⟩
      · obtain ⟨item, inside, is⟩ := back _ among; exact ⟨item, List.mem_cons_of_mem _ inside, is.seen grown.sees⟩
  have parts_seen : (r.seen (state.objects ++ [Object.list [Value.object at_, value]] ++ [Object.list (Value.object at_ :: rest)]))[state.objects.length + 1]? = some (.list (.object at_ :: rest)) := shown_at parts_there (by
    refine Bool.eq_false_iff.mpr fun is => ?_
    obtain ⟨p, among⟩ := Roll.own_is.mp is
    have := h.inside p _ among
    omega)
  clear parts_there
  revert parts_seen telling grown
  generalize state.objects ++ [Object.list [Value.object at_, value]] ++ [Object.list (Value.object at_ :: rest)] = objects
  intro grown telling parts_seen
  have offers1 := offers.seen grown.sees
  have d_there : (r.seen objects)[address]? = _ := grown.sees d_seen (by nofun)
  have d_part := part_is (hide_sees d_there (by nofun))
  cases core
  case' false =>
    straight [↓(inverted _).calls, d_part, List.lookup]
    onward (promise_told (r := r) depth name (State.mk _ _ _ _) (by exact grown.enrolled.known fun _ is => is ▸ known_)).keeps
    rintro found ⟨_, _, _, _⟩ ⟨⟨same, told⟩, rfl⟩
    cases same
    obtain ⟨ids, is, known⟩ : ∃ ids : List Int, (found = .nothing ∧ ids = [] ∨ ∃ id, found = .int id ∧ ids = [id]) ∧ ∀ id, r.Promised objects name id → id ∈ ids := by
      rcases told with ⟨rfl, none⟩ | ⟨id, _, rfl, _, _, _, _, _, promised⟩
      · exact ⟨[], .inl ⟨rfl, rfl⟩, fun id is => absurd is (none id)⟩
      · exact ⟨[id], .inr ⟨id, rfl, rfl⟩, fun other is => by simp [is.one promised]⟩
    straight []
    onward (one_compact (State.mk _ _ _ _) (by exact List.getElem?_concat_length) is).keeps
    rintro _ ⟨_, _, _, _⟩ ⟨⟨rfl, same⟩, rfl⟩
    cases same
    have d_there2 : (objects ++ [.list [found]] ++ [.list (ids.map .int)])[address]? = _ := kept _ (kept _ (hide_sees d_there (by nofun)))
    straight [part_is d_there2, List.lookup]
    have ready := grown.enrolled.grows (after := State.mk state.locals state.globals (objects ++ ([.list [found]] ++ [.list (ids.map .int)])) state.world) _ rfl
    rw [← List.append_assoc] at ready
    onward (apart_from_is depth (.text name) (State.mk _ _ _ _) (by exact ready.enrolled) (show (objects ++ [.list [found]] ++ [.list (ids.map .int)])[objects.length + 1]? = some (.list (ids.map .int)) by simp) (by exact kept _ (kept _ (hide_sees parts_seen (by nofun)))) (by exact ((telling.seen hide_sees).later _).later _)).keeps
    rintro _ ⟨_, _, _, _⟩ ⟨⟨more, same, apart⟩, rfl⟩
    cases same
    obtain ⟨objects2, objects_are⟩ : ∃ objects2, objects2 = objects ++ [.list [found]] ++ [.list (ids.map .int)] ++ more := ⟨_, rfl⟩
    have went : Goes world (r.exactly kept_) state (State.mk state.locals state.globals objects2 state.world) := grown.then (grown.enrolled.grows (after := State.mk state.locals state.globals objects2 state.world) ([.list [found]] ++ [.list (ids.map .int)] ++ more) (by simp [objects_are]))
    have far : ∀ id, false = false → r.Promised objects2 name id → ∀ used, Uses (declared.type :: offered.toList) used → ¬ kept_.Finds used id := fun id _ is used uses => apart used uses id (known id (is.still fun p address among => by
      rw [objects_are, List.append_assoc, List.append_assoc, List.getElem?_append_left (grown.enrolled.inside p address among)]))
    have still : Sees (r.seen objects) (r.seen objects2) := by
      have this : Sees (r.seen objects) (r.seen (objects ++ ([.list [found]] ++ [.list (ids.map .int)] ++ more))) := hide_grows (own := r.own) (fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; grown.enrolled.inside p _ among) ([.list [found]] ++ [.list (ids.map .int)] ++ more)
      rw [show objects2 = objects ++ ([.list [found]] ++ [.list (ids.map .int)] ++ more) by simp [objects_are]]
      exact fun _ _ there open_ => this there open_
    rw [← objects_are]
    straight []
  case' true =>
    straight [↓(inverted _).calls]
    obtain ⟨objects2, objects_are⟩ : ∃ objects2, objects2 = objects := ⟨_, rfl⟩
    have went : Goes world (r.exactly kept_) state (State.mk state.locals state.globals objects2 state.world) := objects_are ▸ grown
    have far : ∀ id, true = false → r.Promised objects2 name id → ∀ used, Uses (declared.type :: offered.toList) used → ¬ kept_.Finds used id := nofun
    have still : Sees (r.seen objects) (r.seen objects2) := objects_are ▸ fun there _ => there
    rw [← objects_are]
  all_goals
    have offers2 := offers.seen went.sees
    onward (added_told (r := r.exactly kept_) (block := none) depth _ (State.mk _ _ _ _) (by exact went.enrolled) (by exact offers2.declares) (by exact fun id bare => offers2.founds id bare) (by exact fun _ is => unmet _ (Bears.before offers went.sees is))).keeps
    rintro _ ⟨_, _, objects3, _⟩ ⟨⟨id, rfl, nonzero, -, new, free, goes⟩, rfl⟩
    obtain ⟨globals_, output_, sees_, enrolled_⟩ := goes
    cases globals_; cases output_
    have offers3 := offers2.seen sees_
    have positive : 0 < id := by
      obtain ⟨_, _, _, all, -⟩ := enrolled_.facts .log
      exact (all id declared World.with_here).1
    have far : world.declared id ≠ none → r.waits id ∧ ∀ used, Uses (declared.type :: offered.toList) used → ¬ kept_.Finds used id := by
      rcases new with none | ⟨is, waits, promised⟩
      · exact fun some_ => absurd none some_
      · refine fun _ => ⟨waits, far id is (promised name ⟨_, _, rfl, still d_there (by nofun), rfl⟩)⟩
    have parts3 := hide_sees (Sees.then still sees_ parts_seen (by nofun)) (by nofun)
    have telling3 := (telling.seen (Sees.then still sees_)).seen hide_sees
    have so_far : Sees (r.seen state.objects) (r.seen objects3) := Sees.then went.sees sees_
    have again := offers3
    obtain ⟨_, _, _, _, kind', same, there3, _, _, offered3⟩ := again
    cases same
    have d_part3 := part_is (hide_sees there3 (by nofun))
    have rests := fun own locals => rests_on_is (r := r.unwaited id) (rests := kept_) depth own (id := id) (State.mk locals state.globals objects3 state.world) (by exact enrolled_) (by exact parts3) (by exact telling3)
    have ends (own : Bool) (own_is : own = true ↔ Axiomatic (r.seen state.objects) (.object address)) (value : Value) (after : State) (locals)
        (is : value = .int id ∧ ∃ wide : Bool, (0 < id → (wide = true ↔ own = true ∨ (r.unwaited id).Fails after.objects id)) ∧ Goes (world.with id declared) ((r.unwaited id).keeping fun now => kept_.Noted id ⟨Uses (declared.type :: offered.toList), wide = true⟩ now) (State.mk locals state.globals objects3 state.world) after) :
        ∃ id : Int, value = .int id ∧ id ≠ 0 ∧ world.Free id declared ∧ Goes (world.with id declared) (r.rested world id (declared.type :: offered.toList) (Axiomatic (r.seen state.objects) (.object address) ∨ r.Fails after.objects id)) state after := by
      obtain ⟨rfl, wide, wide_is, last⟩ := is
      have wide_is := wide_is positive
      refine ⟨id, rfl, nonzero, free, ?_⟩
      have last := last.known fun now noted => (⟨kept_, wide, known_, wide_is.trans (or_congr_left own_is), far, noted⟩ : ∃ (kept : Rests) (wide_ : Bool), r.keeps kept ∧ (wide_ = true ↔ Axiomatic (r.seen state.objects) (.object address) ∨ r.Fails after.objects id) ∧ (world.declared id ≠ none → r.waits id ∧ ∀ used, Uses (declared.type :: offered.toList) used → ¬ kept.Finds used id) ∧ kept.Noted id ⟨Uses (declared.type :: offered.toList), wide_ = true⟩ now)
      exact ⟨last.globals, last.output, Sees.then so_far last.sees, last.enrolled⟩
    have written : Axiomatic (r.seen state.objects) (.object address) ↔ kind' = .case (case% "Axiom") [] := by
      obtain ⟨_, _, _, _, _, same, there0, -⟩ := offers
      cases same
      have := Sees.then went.sees sees_ there0 (by nofun)
      rw [this] at there3; cases there3
      exact ⟨fun ⟨_, _, same, there, is⟩ => by cases same; rw [there0] at there; cases there; simpa [List.lookup] using is, fun is => ⟨_, _, rfl, there0, by simp [List.lookup, is]⟩⟩
    generalize declared.kind = computing at offered3
    cases offered3 <;>
    · straight [d_part3, List.lookup]
      onward (rests _ _).keeps
      rintro value ⟨_, _, _, _⟩ ⟨is, rfl⟩
      straight []
      obtain ⟨id, is, nonzero, free, last⟩ := ends _ (by rw [written]; simp) value _ _ is
      exact ⟨id, is, nonzero, free, last.globals, last.output, last.sees, last.enrolled⟩
rests_on certified_is

/-! ### The rule that lets a declaration in -/

/-- The value of a declaration with its judgement, or neither. -/
def OfferJudged (world : World) (names : List String) (types : List Term) (objects : List Object) (offered : Option Term) (value : Value) : Prop :=
  value = .nothing ∧ offered = none ∨ ∃ term address, offered = some term ∧ value = .object address ∧ Judgement world names term types objects value
theorem Since.widens {types types' : List Term} {s : Site} {objects objects' : List Object} (h : Since world types s objects types' objects') : Later (typedBy types) (typedBy types') := by
  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact typedBy_later _ _
/-- However the check goes on from these variables' types, the declaration is licensed once its value is. -/
def Licenses (world : World) (types : List Term) (s : Site) (objects : List Object) (now : List Term) (declared : Declared) (law : Bool) (offered : Option Term) : Prop :=
  ∀ {types' objects'}, Since world types s objects types' objects' → Later (typedBy now) (typedBy types') → (∀ value, offered = some value → ∃ given, Typed world (typedBy types') value given ∧ Equal world (typedBy types') given declared.type) → Licensed world (typedBy types') declared law offered
theorem declaration_rule_comes (whole : world.Whole) (depth : Nat) {types : List Term} {s : Site} {state : State} {t v : Value} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (offers : Offers (s.seen state.objects) declared law offered d)
    (first : Judgement world s.names declared.type types (s.seen state.objects) t) (names_are : s.names = declared.levels) (second : OfferJudged world s.names types (s.seen state.objects) offered v) :
    Calls (checking depth) (key% "declaration_rule (Checker, Declaration, Checked, Checked?) -> ø") [.object s.checker, d, t, v] state (Comes world types s state fun types' _ _ => Licensed world (typedBy types') declared law offered) := by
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
  have owns : ∀ term ∈ declared.type :: offered.toList, term.Owns declared.levels := by
    rw [← names_are]
    rcases second with ⟨-, rfl⟩ | ⟨term, _, rfl, -, judged⟩
    · simpa using first.owns
    · simpa using ⟨first.owns, judged.owns⟩
  have licensed : ∀ (law_ : law = true → level.Same .zero) {types' objects'} (since : Since world types s state.objects types' objects'), Later (typedBy types1) (typedBy types') → (∀ value, offered = some value → ∃ given, Typed world (typedBy types') value given ∧ Equal world (typedBy types') given declared.type) →
      (∀ operation, declared.kind = .texts operation → ∃ text truth, world.text = some text ∧ world.Truth truth ∧ Equal world (typedBy types') (operation.type text truth) declared.type) → Licensed world (typedBy types') declared law offered :=
    fun law_ _ _ since later valued row => ⟨owns, ⟨sort, level, since.typed typed1, computes.1.later later, law_⟩, valued, row⟩
  have rows := offers.rows
  have nothing : Gives exported (key% "missing (Term?) -> bool") [.nothing] (.truth true) := by word_does []
  have some_is (address : Nat) : Gives exported (key% "missing (Term?) -> bool") [.object address] (.truth false) := by word_does []
  have term_is (address : Nat) : Gives exported (key% "! (Term?) -> Term") [.object address] (.object address) := by word_does [↓(some_is _).calls]
  obtain ⟨steps, budget, depth_, fields⟩ := since1.stands.reads
  rcases offers.lawful with ⟨⟨proof, rfl⟩, rfl⟩ | ⟨⟨name, parts, rfl, other⟩, rfl⟩
  case' inl =>
    have plain : ∀ of, declared.kind ≠ .texts of := rows.elim (fun ⟨_, is, _⟩ => by simp at is) (·.2)
    straight [part_is d_now, List.lookup, ↓(inverted _).calls, ↓simpler.calls, ↓(is_zero_is _).calls, ↓nothing.calls]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun zero => ?_⟩
    have licensed : Licenses world types s state.objects types1 declared true offered := fun since later valued =>
      licensed (fun _ given => (same given).symm.trans ((Level.zero_is simple).mp zero given)) since later valued fun of is => absurd is (plain of)
  case' inr =>
    rcases rows with ⟨operation, same_, which⟩ | ⟨⟨_, _, same_, apart⟩, plain⟩
    case' inr =>
      cases same_
      straight [part_is d_now, List.lookup, other, apart, ↓nothing.calls, ↓(inverted _).calls]
      have licensed : Licenses world types s state.objects types1 declared false offered := fun since later valued => licensed nofun since later valued fun of is => absurd is (plain of)
    case' inl =>
      cases same_
      straight [part_is d_now, List.lookup, fields, Site.fields]
      onward text_row_comes depth operation (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares)
      rintro value _ ⟨types2, objects2, rfl, since2, ⟨not_equal, not_join, rfl⟩ | ⟨of, text, truth, address, rfl, is, known, truly, made⟩⟩
      case' inl =>
        have licensed : Licenses world types s state.objects types2 declared false offered := fun since later valued => licensed nofun since (fun is => later (since2.widens is)) valued fun of is => by
          rcases which with ⟨same_, -⟩ | ⟨same_, -⟩ | ⟨-, -, plain⟩
          · exact absurd same_ not_join
          · exact absurd same_ not_equal
          · exact absurd is (plain of)
        straight [↓nothing.calls, ↓(inverted _).calls]
        have since1 := since1.then since2
        have d_now := hide_sees (since1.sees d_there (by nofun)) (by nofun)
      case' inr =>
        straight [↓(some_is _).calls, ↓(inverted _).calls, ↓(term_is _).calls, part_is (hide_sees ((since1.then since2).sees d_there (by nofun)) (by nofun)), List.lookup]
        onward (kernel whole depth).equal (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact made) (by exact held.seen (since1.then since2).sees) ((of.type_fits whole known truly).anywhere _) ((since1.then since2).fits fits1)
        rintro _ _ ⟨types3, objects3, rfl, since3, alike, rfl, means⟩
        cases alike
        case' false =>
          straight [↓(inverted _).calls]
          exact ⟨refused_never (by rfl), by easily⟩
        case' true =>
          have licensed : Licenses world types s state.objects types3 declared false offered := fun since later valued => licensed nofun since (fun is => later (since3.widens (since2.widens is))) valued fun of' is' => by
            obtain rfl : of' = of := by
              rcases which with ⟨rfl, same_⟩ | ⟨rfl, same_⟩ | ⟨-, -, plain⟩
              · rcases is with ⟨-, rfl⟩ | ⟨bad, -⟩
                · rw [same_] at is'; injection is' with is'; exact is'.symm
                · simp at bad
              · rcases is with ⟨bad, -⟩ | ⟨-, rfl⟩
                · simp at bad
                · rw [same_] at is'; injection is' with is'; exact is'.symm
              · exact absurd is' (plain of')
            exact ⟨text, truth, known, truly, (means rfl).later later⟩
          straight [↓(inverted _).calls]
          have since1 := (since1.then since2).then since3
          have d_now := hide_sees (since1.sees d_there (by nofun)) (by nofun)
  all_goals
    rcases second with ⟨rfl, rfl⟩ | ⟨term, a, rfl, rfl, judged⟩
    · straight [↓missing.calls, ↓(inverted _).calls]
      exact ⟨_, since1, licensed since1 (fun is => is) nofun⟩
    · obtain ⟨given, two, x2, y2, same2, there2, hx2, hy2, typed2, fits2, fits_given⟩ := (judged.since since1).parts
      cases same2
      straight [↓(there_is _).calls, ↓(inverted _).calls, ↓(whole_is _).calls, part_is (hide_sees there2 (by nofun)), part_is d_now, List.lookup]
      onward (kernel whole depth).equal (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hy2) (by exact held.seen since1.sees) fits_given (since1.fits fits1)
      rintro _ _ ⟨types3, objects3, rfl, since2, alike, rfl, means⟩
      cases alike
      · straight [↓(inverted _).calls]
        exact ⟨refused_never (by rfl), by easily⟩
      · straight [↓(inverted _).calls]
        exact ⟨_, since1.then since2, licensed (since1.then since2) since2.widens fun _ is => by cases is; exact ⟨given, since2.typed typed2, means rfl⟩⟩
rests_on declaration_rule_comes

/-! ### A declaration checked and let in -/

/-- Let in under an id: it is the declaration's own or that of its promise, the environment goes on in the world that has it, a world as settled as before, and the rules license it, no variable supposed. What it rests on is noted: what its type and value name, and itself where it is an axiom or named Fail; where it keeps a promise it does not rest on what was promised. These ids may wait for a declaration from then on. -/
def LetInWaiting (waits : Int → Prop) (world : World) (r : Roll) (id : Int) (d : Value) (declared : Declared) (law : Bool) (offered : Option Term) (state after : State) : Prop :=
  world.Free id declared ∧ Licensed world .none declared law offered ∧ (world.with id declared).Settled ∧
    Goes (world.with id declared) { r.rested world id (declared.type :: offered.toList) (Axiomatic (r.seen state.objects) d ∨ r.Fails after.objects id) with waits } state after
/-- Whether it rests on itself may be told in other words. -/
theorem Goes.owned {id : Int} {terms : List Term} {own own' : Prop} {larger : World} {waits : Int → Prop} {state after : State} (same : own ↔ own') (h : Goes larger { r.rested world id terms own with waits } state after) : Goes larger { r.rested world id terms own' with waits } state after :=
  propext same ▸ h
/-- Let in, and no declaration is waited for any more. -/
abbrev LetIn (world : World) (r : Roll) (id : Int) := LetInWaiting (fun other => r.waits other ∧ other ≠ id) world r id
/-- Let in as a promise, whose declaration may come. -/
abbrev PromisedIn (world : World) (r : Roll) (id : Int) := LetInWaiting (fun other => r.waits other ∨ other = id) world r id
/-- What is written as an axiom has no value. -/
theorem Offers.assumed {objects : List Object} (h : Offers objects declared law offered d) (is : Axiomatic objects d) : declared.kind = .postulate := by
  obtain ⟨address, name, levels, type, kind, rfl, there, -, -, offers⟩ := h
  obtain ⟨_, fields, same, there', is⟩ := is
  cases same
  rw [there] at there'; cases there'
  obtain rfl : kind = .case (case% "Axiom") [] := by simpa [List.lookup] using is
  generalize same : (Value.case (case% "Axiom") []) = kind at offers
  generalize declared.kind = computing at offers ⊢
  cases offers <;> first | rfl | exact absurd same (by simp)
/-- A whole term without free variables is whole where nothing is supposed. -/
theorem Fit.bare {types : List Term} {term : Term} : ∀ {depth}, Fit world types depth term → term.holdsFree = false → Fit world [] depth term := by
  induction term with
  | free => exact fun _ none => by simp [Term.holdsFree] at none
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro _ h none; simp only [Term.holdsFree, Bool.or_eq_false_iff] at none; exact ⟨ih h.1 none.1, jh h.2 none.2⟩
  | letIn _ _ _ ih jh kh => intro _ h none; simp only [Term.holdsFree, Bool.or_eq_false_iff] at none; exact ⟨ih h.1 none.1.1, jh h.2.1 none.1.2, kh h.2.2 none.2⟩
  | projection _ _ _ ih => exact fun h none => ⟨h.1, ih h.2 none⟩
  | _ => exact fun h _ => h
theorem declared_comes (settled : world.Settled) (depth : Nat) (core : Bool) (state : State) (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d) (unmet : ∀ name, Bears (r.seen state.objects) d name → ∀ id, world.declared id = none → r.means name id) :
    Calls (checking depth) (key% "declared (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] state (Right fun value after => ∃ id : Int, value = .int id ∧ LetIn world r id d declared law offered state after) := by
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
    rintro _ _ ⟨s, more', rfl, environment_is, names_are, shared_is, rfl, stands, sees, -⟩
    rw [hide_none] at sees
    have shares := shared_is.symm
    have d_sees := sees d_there (by nofun)
    straight [part_is (hide_sees d_sees (by nofun)), List.lookup]
    onward judgements whole depth (state := State.mk _ _ _ _) (by exact stands) (by exact shares) (by exact held.seen sees) (closed_known closed)
    rintro t _ ⟨types1, objects1, rfl, since1, first⟩
  case' inl.refine_2.refine_2 =>
    straight [↓missing.calls]
    have second : OfferJudged world s.names types1 (s.seen objects1) offered .nothing := .inl ⟨rfl, absent⟩
    have since2 := Since.here since1.stands
    have goods : ∀ value, offered = some value → Fit world [] 0 value ∧ value.Founded world := fun _ is => by rw [absent] at is; cases is
  case' inr.refine_2.refine_2 =>
    straight [↓(there_is _).calls, ↓(whole_is _).calls]
    onward judgements whole depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact (value_held.seen sees).seen since1.sees) (Term.Known.later (closed_known value_closed) since1)
    rintro v _ ⟨types2, objects2, rfl, since2, judged⟩
    obtain ⟨_, v_at, _, _, rfl, _, _, _, typed, fits, _⟩ := id judged.parts
    have second : OfferJudged world s.names types2 (s.seen objects2) offered (.object v_at) := .inr ⟨term, v_at, present, rfl, judged⟩
    have goods : ∀ value, offered = some value → Fit world [] 0 value ∧ value.Founded world := fun _ is => by rw [present] at is; cases is; exact ⟨fits.bare value_closed, typed.founded⟩
  all_goals
    straight []
    have so_far := since1.then since2
    onward declaration_rule_comes whole depth (state := State.mk _ _ _ _) (by exact so_far.stands) (by exact shares) (by exact ((offers.seen hide_sees).seen sees).seen so_far.sees) (by exact first.since since2) names_are (by exact second)
    rintro _ _ ⟨types3, objects3, rfl, since3, licensed⟩
    straight []
    have went := goes.enrolled.unchanged (after := State.mk state.locals state.globals objects3 state.world) (Sees.then sees (Sees.then (so_far.then since3).sees hide_sees)) rfl rfl
    ending certified_is depth core (State.mk _ _ _ _) (by exact went.enrolled) (by exact offers.seen went.sees) (by exact fun _ is => unmet _ (Bears.before offers' (Sees.then goes.sees went.sees) is))
    rintro _ _ ⟨id, rfl, nonzero, free, last⟩
    obtain ⟨_, _, _, _, _, _, _, _, typed, fits, _⟩ := first.parts
    have before := goes.then went
    have last := last.owned (or_congr_left (⟨fun ⟨_, _, same, there, is⟩ => ?back, fun ⟨at_, fields, same, there, is⟩ => ⟨at_, fields, same, before.sees there (by nofun), is⟩⟩ : _ ↔ Axiomatic (r.seen state.objects) (.object address)))
    case back =>
      obtain ⟨_, _, _, _, _, same0, there0, -⟩ := offers'
      cases same0; cases same
      rw [before.sees there0 (by nofun)] at there; cases there
      exact ⟨_, _, rfl, there0, is⟩
    exact ⟨id, rfl, free, licensed.unsupposed whole.no_variables (fits.bare closed).names_none (fun value is => (goods value is).1.names_none), settled.with nonzero free (fits.bare closed) typed.founded (offered_is.direct _ goods), last.globals.trans before.globals, last.output.trans before.output, Sees.then before.sees last.sees, last.enrolled⟩
rests_on declared_comes
/-- A run of `declared` that ends lets in a declaration the rules license. -/
theorem declared_right (settled : world.Settled) (core : Bool) {state after : State} {value : Value} (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d) (unmet : ∀ name, Bears (r.seen state.objects) d name → ∀ id, world.declared id = none → r.means name id)
    (runs : Runs exported state (key% "declared (Environment, Declaration, bool) -> int") [.object r.record, d, .truth core] after (.value value)) : ∃ id : Int, value = .int id ∧ LetIn world r id d declared law offered state after ∧ Equipped r after.globals after.objects := by
  have is := Calls.finished (fun depth => declared_comes settled depth core state h equipped offers unmet) runs
  obtain ⟨id, given, let_in⟩ := is
  obtain ⟨free, licensed, settled, goes⟩ := _root_.id let_in
  exact ⟨id, given, let_in, equipped.seen goes.globals goes.sees⟩
rests_on declared_right

/-! ### A declaration promised -/

/-- What may be let in is not the type of the texts: that one is declared, and no promise waits for it. -/
theorem World.Settled.free_apart {id : Int} {declared : Declared} (settled : world.Settled) (free : world.Free id declared) : world.text ≠ some (.constant id []) := by
  intro is
  obtain ⟨before, known⟩ := settled.literals _ is (id, 0) (by simp [Term.named])
  exact (free.1 _ known).2 is
/-- A map whose keys are ids, one more of them put in. -/
theorem promised_put {objects objects' : List Object} {keys keys' : List Int} {values values' : List Value} {id : Int} {declared : Declared} (known : world.declared id = some declared) (assumed : declared.kind = .postulate)
    (blockless : world.block id = none ∧ world.text ≠ some (.constant id [])) (waits : r.waits id) (all : ∀ other ∈ keys, r.Waits world other) (is : MapOf "map<int, bool>" objects' keys' values' r.promised.1 r.promised.2) (entered : Entered keys values id value keys' values') :
    Fact world (r.seen objects) objects' r .promised := by
  refine ⟨keys', values', is, fun other among => ?_⟩
  obtain ⟨place, within, at_⟩ := List.mem_iff_getElem.mp among
  rcases entered place _ _ (List.getElem?_eq_getElem within) (List.getElem?_eq_getElem (by rw [← is.2.2.2.2.2.2.2]; exact within)) with ⟨old, _⟩ | ⟨new, _⟩
  · exact at_ ▸ all _ (List.mem_of_getElem? old)
  · rw [← at_, new]; exact ⟨⟨declared, known, assumed, blockless⟩, waits⟩
/-- A run of `promise` that ends lets in the axiom it is given, and marks no other declaration as promised. -/
theorem promise_comes (settled : world.Settled) (depth : Nat) (core named : Bool) (state : State) (axiomatic : Axiomatic (r.seen state.objects) d) (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d) (unmet : ∀ name, Bears (r.seen state.objects) d name → ∀ id, world.declared id = none → r.means name id) :
    Calls (checking depth) (key% "promise (Environment, Declaration, bool, bool) -> ø") [.object r.record, d, .truth core, .truth named] state (Right fun _ after => ∃ id : Int, PromisedIn world r id d declared law offered state after) := by
  refine Calls.right (function := function% "promise (Environment, Declaration, bool, bool) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward (declared_comes settled depth core (State.mk _ _ _ _) (by exact h) (by exact equipped) (by exact offers) (by exact unmet)).keeps
  rintro _ ⟨locals, globals, objects, output⟩ ⟨⟨id, rfl, free, licensed, after_settled, goes⟩, rfl⟩
  have assumed := offers.assumed axiomatic
  have goes := goes.waiting (waits := fun other => r.waits other ∨ other = id) (fun _ is => .inl is.1)
  have owned (after : List Object) : Axiomatic (r.seen state.objects) d ∨ r.Fails objects id ↔ Axiomatic (r.seen state.objects) d ∨ r.Fails after id := ⟨fun _ => .inl axiomatic, fun _ => .inl axiomatic⟩
  have known : (world.with id declared).declared id = some declared := World.with_here
  obtain ⟨_, there, is⟩ := goes.enrolled.facts .record
  have part := part_is there
  obtain ⟨keys, values, promised, all⟩ := goes.enrolled.facts .promised
  straight [part, is.promised]
  onward (truths_set depth (.truth true) id _ (by exact promised)).keeps
  rintro _ ⟨_, globals2, objects2, output2⟩ ⟨⟨elsewhere, keys', values', promised', entered⟩, rfl⟩
  have marked := goes.enrolled.goes (after := ⟨state.locals, globals2, objects2, output2⟩) .promised elsewhere.globals elsewhere.world elsewhere.count (fun address outside => elsewhere.same _ fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among)) (promised_put known assumed ⟨free.2, settled.free_apart free⟩ (.inr rfl) all promised' entered)
  have so_far := goes.then marked
  cases named
  · straight []
    have so_far := Goes.owned (world := world) (r := r) (id := id) (terms := declared.type :: offered.toList) (waits := fun other => r.waits other ∨ other = id) (owned objects2) so_far
    exact ⟨id, free, licensed, after_settled, so_far.globals, so_far.output, so_far.sees, so_far.enrolled⟩
  · obtain ⟨_, there, is⟩ := so_far.enrolled.facts .record
    have part := part_is there
    obtain ⟨keys, values, called⟩ := so_far.enrolled.facts .called
    straight [part, is.called]
    onward truths_set depth (.truth true) id _ (by exact called)
    rintro _ after ⟨elsewhere, keys', values', called', -⟩
    straight []
    have last := so_far.then (so_far.enrolled.goes (after := after) .called elsewhere.globals elsewhere.world elsewhere.count (fun address outside => elsewhere.same _ fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among)) ⟨keys', values', called'⟩)
    have last := Goes.owned (world := world) (r := r) (id := id) (terms := declared.type :: offered.toList) (waits := fun other => r.waits other ∨ other = id) (owned after.objects) last
    exact ⟨id, free, licensed, after_settled, last.globals, last.output, last.sees, last.enrolled⟩
rests_on promise_comes
/-- A run of `promise` that ends lets in an axiom the rules license, and marks only that one as promised. -/
theorem promise_right (settled : world.Settled) (core named : Bool) {state after : State} {value : Value} (axiomatic : Axiomatic (r.seen state.objects) d) (h : Enrolled world r state.objects) (equipped : Equipped r state.globals state.objects) (offers : Offers (r.seen state.objects) declared law offered d) (unmet : ∀ name, Bears (r.seen state.objects) d name → ∀ id, world.declared id = none → r.means name id)
    (runs : Runs exported state (key% "promise (Environment, Declaration, bool, bool) -> ø") [.object r.record, d, .truth core, .truth named] after (.value value)) : ∃ id : Int, PromisedIn world r id d declared law offered state after ∧ Equipped r after.globals after.objects := by
  obtain ⟨id, let_in⟩ := Calls.finished (fun depth => promise_comes settled depth core named state axiomatic h equipped offers unmet) runs
  obtain ⟨free, licensed, settled, goes⟩ := _root_.id let_in
  exact ⟨id, let_in, equipped.seen goes.globals goes.sees⟩
rests_on promise_right
end Language.Kernel
