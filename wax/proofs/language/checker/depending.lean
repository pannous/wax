/- Which axioms a declaration rests on: the kernel's map, read for every id, says it as it is told of declarations that name each other. -/
import new_lists
import dependence
import resting
import admitting
import held_once
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lean Elab Term in
/-- The function of `exported` with this signature that another calls or makes. -/
elab "function_of% " signature:str " ∈ " caller:str : term => do
  let exported ← exportedProgram
  match (functionKey (← exportedTitles) exported signature.getString (some caller.getString)).bind exported.function with
  | some function => return toExpr function
  | none => throwError "no one function {signature}"

/-- Among these objects an environment's record leads to these lists. -/
def Keeping (objects : List Object) (record : Nat) (kept : Rests) : Prop := ∃ fields m, objects[record]? = some (.record "Environment" fields) ∧ fields.lookup "axioms" = some (.object m.1) ∧ Reading objects objects m kept
theorem MapHeld.seen {κ : Type} [Keyed κ] {kind : String} {keys : List κ} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} {objects others : List Object} {said : List Value → Prop} (h : MapHeld kind objects keys values map places said) (sees : Sees objects others) :
    MapHeld kind others keys values map places said := by
  obtain ⟨a, b, c, ⟨slots, all, d⟩, rest⟩ := h
  exact ⟨sees a (by nofun), sees b (by nofun), sees c (by nofun), ⟨slots, all, sees d (by nofun)⟩, rest⟩
theorem Keeping.later {objects others : List Object} {record : Nat} {kept : Rests} (h : Keeping objects record kept) (sees : Sees objects others) : Keeping others record kept :=
  let ⟨fields, m, there, is, keys, values, mapped, all⟩ := h
  ⟨fields, m, sees there (by nofun), is, keys, values, MapHeld.seen mapped sees, fun id => (all id).imp_right fun ⟨address, holds, there⟩ => ⟨address, holds, sees there (by nofun)⟩⟩
theorem Enrolled.keeping {world : World} {r : Roll} {objects : List Object} {kept : Rests} (h : Enrolled world (r.exactly kept) objects) : Keeping objects r.record kept := by
  obtain ⟨fields, there, is⟩ := h.facts .record
  obtain ⟨_, ⟨keys, values, mapped, all⟩, rfl⟩ := h.facts .axioms
  exact ⟨fields, r.axioms, there, is.axioms, keys, values, mapped, fun id => (all id).imp_right fun ⟨address, holds, there⟩ => ⟨address, holds, hide_sees there (by nofun)⟩⟩

theorem Old.at_end {own : Nat → Bool} {objects : List Object} (old : Old own objects) : own objects.length = false := by
  cases is : own objects.length with
  | false => rfl
  | true => exact absurd (old _ is) (Nat.lt_irrefl _)
theorem Old.longer {own : Nat → Bool} {objects : List Object} (old : Old own objects) (more : List Object) : Old own (objects ++ more) := fun address is => by have := old address is; simp; omega
/-- A list has exactly these ints. -/
def Ints (holds : Int → Prop) (objects : List Object) (value : Value) : Prop := ∃ ints : List Int, Items objects (ints.map .int) value ∧ ∀ x, x ∈ ints ↔ holds x
/-- A list without the ints that come twice. -/
theorem unique_ints {own : Nat → Bool} {ints : List Int} {address : Nat} (state : State) (old : Old own state.objects) (there : state.objects[address]? = some (.list (ints.map .int))) :
    Calls exported (key% "unique (list<int>) -> list<int>") [.object address] state (Adds own state (Ints (· ∈ ints))) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (int_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (variable% "held·" ∈ "unique (list<int>) -> list<int>") = some (.object address) ∧ now.read (variable% "out" ∈ "unique (list<int>) -> list<int>") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    ∃ taken : List Int, now.objects = state.objects ++ [.list (taken.map .int)] ∧ ∀ x, x ∈ taken ↔ x ∈ ints.take done) (ints.map Value.int).length rfl ?_ ⟨by reads, by reads, rfl, rfl, [], rfl, by simp⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, out_is, rfl, rfl, taken, rfl, same⟩
    turning [held_is, out_is]
    onward int_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
    obtain ⟨n, n_is, rfl⟩ : ∃ n, ints[done]? = some n ∧ Value.int n = item := by simpa using is
    have next : ints.take (done + 1) = ints.take done ++ [n] := by rw [List.take_add_one, n_is]; rfl
    have here : (state.objects ++ [Object.list (taken.map .int)])[state.objects.length]? = some (.list (taken.map .int)) := by simp
    turning [held_is, out_is]
    onward int_list_contains n _ (by exact here)
    rintro _ _ ⟨rfl, yes, rfl, means⟩
    turning [↓(inverted _).calls, held_is, out_is]
    cases yes
    · turning []
      onward int_list_add _ _ (by exact here)
      rintro _ _ rfl
      turning [read_made, write_made, State.listed]
      exact ⟨⟨held_is, out_is, taken ++ [n], by simp, fun x => by rw [next]; simp [same]⟩, rfl⟩
    · turning []
      exact ⟨⟨taken, rfl, fun x => by rw [next]; simp only [same, List.mem_append, List.mem_singleton]; exact ⟨.inl, fun is => is.elim id fun is => is ▸ (same n).mp (means.mp rfl)⟩⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, out_is, rfl, rfl, taken, rfl, same⟩
    turning [out_is]
    exact ⟨taken, ⟨_, rfl, shown_at (by simp) (old.at_end)⟩, fun x => by rw [same]; simp⟩
rests_on unique_ints

/-- Lists of ints one after another are a list of the ints in them. -/
theorem flat_ints {groups : List (List Value)} (each : ∀ group ∈ groups, ∃ ints : List Int, group = ints.map .int) : ∃ ints : List Int, groups.flatten = ints.map .int ∧ ∀ x, x ∈ ints ↔ ∃ group ∈ groups, Value.int x ∈ group := by
  induction groups with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons group rest ih =>
    obtain ⟨ints, rfl⟩ := each _ List.mem_cons_self
    obtain ⟨others, is, all⟩ := ih fun group among => each group (List.mem_cons_of_mem _ among)
    exact ⟨ints ++ others, by simp [is], fun x => by simp [all]⟩
theorem Rests.finds_through {kept : Rests} {id last : Int} : kept.Finds id last ↔ ∃ one ∈ kept id, one = id ∧ last = id ∨ one ≠ id ∧ kept.Finds one last := by
  constructor
  · intro finds
    cases finds with
    | here among => exact ⟨id, among, .inl ⟨rfl, rfl⟩⟩
    | through among apart rest => exact ⟨_, among, .inr ⟨apart, rest⟩⟩
  · rintro ⟨one, among, ⟨rfl, rfl⟩ | ⟨apart, rest⟩⟩
    · exact .here among
    · exact .through among apart rest

/-- An id rests on the axioms its list comes to, each kept since standing for its own. -/
theorem resting_is : ∀ (depth : Nat) {own : Nat → Bool} {record : Nat} {kept : Rests} (id : Int) (state : State) (_ : Old own state.objects) (_ : Keeping (hide own state.objects) record kept),
    Calls (checking depth) (key% "resting (Environment, int) -> list<int>") [.object record, .int id] state (Adds own state (Ints (kept.Finds id))) := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth again =>
  intro own record rests id state old keeping
  obtain ⟨fields, m, record_there, axioms_is, keys, values, mapped, all⟩ := keeping
  have sees : Sees (hide own state.objects) state.objects := hide_sees
  have part := part_is (sees record_there (by nofun))
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.right (function := function% "resting (Environment, int) -> list<int>") (by known) (by known) (by rfl) fun depth is => ?_
  straight [part, axioms_is]
  onward places_got depth id _ (by exact MapHeld.seen mapped sees)
  rintro found _ ⟨rfl, got⟩
  have found_as : found = .nothing ∧ rests id = [] ∨ ∃ list, found = .object list ∧ (hide own state.objects)[list]? = some (.list ((rests id).map .int)) := by
    rcases all id with ⟨no, none⟩ | ⟨address, holds, there⟩
    · rcases got with ⟨rfl, -⟩ | ⟨place, at_, -⟩
      · exact .inl ⟨rfl, none⟩
      · exact absurd (List.mem_of_getElem? at_) no
    · exact .inr ⟨address, Got.one mapped.2.2.2.1.choose_spec.1.2.2 got (.inr holds), there⟩
  have so_far : ∀ (objects : List Object) (_ : ∃ more, objects = state.objects ++ more) (list : Nat), objects[list]? = some (.list ((rests id).map .int)) → ∀ locals,
      Calls (checking depth) (key% "flat_map (list<int>, (int) -> list<int>) -> list<int>") [.object list, .function (key% "λ (fn λ<int, Environment>, int) -> list<int>" ∈ "resting (Environment, int) -> list<int>") [((variable% "id" ∈ "resting (Environment, int) -> list<int>"), .int id), ((variable% "e" ∈ "resting (Environment, int) -> list<int>"), .object record)]]
        (State.mk locals state.globals objects state.world) (Adds own (State.mk locals state.globals objects state.world) (NewLists ((rests id).map Value.int).length fun place _ group => ∃ one, (rests id)[place]? = some one ∧ ∃ ints : List Int, group = ints.map .int ∧ ∀ last, last ∈ ints ↔ one = id ∧ last = id ∨ one ≠ id ∧ rests.Finds one last)) := by
    rintro _ ⟨more, rfl⟩ list there locals
    refine resting_joined depth (state := State.mk locals state.globals (state.objects ++ more) state.world) (old.longer more) _ (fun _ is => is) there fun less low place item item_is now own' globals_ output old' sees' => ?_
    obtain ⟨one, one_is, rfl⟩ : ∃ one, (rests id)[place]? = some one ∧ Value.int one = item := by simpa using item_is
    refine Calls.right (function := function_of% "λ (fn λ<int, Environment>, int) -> list<int>" ∈ "resting (Environment, int) -> list<int>") (by known) (by known) (by rfl) fun deeper deeper_is => ?_
    straight [↓(same_ints _ _).calls]
    refine ⟨fun same => ?_, fun apart => ?_⟩
    · exact ⟨_, ⟨_, rfl, shown_at (by simp) old'.at_end⟩, one, one_is, [one], rfl, fun last => by simp [same]⟩
    · ending again deeper (by omega) one _ (by exact old') (by exact (show Keeping (hide own state.objects) record rests from ⟨fields, m, record_there, axioms_is, keys, values, mapped, all⟩).later (Sees.then (hide_grows old more) sees'))
      rintro value _ ⟨more', rfl, ints, items, means⟩
      exact ⟨more', rfl, _, items, one, one_is, ints, rfl, fun last => by simp [apart, means]⟩
  have rest : ∀ (objects : List Object) (_ : ∃ more, objects = state.objects ++ more) locals value (_ : NewLists ((rests id).map Value.int).length (fun place _ group => ∃ one, (rests id)[place]? = some one ∧ ∃ ints : List Int, group = ints.map .int ∧ ∀ last, last ∈ ints ↔ one = id ∧ last = id ∨ one ≠ id ∧ rests.Finds one last) (hide own objects) value),
      Calls exported (key% "unique (list<int>) -> list<int>") [value] (State.mk locals state.globals objects state.world) (Adds own (State.mk locals state.globals objects state.world) (Ints (rests.Finds id))) := by
    rintro _ ⟨more, rfl⟩ locals _ ⟨list, groups, rfl, there, long, each⟩
    obtain ⟨ints, flat, means⟩ := flat_ints fun group among => let ⟨place, is⟩ := List.mem_iff_getElem?.mp among; let ⟨_, _, ints, same, _⟩ := each place group is; ⟨ints, same⟩
    rw [flat] at there
    refine (unique_ints (State.mk locals state.globals (state.objects ++ more) state.world) (old.longer more) (hide_sees there (by nofun))).rightly fun value after ⟨more', is, ints', items, same⟩ => ⟨more', is, ints', items, fun last => ?_⟩
    refine (same last).trans ((means last).trans ?_)
    rw [Rests.finds_through]
    constructor
    · rintro ⟨group, among, inside⟩
      obtain ⟨place, is⟩ := List.mem_iff_getElem?.mp among
      obtain ⟨one, one_is, ints, rfl, says⟩ := each place group is
      exact ⟨one, List.mem_of_getElem? one_is, (says last).mp (by simpa using inside)⟩
    · rintro ⟨one, among, found⟩
      obtain ⟨place, low, is⟩ := List.mem_iff_getElem.mp among
      have low' : place < groups.length := by rw [long, List.length_map]; exact low
      obtain ⟨other, other_is, ints, group_is, says⟩ := each place _ (List.getElem?_eq_getElem low')
      rw [List.getElem?_eq_getElem low, is] at other_is; cases other_is
      exact ⟨_, List.getElem_mem low', by rw [group_is]; simpa using (says last).mpr found⟩
  rcases found_as with ⟨rfl, none⟩ | ⟨list, rfl, there⟩
  · straight [↓listed_ints_absent.calls]
    onward so_far _ ⟨_, rfl⟩ state.objects.length (by rw [none]; simp) _
    rintro value _ ⟨more, rfl, lists⟩
    straight []
    ending rest _ ⟨[.list []] ++ more, by simp⟩ _ value (by exact lists)
    rintro value _ ⟨more', rfl, ints⟩
    exact ⟨[.list []] ++ more ++ more', by simp, by simpa using ints⟩
  · straight [↓(listed_ints_there _).calls]
    onward so_far _ ⟨[], by simp⟩ list (by exact sees there (by nofun)) _
    rintro value _ ⟨more, rfl, lists⟩
    straight []
    ending rest _ ⟨more, rfl⟩ _ value (by exact lists)
    rintro value _ ⟨more', rfl, ints⟩
    exact ⟨more ++ more', by simp, by simpa using ints⟩
rests_on resting_is

/-- Nothing hidden. -/
abbrev nothing : Nat → Bool := fun _ => false
theorem hide_nothing {objects : List Object} : hide nothing objects = objects := List.ext_getElem? fun place => by simp [hide]
theorem Old.nothing {objects : List Object} : Old nothing objects := fun _ no => by cases no
/-- The values of a list are these terms, each at least once. -/
def Conveys (objects : List Object) (terms : List Term) (given : List Value) : Prop := (∀ item ∈ given, ∃ term ∈ terms, Held objects term item) ∧ ∀ term ∈ terms, ∃ item ∈ given, Held objects term item
/-- One of these terms uses the constant of this id. -/
def Uses (terms : List Term) (id : Int) : Prop := ∃ term ∈ terms, term.uses id
/-- A list of constants, of exactly the ids these terms use. -/
def UsedConstants (terms : List Term) (objects : List Object) (value : Value) : Prop := ∃ items, Items objects items value ∧ (∀ item ∈ items, ∃ id, Named objects id item ∧ Uses terms id) ∧ ∀ id, Uses terms id → ∃ item ∈ items, Named objects id item
theorem Conveys.seen {objects others : List Object} {terms : List Term} {given : List Value} (h : Conveys objects terms given) (sees : Sees objects others) : Conveys others terms given :=
  ⟨fun item among => (h.1 item among).imp fun _ is => ⟨is.1, is.2.seen sees⟩, fun term among => (h.2 term among).imp fun _ is => ⟨is.1, is.2.seen sees⟩⟩
theorem Conveys.later {objects : List Object} {terms : List Term} {given : List Value} (h : Conveys objects terms given) (more : List Object) : Conveys (objects ++ more) terms given :=
  ⟨fun item among => (h.1 item among).imp fun _ is => ⟨is.1, is.2.later more⟩, fun term among => (h.2 term among).imp fun _ is => ⟨is.1, is.2.later more⟩⟩
theorem constants_all (depth : Nat) {terms : List Term} {given : List Value} {list : Nat} (state : State) (there : state.objects[list]? = some (.list given)) (tells : Conveys state.objects terms given) :
    Calls (checking depth) (key% "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>") [.object list, .function (key% "constants_in (Term) -> list<Term>") []] state (Adds nothing state (UsedConstants terms)) := by
  refine (constants_joined depth (own := nothing) Old.nothing (fun place objects group => ∃ item term, given[place]? = some item ∧ Held state.objects term item ∧ term ∈ terms ∧ (∀ one ∈ group, ∃ id, Named objects id one ∧ term.uses id) ∧ ∀ id, term.uses id → ∃ one ∈ group, Named objects id one)
    (fun sees ⟨item, term, is, held, among, each, all⟩ => ⟨item, term, is, held, among, fun one inside => (each one inside).imp fun _ is => ⟨is.1.seen sees, is.2⟩, fun id uses => (all id uses).imp fun _ is => ⟨is.1, is.2.seen sees⟩⟩) there fun less _ place item is now own' _ _ old' sees => ?_).rightly fun value after ⟨more, after_is, list', groups, value_is, list_there, long, each⟩ => ?_
  · obtain ⟨term, among, held⟩ := tells.1 item (List.mem_of_getElem? is)
    rw [hide_nothing] at sees
    refine (constants_in_is less now (held.seen sees) hide_sees (by simp [hide])).rightly fun value after ⟨more, address, items, value_is, after_is, high, there, one, other⟩ => ?_
    have grown : Sees (hide own' now.objects) (hide own' after.objects) := by rw [after_is]; exact hide_grows old' _
    exact ⟨more, after_is, items, ⟨address, value_is, shown_at (by rw [after_is]; exact there) (Bool.eq_false_iff.mpr fun is => absurd (old' _ is) (by omega))⟩, item, term, is, held, among,
      fun one' inside => (one one' inside).imp fun _ is => ⟨is.1.seen grown, is.2⟩, fun id uses => (other id uses).imp fun _ is => ⟨is.1, is.2.seen grown⟩⟩
  · refine ⟨more, after_is, groups.flatten, ⟨list', value_is, list_there⟩, fun one among => ?_, fun id ⟨term, among, uses⟩ => ?_⟩
    · obtain ⟨group, group_in, inside⟩ := List.mem_flatten.mp among
      obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp group_in
      obtain ⟨item, term, -, -, term_in, named, -⟩ := each place group at_
      obtain ⟨id, named, uses⟩ := named one inside
      exact ⟨id, named, term, term_in, uses⟩
    · obtain ⟨item, item_in, held⟩ := tells.2 term among
      obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp item_in
      have low : place < groups.length := by rw [long]; exact (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨item', term', is', held', -, -, named⟩ := each place _ (List.getElem?_eq_getElem low)
      rw [at_] at is'; cases is'
      obtain rfl := held.once held'
      obtain ⟨one, inside, named⟩ := named id uses
      exact ⟨one, List.mem_flatten.mpr ⟨_, List.getElem_mem low, inside⟩, named⟩
rests_on constants_all

/-- No promise is among the axioms a declaration through these terms would rest on. -/
theorem apart_from_is (depth : Nat) {world : World} {r : Roll} {terms : List Term} {given : List Value} {list ids : Nat} {promises : List Int} {rests : Rests} (name : Value) (state : State) (h : Enrolled world (r.exactly rests) state.objects)
    (promises_there : state.objects[ids]? = some (.list (promises.map .int))) (there : state.objects[list]? = some (.list given)) (tells : Conveys state.objects terms given) :
    Calls (checking depth) (key% "apart_from (Environment, list<int>, list<Term>, text) -> ø") [.object r.record, .object ids, .object list, name] state
      (Right fun _ after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∀ used, Uses terms used → ∀ promise ∈ promises, ¬ rests.Finds used promise) := by
  have keeping := h.keeping
  refine Calls.right (function := function% "apart_from (Environment, list<int>, list<Term>, text) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward constants_all depth _ (by exact there) (by exact tells)
  rintro _ _ ⟨more, rfl, items, ⟨found, rfl, found_there⟩, each, all⟩
  rw [hide_nothing] at found_there each all
  straight []
  have any : ∀ locals, Calls (checking depth) (key% "any (list<Term>, (Term) -> bool) -> bool") [.object found, .function (key% "λ (fn λ<Environment, list<int>>, Term) -> bool" ∈ "apart_from (Environment, list<int>, list<Term>, text) -> ø") [((variable% "e" ∈ "apart_from (Environment, list<int>, list<Term>, text) -> ø"), .object r.record), ((variable% "promises" ∈ "apart_from (Environment, list<int>, list<Term>, text) -> ø"), .object ids)]]
      (State.mk locals state.globals (state.objects ++ more) state.world) (Right (Finds (fun done objects => ∃ new, objects = state.objects ++ more ++ new ∧ ∀ place < done, ∀ item, items[place]? = some item → ∀ id, Named (state.objects ++ more) id item → ∀ promise ∈ promises, ¬ rests.Finds id promise) (fun _ _ => True) items.length (State.mk locals state.globals (state.objects ++ more) state.world))) := by
    intro locals
    refine term_list_find _ _ (fun done objects ⟨new, is, _⟩ => by rw [is]; exact kept new found_there) (fun less _ done item now at_ ⟨new, is, far⟩ globals_ world_ => ?_) ⟨[], by simp, by omega⟩
    obtain ⟨now_locals, _, _, _⟩ := now
    subst is globals_ world_
    obtain ⟨used, named, -⟩ := each item (List.mem_of_getElem? at_)
    refine Calls.right (function := function_of% "λ (fn λ<Environment, list<int>>, Term) -> bool" ∈ "apart_from (Environment, list<int>, list<Term>, text) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
    straight []
    onward named_id_of _ (by exact Sees.more _) named
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward resting_is depth (own := nothing) used _ Old.nothing (by rw [hide_nothing]; exact keeping.later (by simp only [List.append_assoc]; exact Sees.more _))
    rintro _ _ ⟨new', rfl, ints, ⟨axioms, rfl, axioms_there⟩, means⟩
    rw [hide_nothing] at axioms_there
    straight []
    ending int_list_find (state := State.mk _ _ _ _) (items := ints.map .int) (fun done objects => objects = state.objects ++ more ++ new ++ new' ∧ ∀ place < done, ∀ one, ints[place]? = some one → one ∉ promises) (fun _ objects => objects = state.objects ++ more ++ new ++ new') (fun _ _ ⟨is, _⟩ => is ▸ axioms_there)
      (fun less _ done item now item_at ⟨objects_, before⟩ globals_ world_ => by
        obtain ⟨n, n_at, rfl⟩ : ∃ n, ints[done]? = some n ∧ Value.int n = item := by simpa using item_at
        obtain ⟨now_locals, _, _, _⟩ := now
        subst objects_ globals_ world_
        simp only [↓calls_stay]
        refine Calls.plainly (function := _) (by known) (by rfl) ?_
        straight []
        ending int_list_contains n _ (by exact kept _ (kept _ (kept _ promises_there)))
        rintro _ _ ⟨rfl, yes, rfl, means⟩
        refine ⟨yes, _, rfl, rfl, ?_⟩
        cases yes
        · refine ⟨rfl, fun place low one at_ among => ?_⟩
          by_cases last : place = done
          · subst last; rw [n_at] at at_; cases at_; exact absurd (means.mpr among) (by simp)
          · exact before place (by omega) one at_ among
        · rfl) ⟨rfl, by omega⟩
    rintro _ _ ⟨yes, _, rfl, rfl, some_⟩
    refine ⟨yes, _, rfl, rfl, ?_⟩
    cases yes
    · obtain ⟨rfl, none_⟩ := some_
      refine ⟨new ++ new', by simp, fun place low item' at' id named' promise among finds => ?_⟩
      by_cases last : place = done
      · subst last
        rw [at_] at at'; cases at'
        obtain rfl := named.once named'
        obtain ⟨where_, is⟩ := List.mem_iff_getElem?.mp ((means promise).mpr finds)
        exact none_ where_ (by simpa using (List.getElem?_eq_some_iff.mp is).1) promise is among
      · exact far place (by omega) item' at' id named' promise among finds
    · trivial
  onward any _
  rintro _ _ ⟨yes, objects, rfl, rfl, is⟩
  cases yes
  · straight []
    obtain ⟨new, rfl, far⟩ := is
    refine ⟨⟨more ++ new, by simp⟩, fun used uses promise among finds => ?_⟩
    obtain ⟨item, inside, named⟩ := all used uses
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp inside
    exact far place (List.getElem?_eq_some_iff.mp at_).1 item at_ used named promise among finds
  · straight []
    exact ⟨refused_never (by rfl), by easily⟩
rests_on apart_from_is

/-- One list written for an id, the others as they were. -/
theorem Reading.entered {seen seen' objects objects' : List Object} {m : MapPlaces} {kept : Rests} {id : Int} {list : Nat} {ints : List Int} {keys keys' : List Int} {values values' : List Value} (h : Reading seen objects m kept) (sees : Sees seen seen')
    (mapped : MapOf "map<int, list<int>>" objects keys values m.1 m.2) (mapped' : MapOf "map<int, list<int>>" objects' keys' values' m.1 m.2) (entered : Entered keys values id (.object list) keys' values') (there : seen'[list]? = some (.list (ints.map .int))) :
    Reading seen' objects' m fun other => if other = id then ints else kept other := by
  obtain ⟨keys0, values0, mapped0, all⟩ := h
  obtain ⟨rfl, rfl⟩ := mapped0.once (fun _ _ is => by simpa [Keyed.held] using is) mapped
  refine ⟨keys', values', mapped', fun other => ?_⟩
  have long : keys'.length = values'.length := mapped'.2.2.2.2.2.2.2
  have old {place : Nat} (at_ : keys'[place]? = some other) (apart : other ≠ id) : ∃ value, values'[place]? = some value ∧ keys0[place]? = some other ∧ values0[place]? = some value := by
    have low : place < values'.length := by rw [← long]; exact (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_, List.getElem?_eq_getElem low, (entered.either place other _ at_ (List.getElem?_eq_getElem low)).resolve_right fun is => apart is.1⟩
  by_cases is : other = id
  · subst is; exact .inr ⟨list, entered.now, by simpa using there⟩
  · simp only [is, ite_false]
    rcases all other with ⟨no, none⟩ | ⟨address, holds, list_there⟩
    · exact .inl ⟨fun among => let ⟨_, at_⟩ := List.mem_iff_getElem?.mp among; let ⟨_, _, at_', _⟩ := old at_ is; no (List.mem_of_getElem? at_'), none⟩
    · obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp (entered.among other (.inl (List.mem_of_getElem? holds.choose_spec.1)))
      obtain ⟨value, value_at, before, value_before⟩ := old at_ is
      obtain rfl := Got.one mapped.2.2.2.1.choose_spec.1.2.2 (.inr ⟨place, before, value_before⟩) (.inr holds)
      exact .inr ⟨address, ⟨place, at_, value_at⟩, sees list_there (by nofun)⟩

/-- The log calls this id's declaration Fail. -/
def Roll.Fails (r : Roll) (objects : List Object) (id : Int) : Prop := ∃ items address fields, objects[r.log]? = some (.list items) ∧ items[(id - 1).toNat]? = some (.object address) ∧ (r.seen objects)[address]? = some (.record "Declaration" fields) ∧ fields.lookup "name" = some (.text "Fail")
/-- What this id's declaration, which names what these terms name, rests on is noted: itself where it is an axiom or named Fail. -/
def Rested (world : World) (r : Roll) (rests : Rests) (terms : List Term) (id : Int) (own : Bool) (state after : State) : Prop :=
  ∃ wide : Bool, (0 < id → (wide = true ↔ own = true ∨ r.Fails after.objects id)) ∧ Goes world (r.keeping fun now => rests.Noted id ⟨Uses terms, wide = true⟩ now) state after
/-- What a declaration rests on is kept in the environment's own map; nothing else of it changes. -/
theorem rests_on_is (depth : Nat) {world : World} {r : Roll} {terms : List Term} {given : List Value} {list : Nat} {id : Int} {rests : Rests} (own : Bool) (state : State) (h : Enrolled world (r.exactly rests) state.objects) (there : state.objects[list]? = some (.list given)) (tells : Conveys state.objects terms given) :
    Calls (checking depth) (key% "rests_on (Environment, int, list<Term>, bool) -> int") [.object r.record, .int id, .object list, .truth own] state (Right fun value after => value = .int id ∧ ∃ wide : Bool, (0 < id → (wide = true ↔ own = true ∨ r.Fails after.objects id)) ∧ Goes world (r.keeping fun now => rests.Noted id ⟨Uses terms, wide = true⟩ now) state after) := by
  suffices Calls (checking depth) (key% "rests_on (Environment, int, list<Term>, bool) -> int") [.object r.record, .int id, .object list, .truth own] state (Right fun value after => value = .int id ∧ Rested world r rests terms id own state after) from this
  have keeping := h.keeping
  obtain ⟨fields, record_there, is⟩ := h.facts .record
  obtain ⟨logs, listed, logged, -⟩ := h.facts .log
  have part := part_is record_there
  have fails (value : Value) (among : Item logs id value) : ∃ address name levels type kind, value = .object address ∧ (r.seen state.objects)[address]? = some (.record "Declaration" [("name", .text name), ("levels", levels), ("type", type), ("kind", kind)]) ∧ (0 < id → (r.Fails state.objects id ↔ name = "Fail")) := by
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among.1
    obtain ⟨declared, -, ⟨address, name, levels, type, kind, rfl, d_there, -⟩, -⟩ := logged (place + 1) value (by omega) (by rw [show ((place : Int) + 1 - 1).toNat = place by omega]; exact at_)
    refine ⟨address, name, levels, type, kind, rfl, d_there, fun positive => ⟨fun ⟨logs', address', fields', listed', at_', there', name'⟩ => ?_, fun is => ⟨logs, address, _, listed, among.2 positive, d_there, by rw [is]; rfl⟩⟩⟩
    rw [listed] at listed'; cases listed'
    rw [among.2 positive] at at_'; cases at_'
    cases (show (r.seen state.objects)[address]? = _ from d_there).symm.trans there'
    simpa [List.lookup] using name'
  refine Calls.right (function := function% "rests_on (Environment, int, list<Term>, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
  have low : list < state.objects.length := (List.getElem?_eq_some_iff.mp there).1
  have record_low : r.record < state.objects.length := (List.getElem?_eq_some_iff.mp record_there).1
  have old : Old r.own state.objects := fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among
  have ended : ∀ (wide : Bool) (itself : List Int) (_ : 0 < id → (wide = true ↔ own = true ∨ r.Fails state.objects id)) (_ : ∀ x, x ∈ itself ↔ wide = true ∧ x = id) (more : List Object) (value : Value) (_ : Ints (fun x => x ∈ itself ∨ ∃ used, Uses terms used ∧ rests.Finds used x) (r.seen (state.objects ++ more)) value) locals,
      Calls (checking depth) (key% "set (list<int>, map<int, list<int>>, int) -> ø") [value, .object r.axioms.1, .int id] (State.mk locals state.globals (state.objects ++ more) state.world)
        (Right fun _ after => Rested world r rests terms id own state after) := by
    rintro wide itself wide_is itself_is more _ ⟨ints, ⟨place, rfl, placed⟩, ints_are⟩ locals
    have grown : Goes world (r.exactly rests) state (State.mk locals state.globals (state.objects ++ more) state.world) :=
      have went := Enrolled.grows (state := State.mk locals state.globals state.objects state.world) h more rfl
      ⟨went.globals, went.output, went.sees, went.enrolled⟩
    obtain ⟨_, reads, same⟩ := grown.enrolled.facts .axioms
    rw [show _ = rests from same] at reads
    obtain ⟨keys, values, mapped, -⟩ := _root_.id reads
    refine (places_set depth (.object place) id _ (by exact mapped)).rightly ?_
    rintro _ ⟨_, _, _, _⟩ ⟨⟨-, globals_, output, count, apart⟩, keys', values', mapped', entered⟩
    have changed : ∀ address, address ∉ r.places .axioms → _ := fun address outside => apart address fun among => outside (by simp [Roll.places, spread] at among ⊢; exact .inr among)
    have went : Goes world (r.keeping fun now => rests.Noted id ⟨Uses terms, wide = true⟩ now) _ _ := ⟨globals_, output, by have same := Roll.seen_same .axioms count changed; show Sees (r.seen _) (r.seen _); rw [← same]; exact fun there _ => there,
      grown.enrolled.kept_again count changed ⟨_, reads.entered (fun there _ => there) mapped mapped' entered placed, fun other apart => by simp [apart], fun last => by simp only [if_true, ints_are, itself_is]⟩⟩
    have went := grown.on went
    have log_low := (List.getElem?_eq_some_iff.mp listed).1
    have log_same := (changed r.log fun among => by have := h.single .axioms .log r.log among (by simp [Roll.places]); cases this).trans (List.getElem?_append_left log_low)
    refine ⟨wide, fun positive => (wide_is positive).trans (or_congr_right ⟨fun ⟨items, address, fields, a, b, c, d⟩ => ⟨items, address, fields, log_same.trans a, b, went.sees c (by nofun), d⟩, fun ⟨items, address, fields, a, b, c, d⟩ => ?_⟩), went⟩
    have a := log_same.symm.trans a
    rw [listed] at a; cases a
    obtain ⟨_, -, ⟨address', name, levels, type, kind, same, there', -⟩, -⟩ := logged id (.object address) (by omega) b
    cases same
    cases (show (r.seen _)[address]? = _ from went.sees there' (by nofun)).symm.trans c
    exact ⟨logs, address, _, listed, b, there', d⟩
  cases own
  case' false =>
    straight [part, is.log]
    onward declaration_list_item id _ (by exact listed)
    rintro d _ ⟨rfl, d_in⟩
    obtain ⟨address, name, levels, type, kind, rfl, d_there, named⟩ := fails d d_in
    have d_part := part_is ((hide_sees : Sees (r.seen state.objects) state.objects) d_there (by nofun))
    have failing : Gives exported (key% "FAIL_WORD () -> text") [] (.text "Fail") := by word_does []
    straight [d_part, ↓failing.calls, ↓(same_texts _ _).calls]
    refine ⟨fun same => ?same, fun differs => ?differs⟩
  case' same =>
    obtain ⟨wide, itself, wide_is, itself_is, first_⟩ : ∃ (wide : Bool) (itself : List Int), (0 < id → (wide = true ↔ false = true ∨ r.Fails state.objects id)) ∧ (∀ x, x ∈ itself ↔ wide = true ∧ x = id) ∧ Object.list [Value.int id] = .list (itself.map .int) := ⟨true, [id], fun positive => ⟨fun _ => .inr ((named positive).mpr same), fun _ => rfl⟩, by simp, rfl⟩
    rw [first_]
  case' differs =>
    obtain ⟨wide, itself, wide_is, itself_is, first_⟩ : ∃ (wide : Bool) (itself : List Int), (0 < id → (wide = true ↔ false = true ∨ r.Fails state.objects id)) ∧ (∀ x, x ∈ itself ↔ wide = true ∧ x = id) ∧ Object.list [] = .list (itself.map .int) := ⟨false, [], fun positive => ⟨nofun, fun is => is.elim nofun fun is => absurd ((named positive).mp is) differs⟩, by simp, rfl⟩
    rw [first_]
  case' true => straight []
  case' true =>
    obtain ⟨wide, itself, wide_is, itself_is, first_⟩ : ∃ (wide : Bool) (itself : List Int), (0 < id → (wide = true ↔ true = true ∨ r.Fails state.objects id)) ∧ (∀ x, x ∈ itself ↔ wide = true ∧ x = id) ∧ Object.list [Value.int id] = .list (itself.map .int) := ⟨true, [id], fun _ => ⟨fun _ => .inl rfl, fun _ => rfl⟩, by simp, rfl⟩
    rw [first_]
  all_goals
    onward constants_all depth _ (by exact kept _ there) (by exact tells.later _)
    rintro _ _ ⟨more, rfl, items, ⟨found, rfl, found_there⟩, each, all⟩
    rw [hide_nothing] at found_there each all
    straight []
    onward rests_joined depth (state := State.mk _ _ _ _) (own := nothing) Old.nothing (fun place _ group => ∃ item used, items[place]? = some item ∧ Uses terms used ∧ Named (state.objects ++ [Object.list (itself.map .int)] ++ more) used item ∧ ∃ ints : List Int, group = ints.map .int ∧ ∀ x, x ∈ ints ↔ rests.Finds used x) (fun _ is => is) (by exact found_there)
      (fun less _ place item item_is now own' _ _ old' sees => by
        rw [hide_nothing] at sees
        obtain ⟨used, named_, uses⟩ := each item (List.mem_of_getElem? item_is)
        refine Calls.right (function := function_of% "λ (fn λ<Environment>, Term) -> list<int>" ∈ "rests_on (Environment, int, list<Term>, bool) -> int") (by known) (by known) (by rfl) fun depth _ => ?_
        straight []
        onward named_id_of _ (by exact Sees.then sees hide_sees) named_
        rintro _ _ ⟨rfl, rfl⟩
        straight []
        ending resting_is depth used _ (by exact old') (by exact keeping.later (Sees.then (by simp only [List.append_assoc]; exact Sees.more _) sees))
        rintro _ _ ⟨more', rfl, ints, items', means⟩
        exact ⟨more', rfl, _, items', item, used, item_is, uses, named_, ints, rfl, means⟩)
    rintro _ _ ⟨more', rfl, lists, groups, rfl, lists_there, long, group_is⟩
    rw [hide_nothing] at lists_there
    obtain ⟨ints, flat, ints_are⟩ := flat_ints fun group among => let ⟨place, is⟩ := List.mem_iff_getElem?.mp among; let ⟨_, _, _, _, _, ints, same, _⟩ := group_is place group is; ⟨ints, same⟩
    rw [flat] at lists_there
    straight []
    onward int_list_joined _ (show (state.objects ++ [Object.list (itself.map .int)] ++ more ++ more')[state.objects.length]? = some (.list (itself.map .int)) by simp) (by exact lists_there)
    rintro _ _ ⟨more'', joined, rfl, rfl, -, joined_there⟩
    rw [← List.map_append] at joined_there
    straight []
    onward unique_ints (own := r.own) _ (by simp only [List.append_assoc]; exact old.longer _) (by exact joined_there)
    rintro value ⟨locals, _, objects, _⟩ ⟨more3, after_is, uniques⟩
    obtain ⟨all_more, objects_are⟩ : ∃ all_more, objects = state.objects ++ all_more := ⟨[Object.list (itself.map .int)] ++ more ++ more' ++ more'' ++ more3, by simpa using congrArg State.objects after_is⟩
    cases after_is
    simp only at objects_are uniques
    rw [objects_are] at uniques ⊢
    have part := part_is (kept all_more record_there)
    straight [part, is.axioms]
    have uniq : Ints (fun x => x ∈ itself ∨ ∃ used, Uses terms used ∧ rests.Finds used x) (r.seen (state.objects ++ all_more)) value := by
      obtain ⟨uniques, there, are⟩ := uniques
      refine ⟨uniques, there, fun x => ?_⟩
      refine (are x).trans (List.mem_append.trans ?_)
      show _ ∨ x ∈ ints ↔ _; rw [ints_are]
      refine or_congr Iff.rfl ⟨fun ⟨group, among, inside⟩ => ?_, fun ⟨used, uses, finds⟩ => ?_⟩
      · obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
        obtain ⟨item, used, -, uses, -, ints, rfl, means⟩ := group_is place group at_
        exact ⟨used, uses, (means x).mp (by simpa using inside)⟩
      · obtain ⟨item, inside, named_⟩ := all used uses
        obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp inside
        have low' : place < groups.length := by rw [long]; exact (List.getElem?_eq_some_iff.mp at_).1
        obtain ⟨item', used', at_', -, named', ints, group_, means⟩ := group_is place _ (List.getElem?_eq_getElem low')
        rw [at_] at at_'; cases at_'
        obtain rfl := named_.once named'
        exact ⟨_, List.getElem_mem low', by rw [group_]; simpa using (means x).mpr finds⟩
    onward (ended wide itself wide_is itself_is all_more value uniq _).keeps
    rintro _ ⟨_, _, _, _⟩ ⟨noting, rfl⟩
    straight []
    obtain ⟨wide, is, went⟩ := noting
    exact ⟨wide, is, went.globals, went.output, went.sees, went.enrolled⟩
rests_on rests_on_is
end Language.Kernel
