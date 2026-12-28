/- Declarations made together: each takes the id it was given, and the environment goes on in the world that has them all. -/
import given_ids
import declared_block
import grown
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {r : Roll}

/-- A declaration made, and what the world has with it under whatever id. -/
def Readied (objects : List Object) (one : Entry) (value : Value) : Prop := Declares objects one.1 value ∧ ∀ (world : World) id, Founds (world.with id one.1 one.2) objects id value
theorem Readied.seen {objects others : List Object} {one : Entry} {value : Value} (sees : Sees objects others) (h : Readied objects one value) : Readied others one value := ⟨h.1.seen sees, fun world id => (h.2 world id).seen sees⟩

macro "together% " : term => `(key% "λ (fn λ<Environment, list<text>, (list<int>) -> list<Declaration>, bool, (Declaration) -> int>) -> list<Declaration>?")
macro "all% " name:str : term => `(variable% $name ∈ "λ (fn λ<Environment, list<text>, (list<int>) -> list<Declaration>, bool, (Declaration) -> int>) -> list<Declaration>?")
macro "asked% " name:str : term => `(variable% $name ∈ "declared_together (Environment, list<text>, (list<int>) -> list<Declaration>, (Declaration) -> int, bool) -> list<Declaration>")

/-- The first so many of these ids follow one another after all that were given, and are the last given now. -/
def World.Next (world : World) (ids : List Int) (added : List (Int × Entry)) (count : Nat) : Prop := (world.grown (added.take count)).given = world.given + count ∧ ∀ (place : Nat) id, place < count → ids[place]? = some id → id = world.given + place + 1
/-- What declarations made together leave: each took an id that was free or its promise's, and the environment goes on in the world with all of them. -/
def Together (core : Bool) (world : World) (r : Roll) (names : List String) (says : List Int → List Entry → List Object → Value → Prop) (state : State) (value : Value) (after : State) : Prop :=
  ∃ (ids : List Int) (entries : List Entry), ids.length = names.length ∧ entries.length = ids.length ∧ says ids entries (r.seen after.objects) value ∧ world.Opens (ids.zip entries) ∧ (core = true → world.Next ids (ids.zip entries) entries.length) ∧ Goes (world.grown (ids.zip entries)) r state after

/-- What each declaration's check may know of the world that has it and those before it. -/
def Grants (core : Bool) (world : World) (names : List String) (says : List Int → List Entry → List Object → Value → Prop) (lets : World → Declared → Prop) : Prop := ∀ (ids : List Int) (entries : List Entry) (objects : List Object) (value : Value) (done : Nat) (entry : Entry),
  ids.length = names.length → says ids entries objects value → entries[done]? = some entry → world.Opens ((ids.zip entries).take (done + 1)) → (core = true → world.Next ids (ids.zip entries) (done + 1)) → lets (world.grown ((ids.zip entries).take (done + 1))) entry.1

/-- The attempt itself. -/
theorem together_attempt (depth : Nat) (core : Bool) {names : List String} {list : Nat} {made checked : String} {making checking_ : List (String × Value)} {says : List Int → List Entry → List Object → Value → Prop} {lets : World → Declared → Prop} {state : State}
    (seen : ∀ {ids entries objects others value}, Sees objects others → says ids entries objects value → says ids entries others value) (h : Enrolled world r state.objects) (named : (r.seen state.objects)[list]? = some (.list (names.map .text)))
    (makes : ∀ less, less < depth → ∀ (now : State) (ids : List Int) (given : Nat), Goes world r state now → ids.length = names.length → (r.waits = false → ∀ id ∈ ids, world.declared id = none) → (r.seen now.objects)[given]? = some (.list (ids.map .int)) → Calls (checking less) made [.object given] now
      (Right fun value after => ∃ objects', after = { now with objects := objects' } ∧ Sees now.objects objects' ∧ ∃ entries items, Items (r.seen objects') items value ∧ Paired (Readied (r.seen objects')) entries items ∧ says ids entries (r.seen objects') value) making)
    (granted : Grants core world names says lets)
    (checks : ∀ less, less < depth → ∀ (world : World) (now : State) (declared : Declared) (d : Value), lets world declared → Goes world r state now → Declares (r.seen now.objects) declared d → Calls (checking less) checked [d] now (Right fun _ after => Goes world r now after) checking_) :
    Calls (checking depth) (together%) [] state (Right (Together core world r names says state))
      [(asked% "e", .object r.record), (asked% "names", .object list), (asked% "made", .function made making), (asked% "core", .truth core), (asked% "checked", .function checked checking_)] := by
  obtain ⟨locals0, globals, objects, output⟩ := state
  refine Calls.right (function := function% "λ (fn λ<Environment, list<text>, (list<int>) -> list<Declaration>, bool, (Declaration) -> int>) -> list<Declaration>?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward ids_given_is depth (State.mk _ _ _ _) (by exact h) (by exact hide_sees named (by nofun))
  rintro _ _ ⟨ids, more1, rfl, ids_long, ids_new, rfl⟩
  have grown := h.grows (state := State.mk locals0 globals objects output) (.list (ids.map .int) :: more1) rfl
  have ids_there : (r.seen (objects ++ .list (ids.map .int) :: more1))[objects.length]? = some (.list (ids.map .int)) := by
    rw [Roll.seen, hide_more fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among, List.getElem?_append_right (by simp [hide])]; simp [hide]
  straight []
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  onward makes depth (by omega) (State.mk _ globals (objects ++ .list (ids.map .int) :: more1) output) ids objects.length (by exact ⟨rfl, rfl, grown.sees, grown.enrolled⟩) ids_long ids_new ids_there
  rintro value _ ⟨objects2, rfl, sees2, entries, items, ⟨declarations, rfl, listed⟩, paired, told⟩
  have went := grown.enrolled.unchanged (state := State.mk locals0 globals _ output) (after := State.mk locals0 globals objects2 output) sees2 rfl rfl
  have so_far := grown.then went
  have ids_there := went.sees ids_there (by nofun)
  straight []
  refine (declaration_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  straight []
  refine (text_list_count _ (by exact hide_sees ((grown.then went).sees named (by nofun)) (by nofun)) _).mpr ?_
  have differs (one other : Int) : Gives exported (key% "!= (int, int) -> bool") [.int one, .int other] (.truth (one ≠ other)) := by word_does []
  straight [↓(differs _ _).calls]
  refine ⟨fun _ => ⟨raises_never (by rfl), by easily⟩, fun as_many => ?_⟩
  replace as_many : items.length = names.length := by omega
  refine (declaration_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.times (fun done now => now.read (all% "ids") = some (.object objects.length) ∧ now.read (all% "declarations") = some (.object declarations) ∧ now.read (all% "first·") = some (.int 1) ∧
      now.read (asked% "e") = some (.object r.record) ∧ now.read (asked% "core") = some (.truth core) ∧ now.read (asked% "checked") = some (.function checked checking_) ∧ done ≤ ids.length ∧
      Sees (r.seen objects2) (r.seen now.objects) ∧ world.Opens ((ids.zip entries).take done) ∧ (core = true → world.Next ids (ids.zip entries) done) ∧ Goes (world.grown ((ids.zip entries).take done)) r (State.mk locals0 globals objects output) now) items.length (by omega) ?_
    ⟨by reads, by reads, by reads, by reads, by reads, by reads, by omega, fun is _ => is, by simp [World.Opens], fun _ => ⟨by simp [World.grown], by omega⟩, by exact ⟨so_far.globals, so_far.output, so_far.sees, so_far.enrolled⟩⟩ ?_
  · rintro done ⟨locals, _, objects4, _⟩ within ⟨ids_is, declarations_is, first_is, e_is, core_is, checked_is, few, sees4, opens, next, ⟨rfl, rfl, sees_, enrolled⟩⟩
    have ids_reads : ∀ objects globals world, (State.mk locals globals objects world).read (all% "ids") = some (.object _) := fun _ _ _ => ids_is
    have declarations_reads : ∀ objects globals world, (State.mk locals globals objects world).read (all% "declarations") = some (.object declarations) := fun _ _ _ => declarations_is
    have first_reads : ∀ objects globals world, (State.mk locals globals objects world).read (all% "first·") = some (.int 1) := fun _ _ _ => first_is
    have e_reads : ∀ objects globals world, (State.mk locals globals objects world).read (asked% "e") = some (.object r.record) := fun _ _ _ => e_is
    have core_reads : ∀ objects globals world, (State.mk locals globals objects world).read (asked% "core") = some (.truth core) := fun _ _ _ => core_is
    have checked_reads : ∀ objects globals world, (State.mk locals globals objects world).read (asked% "checked") = some (.function checked checking_) := fun _ _ _ => checked_is
    turning [ids_is, declarations_is, first_is, e_is, core_is, checked_is, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward declaration_list_item _ _ (by exact hide_sees (sees4 listed (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((1 : Int) + (done + 1) - 1 - 1).toNat = done by omega] at item_at
    obtain ⟨entry, entry_at⟩ : ∃ entry, entries[done]? = some entry := ⟨_, List.getElem?_eq_getElem (by rw [← paired.1]; exact within)⟩
    obtain ⟨item', item_is, readied⟩ := paired.2 done _ entry_at
    cases item_at.symm.trans item_is
    have readied := readied.seen sees4
    turning [ids_reads, declarations_reads, first_reads, e_reads, core_reads, checked_reads, read_made, write_made]
    onward (added_is depth core (block := entry.2) (State.mk _ _ _ _) (by exact enrolled) (by exact readied.1) (by exact fun id => readied.2 _ id)).keeps
    rintro _ ⟨_, _, objects5, _⟩ ⟨⟨id, rfl, nonzero, last_id, free, goes⟩, rfl⟩
    obtain ⟨globals_are, output_is, sees5, enrolled5⟩ := goes
    dsimp only [State.write] at globals_are output_is
    subst globals_are output_is
    turning [ids_reads, declarations_reads, first_reads, e_reads, core_reads, checked_reads, read_made, write_made]
    onward int_list_item _ _ (by exact hide_sees (sees5 (sees4 ids_there (by nofun)) (by nofun)) (by nofun))
    rintro given _ ⟨rfl, -, given_at⟩
    have given_at := given_at (by omega)
    rw [show ((1 : Int) + (done + 1) - 1 - 1).toNat = done by omega, List.getElem?_map] at given_at
    obtain ⟨given, id_at, rfl⟩ := Option.map_eq_some_iff.mp given_at
    turning [↓(differ _ _).calls]
    refine ⟨fun _ => ⟨raises_never (by rfl), by easily⟩, fun same => ?_⟩
    obtain rfl : id = given := by simpa using same
    turning [ids_reads, declarations_reads, first_reads, e_reads, core_reads, checked_reads, read_made, write_made]
    onward declaration_list_item _ _ (by exact hide_sees (sees5 (sees4 listed (by nofun)) (by nofun)) (by nofun))
    rintro again _ ⟨rfl, -, again_at⟩
    have again_at := again_at (by omega)
    rw [show ((1 : Int) + (done + 1) - 1 - 1).toNat = done by omega] at again_at
    cases item_at.symm.trans again_at
    turning [ids_reads, declarations_reads, first_reads, e_reads, core_reads, checked_reads, read_made, write_made]
    have here : (ids.zip entries)[done]? = some (id, entry) := by simp [List.getElem?_zip_eq_some, id_at, entry_at]
    have last : (ids.zip entries).take (done + 1) = (ids.zip entries).take done ++ [(id, entry)] := by rw [List.take_add_one, here]; rfl
    have long : ((ids.zip entries).take done).length = done := by have := (List.getElem?_eq_some_iff.mp here).1; simp only [List.length_take]; omega
    have opens' : world.Opens ((ids.zip entries).take (done + 1)) := by
      intro place one is
      rw [last] at is ⊢
      rcases Nat.lt_or_ge place done with low | high
      · rw [List.getElem?_append_left (by omega)] at is
        rw [List.take_append_of_le_length (by omega)]; exact opens place one is
      · rw [List.getElem?_append_right (by omega), long] at is
        obtain rfl : place = done := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at is; subst is
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]; exact ⟨nonzero, free⟩
    have next' : core = true → world.Next ids (ids.zip entries) (done + 1) := fun told => by
      obtain ⟨given_is, all⟩ := next told
      have id_is := last_id told
      rw [given_is] at id_is
      refine ⟨by rw [last, World.grown_one]; simp only [World.with, given_is, id_is]; omega, fun place other low is => ?_⟩
      rcases Nat.lt_or_ge place done with before | high
      · exact all place other before is
      · obtain rfl : place = done := by omega
        rw [id_at] at is; cases is; omega
    refine ⟨checked, checking_, ⟨rfl, rfl⟩, ?_⟩
    onward (checks depth (by omega) _ (State.mk _ _ _ _) entry.1 item (by have := granted ids entries _ _ done entry ids_long told entry_at opens' next'; rw [last, World.grown_one] at this; exact this) (by exact ⟨rfl, rfl, Sees.then sees_ sees5, enrolled5⟩) (by exact readied.1.seen sees5)).keeps
    rintro _ ⟨_, _, objects6, _⟩ ⟨goes, rfl⟩
    obtain ⟨globals_are, output_is, sees6, enrolled6⟩ := goes
    dsimp only [State.write] at globals_are output_is
    subst globals_are output_is
    turning [ids_reads, declarations_reads, first_reads, e_reads, core_reads, checked_reads, read_made, write_made]
    refine ⟨⟨by have := (List.getElem?_eq_some_iff.mp id_at).1; omega, Sees.then sees4 (Sees.then sees5 sees6), opens', next', ?_⟩, by rfl⟩
    rw [last, World.grown_one]; exact ⟨rfl, rfl, Sees.then sees_ (Sees.then sees5 sees6), enrolled6⟩
  · rintro ⟨locals, _, objects4, _⟩ ⟨ids_is, declarations_is, first_is, e_is, core_is, checked_is, few, sees4, opens, next, ⟨rfl, rfl, sees_, enrolled⟩⟩
    have whole : (ids.zip entries).take items.length = ids.zip entries := List.take_of_length_le (by rw [List.length_zip, paired.1]; exact Nat.min_le_right _ _)
    rw [whole] at opens enrolled
    turning [declarations_is]
    exact ⟨ids, entries, ids_long, by have := paired.1; omega, seen sees4 told, opens, fun is => paired.1 ▸ next is, rfl, rfl, sees_, enrolled⟩
rests_on together_attempt

/-- Declarations made together become part of the environment together. -/
theorem declared_together_goes (depth : Nat) (core : Bool) {names : List String} {list : Nat} {made checked : String} {making checking_ : List (String × Value)} {says : List Int → List Entry → List Object → Value → Prop} {lets : World → Declared → Prop} {state : State}
    (seen : ∀ {ids entries objects others value}, Sees objects others → says ids entries objects value → says ids entries others value) (some_ : ∀ {ids entries objects value}, says ids entries objects value → ∃ address, value = .object address)
    (h : Enrolled world r state.objects) (named : (r.seen state.objects)[list]? = some (.list (names.map .text)))
    (makes : ∀ less, less < depth → ∀ (now : State) (ids : List Int) (given : Nat), Goes world r state now → ids.length = names.length → (r.waits = false → ∀ id ∈ ids, world.declared id = none) → (r.seen now.objects)[given]? = some (.list (ids.map .int)) → Calls (checking less) made [.object given] now
      (Right fun value after => ∃ objects', after = { now with objects := objects' } ∧ Sees now.objects objects' ∧ ∃ entries items, Items (r.seen objects') items value ∧ Paired (Readied (r.seen objects')) entries items ∧ says ids entries (r.seen objects') value) making)
    (granted : Grants core world names says lets)
    (checks : ∀ less, less < depth → ∀ (world : World) (now : State) (declared : Declared) (d : Value), lets world declared → Goes world r state now → Declares (r.seen now.objects) declared d → Calls (checking less) checked [d] now (Right fun _ after => Goes world r now after) checking_) :
    Calls (checking depth) (key% "declared_together (Environment, list<text>, (list<int>) -> list<Declaration>, (Declaration) -> int, bool) -> list<Declaration>") [.object r.record, .object list, .function made making, .function checked checking_, .truth core] state
      (Right (Together core world r names says state)) := by
  have there_is (address : Nat) : Gives exported (key% "missing (list<Declaration>?) -> bool") [.object address] (.truth false) := by word_does []
  have whole_is (address : Nat) : Gives exported (key% "! (list<Declaration>?) -> list<Declaration>") [.object address] (.object address) := by word_does [↓(there_is _).calls]
  obtain ⟨locals0, globals, objects, output⟩ := state
  refine Calls.right (function := function% "declared_together (Environment, list<text>, (list<int>) -> list<Declaration>, (Declaration) -> int, bool) -> list<Declaration>") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine Calls.go (kept_if_given_is depth (gives := Together core world r names says (State.mk locals0 globals objects output)) (State.mk _ _ _ _) (by exact h) (fun ⟨_, _, _, _, is, _⟩ => some_ is) (fun ⟨ids, entries, a, b, c, d, n, e⟩ => ⟨ids, entries, a, b, c, d, n, e.globals, e.output, e.sees, e.enrolled⟩) fun less low more locals => ?_) (by easily) ?_
  · have grown := h.grows (state := State.mk locals0 globals objects output) more rfl
    refine Calls.rightly (together_attempt (says := says) (lets := lets) less core seen (by exact grown.enrolled) (by exact grown.sees named (by nofun)) (fun less' low' now ids given goes => ?_) granted (fun less' low' world now declared d told goes => checks less' (by omega) world now declared d told (grown.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩))) ?_
    · exact makes less' (by omega) now ids given (grown.then ⟨goes.globals, goes.output, goes.sees, goes.enrolled⟩)
    · rintro _ _ ⟨ids, entries, a, b, c, d, n, e⟩
      exact ⟨ids, entries, a, b, c, d, n, e.globals, e.output, Sees.then grown.sees e.sees, e.enrolled⟩
  rintro _ _ is
  obtain ⟨_, _, _, _, said, _⟩ := id is
  obtain ⟨address, rfl⟩ := some_ said
  straight [↓(whole_is _).calls]
  obtain ⟨ids, entries, a, b, c, d, n, e⟩ := is
  exact ⟨ids, entries, a, b, c, d, n, e.globals, e.output, e.sees, e.enrolled⟩
rests_on declared_together_goes
end Language.Kernel
