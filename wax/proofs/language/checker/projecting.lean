/- A field of a value of a type of one case: the facts of the type, its case, and the field out of the value the case made. -/
import endings
import opening
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

list_reads family_list "BlockType"
list_reads written_list "WrittenCase"
theorem Each.item {objects : List Object} {α : Type} {holds : α → Value → Prop} {all : List α} {value : Value} (h : Each objects holds all value) : ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧ items.length = all.length ∧
    ∀ (place : Nat) item, items[place]? = some item → ∃ one, all[place]? = some one ∧ holds one item := by
  obtain ⟨address, items, rfl, there, long, each⟩ := h
  refine ⟨address, items, rfl, there, long, fun place item at_ => ?_⟩
  have within := long ▸ (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨other, at', holds⟩ := each place _ (List.getElem?_eq_getElem within)
  cases at_.symm.trans at'
  exact ⟨_, List.getElem?_eq_getElem within, holds⟩

theorem Begins.item {objects : List Object} {α : Type} {holds : α → Value → Prop} {all : List α} {value : Value} (h : Begins objects holds all value) : ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧ all.length ≤ items.length ∧
    ∀ (place : Nat) item, items[place]? = some item → ∀ one, all[place]? = some one → holds one item := by
  obtain ⟨address, items, rfl, there, long, each⟩ := h
  refine ⟨address, items, rfl, there, long, fun place item at_ one is => ?_⟩
  obtain ⟨other, at', holds⟩ := each place one is
  cases at_.symm.trans at'
  exact holds

/-- Where a type stands in its block: 0, or the first place whose type has its id. -/
def PlacedType (block : Block) (id : Int) (place : Int) : Prop := (place = 0 ∧ (id ≠ 0 → ∀ (index : Nat) family, block.families[index]? = some family → family.id ≠ id)) ∨ ∃ (index : Nat) (family : Family), place = index + 1 ∧ id ≠ 0 ∧ block.families[index]? = some family ∧ family.id = id ∧ ∀ before < index, ∀ other, block.families[before]? = some other → other.id ≠ id
open Classical in
theorem type_place_is {block : Block} {id : Int} {value x : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (says : Blocks seen block value) (hx : Named seen id x) :
    Calls exported (key% "type_place (InductiveFacts, Term) -> int") [value, x] state (Right fun value after => after = state ∧ ∃ place, value = .int place ∧ PlacedType block id place) := by
  obtain ⟨address, fields, written, levels, families, constants, indices, counts, ids, rfl, there, -, -, -, -, types_is, constants_there, -⟩ := says
  obtain ⟨list, items, rfl, listed, long, each⟩ := constants_there.item
  have part := part_is (sees there (by nofun))
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part, types_is]
  refine (term_list_sought (fun place => id ≠ 0 ∧ ∃ family, block.families[place]? = some family ∧ family.id = id) (State.mk _ _ _ _) (by exact sees listed (by nofun)) ?_).ends_so ?_
  · intro done item locals at_
    obtain ⟨family, family_at, named⟩ := each done item at_
    obtain ⟨levels, held⟩ := Named.is.mp named
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine (is_constant_of (State.mk _ _ _ _) (by exact sees) held hx).ends_so ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, _, rfl, decide_eq_true_iff.trans ⟨fun ⟨_, same, real⟩ => ⟨real, family, family_at, by injection same⟩, fun ⟨real, _, at', is⟩ => by cases family_at.symm.trans at'; exact ⟨levels, by rw [is], real⟩⟩⟩
  rintro _ _ ⟨rfl, ⟨rfl, none⟩ | ⟨place, rfl, -, ⟨real, family, at_, is⟩, none⟩⟩
  · exact ⟨rfl, _, rfl, .inl ⟨rfl, fun real index family at_ is => none index (long ▸ (List.getElem?_eq_some_iff.mp at_).1) ⟨real, family, at_, is⟩⟩⟩
  · exact ⟨rfl, _, rfl, .inr ⟨place, family, rfl, real, at_, is, fun before low other other_at same => none before low ⟨real, other, other_at, same⟩⟩⟩
rests_on type_place_is

theorem find_first {α : Type} {test : α → Bool} {one : α} : ∀ {all : List α} {place : Nat}, all[place]? = some one → test one = true → (∀ before < place, ∀ other, all[before]? = some other → test other = false) → all.find? test = some one
  | [], _, at_, _, _ => by simp at at_
  | first :: rest, 0, at_, is, _ => by simp at at_; subst at_; simp [is]
  | first :: rest, place + 1, at_, is, others => by
    rw [List.find?_cons, others 0 (by omega) first rfl]
    exact find_first (all := rest) (by simpa using at_) is fun before low other other_at => others (before + 1) (by omega) other (by simpa using other_at)
/-- The facts of a type of one case. -/
def One (world : World) (id : Int) (objects : List Object) (value : Value) : Prop := id ≠ 0 ∧ ∃ block case family, ∃ place : Nat, world.block id = some block ∧ Blocks objects block value ∧ block.families[place]? = some family ∧
  family.id = id ∧ family.indices = 0 ∧ family.cases = [case] ∧ ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id
theorem One.single {id : Int} {objects : List Object} {value : Value} {block : Block} {case : Case} {family : Family} {place : Nat} (known : world.block id = some block) (at_ : block.families[place]? = some family) (is : family.id = id) (none : family.indices = 0)
    (cases_are : family.cases = [case]) (first : ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id) :
    world.single id = some ⟨block.parameters, case.id, case.fields, block.levels, case.type, block.plain⟩ := by
  obtain ⟨own, indices, cases_⟩ := family
  cases none; cases cases_are
  simp only [World.single, known, Option.bind_some, Block.single, find_first (test := (·.id = id)) at_ (by simpa using is) (fun before low other at' => by simpa using first before low other at')]

optional_words facts "InductiveFacts"
theorem inductive_facts_is (depth : Nat) {environment x : Value} {term : Term} {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (hx : Held seen term x) :
    Calls (checking depth) (key% "inductive_facts (Environment, Term) -> InductiveFacts?") [environment, x] state (Right fun value after => after = state ∧ (value = .nothing ∨ (∃ declared, world.declared term.id = some declared) ∧ ∃ block, world.block term.id = some block ∧ Blocks seen block value)) := by
  refine Calls.right (function := function% "inductive_facts (Environment, Term) -> InductiveFacts?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward constant_id_of _ (by exact shows.sees) hx
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward declared_at_founds depth term.id _ (by exact shows) h
  rintro value _ ⟨rfl, rfl | ⟨declared, known, says, founds⟩⟩
  · straight [↓declaration_absent.calls]
  obtain ⟨address, name, levels, type, kind, rfl, there, each, -⟩ := founds
  obtain ⟨_, _, _, _, _, same, there', -, -, kinded⟩ := says
  cases same
  cases there.symm.trans there'
  straight [↓(declaration_there _).calls, part_is (shows.sees there (by nofun)), List.lookup]
  obtain ⟨name_, type_, kind_⟩ := declared
  cases kinded with
  | type => straight []; exact .inr ⟨⟨_, known⟩, each _ rfl⟩
  | _ => straight []
rests_on inductive_facts_is
theorem one_case_facts_is (depth : Nat) {environment x : Value} {id : Int} {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (hx : Named seen id x) :
    Calls (checking depth) (key% "one_case_facts (Environment, Term) -> InductiveFacts?") [environment, x] state (Right fun value after => after = state ∧ (value = .nothing ∨ (∃ address, value = .object address) ∧ One world id seen value)) := by
  refine Calls.right (function := function% "one_case_facts (Environment, Term) -> InductiveFacts?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  have sees : Sees seen state.objects := shows.sees
  obtain ⟨levels_, constant⟩ := Named.is.mp hx
  onward inductive_facts_is depth _ (by exact shows) h constant
  rintro value _ ⟨rfl, rfl | ⟨-, block, known, says⟩⟩
  · straight [↓facts_absent.calls]
  obtain ⟨address, fields, written, levels, families, constants, indices, counts, ids, rfl, there, block_is, block_there, levels_are, families_there, types_is, constants_there, indices_is, indices_there, rest⟩ := _root_.id says
  straight [↓(facts_there _).calls]
  onward type_place_is _ (by exact sees) says hx
  rintro _ _ ⟨rfl, place, rfl, placed⟩
  straight [↓(above _ _).calls]
  refine fun high => ?_
  rcases placed with ⟨rfl, -⟩ | ⟨index, family, rfl, real, at_, is, first⟩
  · omega
  obtain ⟨list, items, rfl, listed, long, each⟩ := families_there.item
  straight [part_is (sees there (by nofun)), block_is, part_is (sees block_there (by nofun)), List.lookup]
  onward family_list_item (index + 1) (State.mk _ _ _ _) (by exact sees listed (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((index : Int) + 1 - 1).toNat = index by omega] at item_at
  obtain ⟨other, at', address', name', type', cases', rfl, there', -, cases_there⟩ := each _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list', items', rfl, listed', long', -⟩ := cases_there.item
  straight [part_is (sees there' (by nofun)), List.lookup]
  refine (written_list_count _ (by exact sees listed' (by nofun)) _).mpr ?_
  straight [↓(same_ints _ _).calls]
  refine fun alone => ?_
  obtain ⟨list2, items2, rfl, listed2, long2, each2⟩ := indices_there.item
  straight [part_is (sees there (by nofun)), indices_is]
  onward int_list_item (index + 1) (State.mk _ _ _ _) (by exact sees listed2 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((index : Int) + 1 - 1).toNat = index by omega] at item_at
  obtain rfl := each2 _ _ item_at _ at_
  straight [↓(same_ints _ _).calls]
  refine fun none => ?_
  obtain ⟨case, cases_are⟩ := List.length_eq_one_iff.mp (long'.symm.trans (by omega))
  exact ⟨real, block, case, family, index, known, says, at_, is, by omega, cases_are, first⟩
rests_on one_case_facts_is

/-- The place of a type in its block is the first that has its id. -/
theorem own_place_is {block : Block} {family : Family} {place : Nat} {value x : Value} {id : Int} {seen : List Object} {state : State} (sees : Sees seen state.objects) (says : Blocks seen block value) (at_ : block.families[place]? = some family) (is : family.id = id)
    (first : ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id) (real : id ≠ 0) (hx : Named seen id x) :
    Calls exported (key% "type_place (InductiveFacts, Term) -> int") [value, x] state (Right fun value after => after = state ∧ value = .int (place + 1)) := by
  refine (type_place_is state sees says hx).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨rfl, where_, rfl, ⟨rfl, never⟩ | ⟨index, other, rfl, -, other_at, same, none⟩⟩ := given
  · exact absurd is (never real place family at_)
  · rcases Nat.lt_trichotomy index place with low | rfl | high
    · exact absurd same (first index low other other_at)
    · exact ⟨rfl, rfl⟩
    · exact absurd is (none place high family at_)

/-- A case of a type as a constant at the type's levels. -/
theorem block_case_at {block : Block} {family : Family} {case : Case} {place at_case : Nat} {levels : List Level} {value x : Value} {id : Int} {state : State} (h : Stands world types s state.objects) (says : Blocks (s.seen state.objects) block value) (at_ : block.families[place]? = some family)
    (is : family.id = id) (case_at : family.cases[at_case]? = some case) (first : ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id) (real : id ≠ 0) (hx : Held (s.seen state.objects) (.constant id levels) x) :
    Calls exported (key% "block_case (InductiveFacts, Term, int) -> Term") [value, x, .int (at_case + 1)] state (Comes world types s state fun _ objects value => Held objects (.constant case.id levels) value) := by
  have own := fun locals => own_place_is (state := State.mk locals state.globals state.objects state.world) (by exact hide_sees) says at_ is first real (Named.is.mpr ⟨levels, hx⟩)
  obtain ⟨address, fields, written, block_levels, families, constants, indices, counts, ids, rfl, there, block_is, block_there, -, families_there, -, -, -, -, -, -, ids_is, ids_there, -⟩ := says
  obtain ⟨list, items, rfl, listed, -, each⟩ := families_there.item
  obtain ⟨list2, items2, rfl, listed2, -, each2⟩ := ids_there.item
  obtain ⟨shape, ⟨name, list3, rfl, listed3⟩, reads⟩ := hx.sight hide_sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward own _
  rintro _ _ ⟨rfl, rfl⟩
  straight [part_is (hide_sees there (by nofun)), ids_is]
  onward places_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed2 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', cases_there⟩ := each2 _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list4, items4, rfl, listed4, -, each4⟩ := cases_there.item
  straight []
  onward int_list_item (at_case + 1) (State.mk _ _ _ _) (by exact hide_sees listed4 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', rfl⟩ := each4 _ _ (item_at (by omega))
  rw [show ((at_case : Int) + 1 - 1).toNat = at_case by omega] at at'
  cases case_at.symm.trans at'
  straight [part_is (hide_sees there (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward family_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  obtain ⟨other, at', address5, name5, type5, cases5, rfl, there5, -, cases_there⟩ := each _ _ item_at
  cases at_.symm.trans at'
  obtain ⟨list6, items6, rfl, listed6, -, each6⟩ := cases_there.item
  straight [part_is (hide_sees there5 (by nofun)), List.lookup]
  onward written_list_item (at_case + 1) (State.mk _ _ _ _) (by exact hide_sees listed6 (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', address7, name7, type7, rfl, there7, -⟩ := each6 _ _ (item_at (by omega))
  rw [show ((at_case : Int) + 1 - 1).toNat = at_case by omega] at at'
  cases case_at.symm.trans at'
  have levels_is : ∀ locals, Calls exported (key% "constant_levels (Term) -> list<Level>") [x] ⟨locals, state.globals, state.objects, state.world⟩ (Right fun value after => after = ⟨locals, state.globals, state.objects, state.world⟩ ∧ value = .object list3) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  straight [part_is (hide_sees there7 (by nofun)), List.lookup]
  onward levels_is _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  ending Stands.makes (state := State.mk _ _ _ _) (by exact h) (constant_made (levels := levels) case.id name7 _ ⟨_, rfl, by exact listed3⟩) fun sees held => held.seen sees
  rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
  exact ⟨types1, _, rfl, since1, held1⟩
/-- The one case of a type as a constant. -/
theorem block_case_comes {block : Block} {family : Family} {case : Case} {place : Nat} {value x : Value} {id : Int} {state : State} (h : Stands world types s state.objects) (says : Blocks (s.seen state.objects) block value) (at_ : block.families[place]? = some family)
    (is : family.id = id) (cases_are : family.cases = [case]) (first : ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id) (real : id ≠ 0) (hx : Named (s.seen state.objects) id x) :
    Calls exported (key% "block_case (InductiveFacts, Term, int) -> Term") [value, x, .int 1] state (Comes world types s state fun _ objects value => Named objects case.id value) := by
  obtain ⟨levels, held⟩ := Named.is.mp hx
  refine (block_case_at (at_case := 0) h says at_ is (by rw [cases_are]; rfl) first real held).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨types', objects', rfl, since, held⟩ := given
  exact ⟨types', objects', rfl, since, Named.is.mpr ⟨levels, held⟩⟩
rests_on block_case_comes

/-- The field at its place of the value its one case made. -/
theorem field_computes {single : Single} {owner : Int} {field : Int} {made of value : Term} (known : world.single owner = some single) (low : 0 < field) (counts : (made.arguments.length : Int) = single.parameters + single.fields) (leads : made.head.is single.case)
    (at_ : made.arguments[(single.parameters + field - 1).toNat]? = some value) (computes : Computes world types of made) : Computes world types (.projection owner field of) value := by
  obtain ⟨levels, whole⟩ := leads.whole
  refine ⟨?_, (made.heads computes.2).2 value (List.mem_of_getElem? at_), .of_part (part := of) (.then (fun _ held => .named (made.taken_apart ▸ frees_applied.mpr (.inr ⟨value, List.mem_of_getElem? at_, held⟩))) computes.3) fun _ at_ => at_, fun idle => absurd idle id⟩
  obtain ⟨place, rfl⟩ : ∃ place : Nat, field = place + 1 := ⟨(field - 1).toNat, by omega⟩
  rw [show ((single.parameters : Int) + (place + 1) - 1).toNat = single.parameters + place by omega] at at_
  refine .past (next := .projection owner (place + 1) made) (fun id at_ => (Term.Within.of_part (part := of) (term := .projection owner (place + 1) of) computes.3 (fun _ at_ => at_) id at_)) (.projection computes.1) ?_
  rw [whole, ← List.take_append_drop single.parameters made.arguments]
  exact .field known (by simp; omega) (by simp; omega) (by rw [List.getElem?_drop]; exact at_)
theorem field_of_comes (depth : Nat) (whole : world.Whole) (less : Below world depth) : Projects world depth := by
  intro types s state owner field of x y h shares named hy low fits
  have none : Since world types s state.objects types state.objects := .here h
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  refine Calls.right (function := function% "field_of (Checker, Term, int, Term) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [fields, Site.fields, List.lookup]
  onward one_case_facts_is depth _ (by exact h.shows) h.tells named
  rintro value _ ⟨rfl, rfl | ⟨⟨address, rfl⟩, real, block, case, family, place, known, says, at_, is, indices_none, cases_are, first⟩⟩
  · straight [↓facts_absent.calls]
    exact ⟨types, none, .inl rfl⟩
  have single := One.single (objects := []) (value := .nothing) known at_ is indices_none cases_are first
  obtain ⟨address', record, written, levels, families, constants, indices, counts, ids, same, there, block_is, block_there, -, families_there, types_is, constants_there, -, -, counts_is, counts_there, -⟩ := _root_.id says
  cases same
  straight [↓(facts_there _).calls, part_is (hide_sees there (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy) fits
  rintro first_ _ ⟨types1, objects1, rfl, since1, result, held1, computes1⟩
  straight []
  onward as_case_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) whole (by exact held1) computes1.2
  rintro made _ ⟨types2, objects2, rfl, since2, last, held2, computes2⟩
  have since := since1.then since2
  have computes := (computes1.since since2).then computes2
  straight []
  onward block_case_comes (state := State.mk _ _ _ _) (by exact since.stands) (says.seen since.sees) at_ is cases_are first real (named.seen since.sees)
  rintro constant_ _ ⟨types3, objects3, rfl, since3, held3⟩
  have since' := since.then since3
  have there' := since'.sees there (by nofun)
  straight [part_is (hide_sees there' (by nofun)), counts_is]
  onward own_place_is (state := State.mk _ _ _ _) (by exact hide_sees) (says.seen since'.sees) at_ is first real (named.seen since'.sees)
  rintro _ _ ⟨rfl, rfl⟩
  obtain ⟨list, items, rfl, listed, -, each⟩ := counts_there.item
  straight []
  onward places_list_item (place + 1) (State.mk _ _ _ _) (by exact hide_sees (since'.sees listed (by nofun)) (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  have cases_there := each _ _ item_at _ at_
  obtain ⟨list', items', rfl, listed', -, each'⟩ := cases_there.item
  straight []
  onward int_list_item 1 (State.mk _ _ _ _) (by exact hide_sees (since'.sees listed' (by nofun)) (by nofun))
  rintro item _ ⟨rfl, -, item_at⟩
  obtain ⟨other, at', rfl⟩ := each' _ _ (item_at (by omega))
  rw [cases_are] at at'; cases at'
  straight [↓(added _ _).calls]
  onward made_by_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact held2.seen since3.sees) held3
  rintro _ _ ⟨types4, objects4, rfl, since4, rfl⟩
  have since'' := since'.then since4
  straight [↓(inverted _).calls]
  refine ⟨fun _ => ⟨types4, since'', .inl rfl⟩, fun many leads => ?_⟩
  onward arguments_comes (state := State.mk _ _ _ _) (by exact since4.stands) (by exact held2.seen (since3.then since4).sees)
  rintro given _ ⟨types5, objects5, rfl, since5, all⟩
  straight [↓(added _ _).calls]
  onward all.item (block.parameters + field) (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro found _ ⟨rfl, term, term_at, held5⟩
  have computes := field_computes single low many leads term_at computes
  exact ⟨types5, _, rfl, since''.then since5, .inr ⟨held5.address, term, held5, computes.since ((since3.then since4).then since5)⟩⟩
rests_on field_of_comes
end Language.Kernel
