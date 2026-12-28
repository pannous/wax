/- A type added for a container that has none yet: `added_for` (wax/kernel/nested.wax). -/
import undone
import fielding
import texting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {objects : List Object} {nesting : Nesting} {block : WrittenBlock} {plain : List WrittenType} {done : Nat} {u : Nat} {w p : Value} {T C A : Nat}

/-! ### What changes beside -/

/-- The object at one place becomes this one. -/
theorem Beside.turned (h : Beside world types s held objects) {place : Nat} {old : Object} (among_ : (place, old) ∈ held) (object : Object) (shown : object ≠ .hidden) :
    ∃ held', Only [place] held held' ∧ (place, object) ∈ held' ∧ Since world types (s.by held) objects types (objects.set place object) ∧ Beside world types s held' (objects.set place object) := by
  refine ⟨held.map fun one => (one.1, if one.1 = place then object else one.2), ⟨fun one => if one.1 = place then object else one.2, fun one no => ite_eq_right (by simpa using no), rfl⟩,
    List.mem_map.mpr ⟨_, among_, by simp⟩, h.changes (List.mem_map_of_mem (f := (·.1)) among_) shown (by simp) fun one at_ => ?_⟩
  obtain ⟨other, among', rfl⟩ := List.mem_map.mp at_
  by_cases is : other.1 = place
  · exact .inl (by simp [is])
  · exact .inr ⟨is, by simpa [is] using among'⟩
theorem Only.within {places others : List Nat} {held held' : List (Nat × Object)} (h : Only places held held') (among_ : ∀ place ∈ places, place ∈ others) : Only others held held' :=
  let ⟨new, keeps, is⟩ := h; ⟨new, fun one no => keeps one fun yes => no (among_ _ yes), is⟩
theorem Only.by {places : List Nat} {held held' : List (Nat × Object)} (h : Only places held held') : s.by held' = s.by held := by simp only [Site.by, show held'.map (·.1) = held.map (·.1) from h.same]

/-! ### A nesting being undone -/

theorem Nesting.at_fits (whole : world.Whole) (owned : world.Owned) {id : Int} {levels : List Level} {args : List Term} {declared : Declared} (parameters : ∀ one ∈ nesting.parameters, Solid world types 0 one.2) (all : ∀ arg ∈ args, Solid world types 0 arg) (declares : world.declared id = some declared) :
    Solid world types 0 (nesting.at levels args declared) :=
  .over parameters (Solid.placed all (((((whole.types _ _ declares).anywhere types).solid (owned.founded _ _ declares)).given _ _).under args.length))
theorem Nesting.Contains.later {nesting nesting' : Nesting} {before : Hypotheses} {container : Term} (h : nesting.Contains world container) (grows : nesting.Grows before nesting') : nesting'.Contains world container := by
  obtain ⟨more, rfl, -⟩ := grows
  obtain ⟨id, levels, args, block, is, known, long, names⟩ := h
  refine ⟨id, levels, args, block, is, known, long, fun arg among key named => ?_⟩
  have := names arg among key named
  simp only [Nesting.scope, Nesting.keys, List.map_append, List.mem_append] at this ⊢
  exact this.imp_right (·.imp_right .inl)

/-- A term that names no variable of a type added, unless a parameter is that variable. -/
def Nesting.Raw (nesting : Nesting) (term : Term) : Prop := ∀ key ∈ term.frees, key ∈ nesting.added.map (·.1) → key ∈ nesting.parameters.map (·.1)
theorem Nesting.Raw.part {nesting : Nesting} {term part : Term} (raw : nesting.Raw term) (within : ∀ key, key ∈ part.frees → key ∈ term.frees) : nesting.Raw part := fun key at_ => raw key (within key at_)
/-- A type added later has a variable that was new then, so what was known before does not name it. -/
theorem Nesting.Raw.later {nesting nesting' : Nesting} {term : Term} (raw : nesting.Raw term) (known : term.Known types) (grows : nesting.Grows (typedBy types) nesting') : nesting'.Raw term := by
  obtain ⟨more, rfl, new⟩ := grows
  intro key at_ is
  rw [List.map_append] at is
  rcases List.mem_append.mp is with is | is
  · exact raw key at_ is
  · obtain ⟨one, among, rfl⟩ := List.mem_map.mp is
    obtain ⟨type, known⟩ := known _ at_
    rw [new one among] at known; cases known
theorem Nesting.Raw.read {nesting : Nesting} {body : Term} {key : Int} (raw : nesting.Raw body) (outside : key ∉ nesting.scope) : nesting.Raw (body.read key) := fun other at_ is => by
  rcases frees_placed_all at_ with at_ | ⟨value, among, at_⟩
  · exact raw other at_ is
  · obtain rfl := List.mem_singleton.mp among
    obtain rfl := List.mem_singleton.mp at_
    exact absurd (List.mem_append_right _ (List.mem_append_right _ is)) outside

/-- What stands of the block and the types added for its containers: each variable has its type's header for its type, and each added type is its container's as it is declared; of the first so many the cases are made plain. -/
structure Nesting.Stood (world : World) (types : List Term) (nesting : Nesting) (block : WrittenBlock) (plain : List WrittenType) (done : Nat) : Prop where
  parameters : ∀ one ∈ nesting.parameters, typedBy types one.1 = some one.2 ∧ Solid world types 0 one.2
  long : nesting.types.length = block.types.length
  filled : 0 < block.types.length
  headers : ∀ (place : Nat) key, nesting.types[place]? = some key → ∃ type, block.types[place]? = some type ∧ typedBy types key = some type.type
  count : plain.length = nesting.added.length
  contains : ∀ one ∈ nesting.added, Solid world types 0 one.2 ∧ nesting.Contains world one.2
  raw : ∀ one ∈ nesting.parameters ++ nesting.added, nesting.Raw one.2
  copies : ∀ (place : Nat) one type, nesting.added[place]? = some one → plain[place]? = some type → typedBy types one.1 = some type.type ∧ nesting.Copies world (typedBy types) (place < done) one.2 type
  fits : ∀ type ∈ plain, Solid world types 0 type.type ∧ ∀ case ∈ type.cases, Solid world types 0 case
  apart : nesting.keys.Nodup
/-- What stands, stands when more has its type. -/
theorem Nesting.Stood.later {objects after : List Object} {other : Site} (h : nesting.Stood world types block plain done) (since : Since world types other objects types' after) : nesting.Stood world types' block plain done where
  parameters := fun one among => (h.parameters one among).imp since.extends since.solid
  long := h.long
  filled := h.filled
  headers := fun place key at_ => let ⟨type, is, known⟩ := h.headers place key at_; ⟨type, is, since.extends known⟩
  count := h.count
  contains := fun one among => (h.contains one among).imp_left since.solid
  raw := h.raw
  copies := fun place one type at_ at_' => (h.copies place one type at_ at_').imp since.extends (·.later .here since.extends)
  fits := fun type among => (h.fits type among).imp since.solid fun cases case among => since.solid (cases case among)
  apart := h.apart
/-- One type more, for a container. -/
theorem Nesting.Stood.more {key : Int} {container : Term} {type : WrittenType} {objects after : List Object} (h : nesting.Stood world types block plain done) (since : Since world types s objects types' after) (fresh : typedBy types key = none)
    (known : typedBy types' key = some type.type) (contains : nesting.Contains world container) (fits : Solid world types 0 container) (header : Solid world types 0 type.type) (cases : ∀ case ∈ type.cases, Solid world types 0 case)
    (copies : nesting.Copies world (typedBy types) (nesting.added.length < done) container type) (raw : nesting.Raw container) :
    nesting.Grows (typedBy types) { nesting with added := nesting.added ++ [(key, container)] } ∧ ({ nesting with added := nesting.added ++ [(key, container)] } : Nesting).Stood world types' block (plain ++ [type]) done := by
  have grows : nesting.Grows (typedBy types) { nesting with added := nesting.added ++ [(key, container)] } := ⟨[(key, container)], rfl, by simpa using fresh⟩
  have later := h.later since
  refine ⟨grows, later.parameters, later.long, later.filled, later.headers, by simp [h.count], fun one among => ?_, fun one among => ?_, fun place one type' at_ at_' => ?_, fun type' among => ?_, ?_⟩
  · rcases List.mem_append.mp among with among | among
    · exact (later.contains one among).imp_right (·.later grows)
    · obtain rfl := List.mem_singleton.mp among; exact ⟨since.solid fits, contains.later grows⟩
  · rcases List.mem_append.mp among with among' | among'
    · exact (h.raw one (List.mem_append_left _ among')).later (h.parameters one among').2.fit.known grows
    · rcases List.mem_append.mp among' with among' | among'
      · exact (h.raw one (List.mem_append_right _ among')).later (h.contains one among').1.fit.known grows
      · obtain rfl := List.mem_singleton.mp among'; exact raw.later fits.fit.known grows
  · rcases Nat.lt_or_ge place nesting.added.length with low | high
    · rw [List.getElem?_append_left low] at at_
      rw [List.getElem?_append_left (by rw [h.count]; exact low)] at at_'
      exact (h.copies place one type' at_ at_').imp since.extends (·.later grows since.extends)
    · have low := (List.getElem?_eq_some_iff.mp at_).1
      obtain rfl : place = nesting.added.length := by simp at low; omega
      obtain rfl : (key, container) = one := by simpa using at_
      obtain rfl : type = type' := by rw [← h.count] at at_'; simpa using at_'
      exact ⟨known, copies.later grows since.extends⟩
  · rcases List.mem_append.mp among with among | among
    · exact later.fits type' among
    · obtain rfl := List.mem_singleton.mp among; exact ⟨since.solid header, fun case among => since.solid (cases case among)⟩
  · have typed : ∀ other ∈ nesting.keys, ∃ type, typedBy types other = some type := fun other among => by
      rcases List.mem_append.mp among with among | among
      · obtain ⟨place, at_⟩ := List.getElem?_of_mem among
        obtain ⟨type, -, is⟩ := h.headers place other at_; exact ⟨_, is⟩
      · obtain ⟨one, among', rfl⟩ := List.mem_map.mp among
        obtain ⟨place, low, rfl⟩ := List.mem_iff_getElem.mp among'
        exact ⟨_, (h.copies place _ _ (List.getElem?_eq_getElem low) (List.getElem?_eq_getElem (by rw [h.count]; exact low))).1⟩
    simp only [Nesting.keys, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
    refine List.nodup_append.mpr ⟨h.apart, by simp, fun a in_ b in' is => ?_⟩
    obtain rfl : b = key := by simpa using in'
    obtain ⟨type, known⟩ := typed a in_
    rw [is, fresh] at known; cases known
rests_on Nesting.Stood.more

/-- Items of a list, each of its own of these. -/
def Matched {α : Type} (holds : α → Value → Prop) (all : List α) (items : List Value) : Prop := items.length = all.length ∧ ∀ (place : Nat) one, all[place]? = some one → ∃ item, items[place]? = some item ∧ holds one item
theorem Matched.imp {α : Type} {holds holds' : α → Value → Prop} {all : List α} {items : List Value} (h : Matched holds all items) (so : ∀ one item, holds one item → holds' one item) : Matched holds' all items :=
  ⟨h.1, fun place one at_ => let ⟨item, is, held⟩ := h.2 place one at_; ⟨item, is, so _ _ held⟩⟩
theorem Matched.add {α : Type} {holds : α → Value → Prop} {all : List α} {items : List Value} {one : α} {item : Value} (h : Matched holds all items) (is : holds one item) : Matched holds (all ++ [one]) (items ++ [item]) := by
  refine ⟨by simp [h.1], fun place other at_ => ?_⟩
  rcases Nat.lt_or_ge place all.length with low | high
  · rw [List.getElem?_append_left low] at at_
    rw [List.getElem?_append_left (by rw [h.1]; exact low)]; exact h.2 place other at_
  · have low := (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : place = all.length := by simp at low; omega
    obtain rfl : one = other := by simpa using at_
    exact ⟨item, by rw [← h.1]; simp, is⟩

/-- The record of a nesting and its three lists, as they stand now. -/
structure Undone (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (sight : List Object) (nesting : Nesting) (block : WrittenBlock) (plain : List WrittenType) (done u : Nat) (w p : Value) (T C A : Nat) : Prop where
  undoing : Undoing nesting s held sight u w p T C A
  writes : Writes sight block w
  containers : ∃ items, (C, .list items) ∈ held ∧ Matched (fun one item => Held sight one.2 item) nesting.added items
  added : ∃ items, (A, .list items) ∈ held ∧ Matched (WritesType sight) plain items
  apart : [u, T, C, A].Nodup
  stood : nesting.Stood world types block plain done
theorem Undone.later {other : Site} {held' : List (Nat × Object)} {sight others objects after : List Object} (h : Undone world types s held sight nesting block plain done u w p T C A) (among_ : ∀ one ∈ held, one.1 ∈ [u, T, C, A] → one ∈ held') (sees : Sees sight others) (since : Since world types other objects types' after) :
    Undone world types' s held' others nesting block plain done u w p T C A where
  undoing := h.undoing.moved (fun _ place _ is => among_ _ is (by simp only [List.mem_cons, List.not_mem_nil, or_false] at place ⊢; rcases place with rfl | rfl <;> simp)) sees
  writes := h.writes.seen sees
  containers := let ⟨items, is, all⟩ := h.containers; ⟨items, among_ _ is (by simp), all.imp fun _ _ is => is.seen sees⟩
  added := let ⟨items, is, all⟩ := h.added; ⟨items, among_ _ is (by simp), all.imp fun _ _ is => is.seen sees⟩
  apart := h.apart
  stood := h.stood.later since

/-- From one state to a later one while a nesting is undone: more types have a type of the block, and only it and its three lists changed. -/
structure Progress (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (objects : List Object) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat)
    (types' : List Term) (held' : List (Nat × Object)) (objects' : List Object) (nesting' : Nesting) (plain' : List WrittenType) : Prop where
  since : Since world types (s.by held) objects types' objects'
  only : Only [u, T, C, A] held held'
  beside : Beside world types' s held' objects'
  grows : nesting.Grows (typedBy types) nesting'
  undone : Undone world types' s held' ((s.by held).seen objects') nesting' block plain' done u w p T C A
section
variable {held' held'' : List (Nat × Object)} {objects' objects'' : List Object} {nesting' nesting'' : Nesting} {plain' plain'' : List WrittenType} {types'' : List Term}
theorem Progress.start (h : Beside world types s held objects) (undone : Undone world types s held ((s.by held).seen objects) nesting block plain done u w p T C A) : Progress world types s held objects nesting block done u w p T C A types held objects nesting plain :=
  ⟨.here h.stands, .here, h, .here, undone⟩
theorem Progress.then (first : Progress world types s held objects nesting block done u w p T C A types' held' objects' nesting' plain') (next : Progress world types' s held' objects' nesting' block done u w p T C A types'' held'' objects'' nesting'' plain'') :
    Progress world types s held objects nesting block done u w p T C A types'' held'' objects'' nesting'' plain'' := by
  have same : s.by held' = s.by held := first.only.by
  exact ⟨first.since.then (same ▸ next.since), first.only.then next.only, next.beside, first.grows.then first.since.extends next.grows, same ▸ next.undone⟩
/-- What changes nothing beside goes on. -/
theorem Progress.goes_on (first : Progress world types s held objects nesting block done u w p T C A types' held' objects' nesting' plain') (since : Since world types' (s.by held') objects' types'' objects'') (h : Beside world types'' s held' objects'') :
    Progress world types s held objects nesting block done u w p T C A types'' held' objects'' nesting' plain' := by
  rw [first.only.by] at since
  exact ⟨first.since.then since, first.only, h, first.grows, first.undone.later (fun _ is _ => is) since.sees since⟩
end

/-! ### The words asked -/

list_extended written_family_list "BlockType"
list_maps places_copied int_list "int" case_list "WrittenCase" followed
theorem nested_mark : Gives exported (key% "NESTED_MARK () -> text") [] (.text "#") := by word_does []
theorem same_text (said : String) : Gives exported (key% "text (text) -> text") [.text said] (.text said) := by word_does []
theorem text_operates {n : Int} (state : State) : exported.operate state "int.text" [.int n] = (state, if inWord n then .value (.text (toString n)) else .stuck pastWord) := rfl
/-- A whole number as a text: some text. -/
theorem text_of_int (n : Int) (state : State) : Calls exported (key% "text (int) -> text") [.int n] state (Right fun value after => after = state ∧ ∃ digits, value = .text digits) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [text_operates]
  split <;> simp [Ending]
theorem case_made (a b : Value) (state : State) (post : Post) : Calls exported (key% "WrittenCase (text, Term) -> WrittenCase") [a, b] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "WrittenCase" [("name", a), ("type", b)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
theorem type_made (a b c : Value) (state : State) (post : Post) : Calls exported (key% "BlockType (text, Term, list<WrittenCase>) -> BlockType") [a, b, c] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "BlockType" [("name", a), ("type", b), ("cases", c)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

macro "adds% " name:str : term => `(variable% $name ∈ "added_for (Unnesting, Term) -> Term")
/-- A case of the added type: the container's, at its levels and arguments. -/
def CopiesCase (world : World) (nesting : Nesting) (levels : List Level) (args : List Term) (case : Case) (objects : List Object) (value : Value) : Prop :=
  ∃ made, world.declared case.id = some made ∧ WritesCase objects (nesting.at levels args made) value
theorem CopiesCase.seen {levels : List Level} {args : List Term} {case : Case} {objects others : List Object} {value : Value} (sees : Sees objects others) (h : CopiesCase world nesting levels args case objects value) : CopiesCase world nesting levels args case others value :=
  let ⟨made, declares, writes⟩ := h; ⟨made, declares, writes.seen sees⟩
/-- The λ of `added_for`: one case of the added type. -/
theorem case_copied_goes (whole : world.Whole) (depth : Nat) {id : Int} {levels : List Level} {args : List Term} {owner : Block} {family : Family} {case : Case} {place : Nat} {name : String} {x y list : Value} {state : State} (h : Beside world types s held state.objects)
    (undoing : Undoing nesting s held ((s.by held).seen state.objects) u w p T C A) (known : ∀ one ∈ nesting.parameters, typedBy types one.1 = some one.2) (hy : Held ((s.by held).seen state.objects) (.constant id levels) y)
    (hx : Held ((s.by held).seen state.objects) ((Term.constant id levels).applied args) x) (closed : ∀ arg ∈ args, arg.loose = 0) (blocked : world.block id = some owner) (owns : owner.Owns id family) (case_at : family.cases[place]? = some case)
    (all : Each ((s.by held).seen state.objects) (Cased ((s.by held).seen state.objects)) family.cases list) (long : ∀ made, world.declared case.id = some made → levels.length = made.levels.length) :
    Calls (checking depth) (key% "λ (fn λ<text, list<WrittenCase>, Unnesting, Term, Term>, int) -> WrittenCase") [.int (place + 1)] state (ComesBeside world types s held state fun _ objects value => CopiesCase world nesting levels args case objects value)
      [(adds% "name", .text name), (adds% "cases", list), (adds% "u", .object u), (adds% "type", y), (adds% "container", x)] := by
  obtain ⟨cases_, items, rfl, listed, count, each⟩ := all
  obtain ⟨item, item_is, address, case_name, type, rfl, there, -⟩ := each place case case_at
  have reads := fun locals name => undoing.reads h (State.mk locals state.globals state.objects state.world) name rfl
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(same_text _).calls, ↓(texts_joined _ _).calls]
  onward case_list_item _ (State.mk _ _ _ _) (by exact hide_sees listed (by nofun))
  rintro _ _ ⟨rfl, -, item_at⟩
  have item_at := item_at (by omega)
  rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
  cases item_is.symm.trans item_at
  straight [part_is (hide_sees there (by nofun)), reads, ↓(same_text _).calls, ↓(texts_joined _ _).calls, List.lookup]
  onward case_constant_goes whole _ (state := State.mk _ _ _ _) (by exact h) (by exact hy) blocked owns case_at
  rintro constant _ ⟨types1, objects1, rfl, since1, h1, constant_⟩
  straight []
  onward at_container_goes _ (state := State.mk _ _ _ _) (by exact h1) (by exact undoing.seen since1.sees) (fun one among => since1.extends (known one among)) (by exact constant_) (by exact hx.seen since1.sees) closed long
  rintro made _ ⟨types2, objects2, rfl, since2, h2, declared, declares, made_⟩
  straight [↓case_made]
  obtain ⟨since3, h3⟩ := h2.makes [.record "WrittenCase" [("name", .text (name ++ "." ++ case_name)), ("type", made)]]
  exact ⟨types2, since1.then (since2.then since3), h3, declared, declares, objects2.length, name ++ "." ++ case_name, made, rfl, h2.stands.sees_new (Nat.le_refl _) (by simp), made_.seen since3.sees⟩
rests_on case_copied_goes

/-- A field of the record set to what it is: the record stands, though not as the same object. -/
theorem Undoing.put {sight : List Object} (undoing : Undoing nesting s held sight u w p T C A) (apart : T ≠ u) (h : Beside world types s held objects) {field : String} {value : Value}
    (same : [("c", Value.object s.checker), ("block", w), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)].lookup field = some value) :
    ∃ held' objects', (∀ now : State, now.objects = objects → now.changed field [.object u, value] = ({ now with objects := objects' }, .value value)) ∧ Only [u] held held' ∧ Since world types (s.by held) objects types objects' ∧ Beside world types s held' objects' ∧ Undoing nesting s held' sight u w p T C A := by
  obtain ⟨fields, among_, is⟩ := undoing.record
  obtain ⟨held', only, now, since, h'⟩ := h.turned among_ (.record "Unnesting" (replaced field value fields)) (by nofun)
  refine ⟨held', _, fun now still => by simp only [State.changed, still, h.is among_], only, since, h', ⟨_, now, fun name => ?_⟩, undoing.parameters, ?_⟩
  · rw [lookup_replaced]; split
    · next is' => rw [is', same]
    · exact is name
  · obtain ⟨variables, is, rest⟩ := undoing.types
    exact ⟨variables, only.stays is (by simpa using apart), rest⟩
/-- A case as the added type has it. -/
def Nesting.copied (nesting : Nesting) (world : World) (levels : List Level) (args : List Term) (case : Case) : Term := match world.declared case.id with
  | some made => nesting.at levels args made
  | none => .constant case.id levels
theorem Nesting.copied_is {levels : List Level} {args : List Term} {case : Case} {made : Declared} (declares : world.declared case.id = some made) : nesting.copied world levels args case = nesting.at levels args made := by simp only [Nesting.copied, declares]
/-- The type added for a container is a copy of its own. -/
theorem Nesting.copied_stands (whole : world.Whole) (owned : world.Owned) {id : Int} {levels : List Level} {args : List Term} {owner : Block} {family : Family} {declared : Declared} {hypotheses : Hypotheses} {read : Prop} (blocked : world.block id = some owner) (owns : owner.Owns id family)
    (declares : world.declared id = some declared) (parameters : ∀ one ∈ nesting.parameters, Solid world types 0 one.2) (all : ∀ arg ∈ args, Solid world types 0 arg) :
    nesting.Copies world hypotheses read ((Term.constant id levels).applied args) ⟨nesting.at levels args declared, family.cases.map (nesting.copied world levels args)⟩ ∧ Solid world types 0 (nesting.at levels args declared) ∧
      ∀ case ∈ family.cases.map (nesting.copied world levels args), Solid world types 0 case := by
  obtain ⟨among, named⟩ := owns.among
  have each : ∀ case ∈ family.cases, ∃ made, world.declared case.id = some made := fun case is => let ⟨_, made, _, declares, _⟩ := whole.families _ _ _ _ blocked among named is; ⟨made, declares⟩
  refine ⟨⟨id, levels, args, owner, family, declared, rfl, blocked, among, named, declares, rfl, by simp, fun place case written at_ at_' => ?_⟩, Nesting.at_fits whole owned parameters all declares, fun case is => ?_⟩
  · obtain ⟨made, declares⟩ := each case (List.mem_of_getElem? at_)
    obtain rfl : nesting.copied world levels args case = written := by simpa [at_] using at_'
    exact ⟨made, declares, .inl (Nesting.copied_is declares), fun _ => Nesting.copied_is declares⟩
  · obtain ⟨one, among_, rfl⟩ := List.mem_map.mp is
    obtain ⟨made, declares⟩ := each one among_
    rw [Nesting.copied_is declares]; exact Nesting.at_fits whole owned parameters all declares
rests_on Nesting.copied_stands

/-- What `added_for` leaves: the container has a type of the block, whose variable it gives. -/
def Gained (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (container : Term) (value : Value) (after : State) : Prop :=
  ∃ types' held' objects' nesting' plain' key, after = { state with objects := objects' } ∧ Progress world types s held state.objects nesting block done u w p T C A types' held' objects' nesting' plain' ∧ (key, container) ∈ nesting'.added ∧ Varies ((s.by held).seen objects') key value
def Added (world : World) (types : List Term) (s : Site) (held : List (Nat × Object)) (state : State) (nesting : Nesting) (block : WrittenBlock) (done u : Nat) (w p : Value) (T C A : Nat) (container : Term) : Post := Right (Gained world types s held state nesting block done u w p T C A container)
/-- `added_for`. -/
theorem added_for_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {container : Term} {x : Value} {state : State} (h : Beside world types s held state.objects) (undone : Undone world types s held ((s.by held).seen state.objects) nesting block plain done u w p T C A)
    (hx : Held ((s.by held).seen state.objects) container x) (contains : nesting.Contains world container) (fits : Solid world types 0 container) (raw : nesting.Raw container) :
    Calls (checking depth) (key% "added_for (Unnesting, Term) -> Term") [.object u, x] state (Added world types s held state nesting block done u w p T C A container) := by
  obtain ⟨written, levels_, _, rfl, there, families, family_items, rfl, families_there, families_long, families_each⟩ := id undone.writes
  obtain ⟨boxes, boxes_in, boxes_long, boxes_each⟩ := id undone.containers
  obtain ⟨news, news_in, news_long, news_each⟩ := id undone.added
  obtain ⟨variables, variables_in, variables_long, variables_each⟩ := id undone.undoing.types
  have stood := undone.stood
  have keys_long : nesting.keys.length = block.types.length + nesting.added.length := by simp [Nesting.keys, stood.long]
  have reads {types : List Term} {objects : List Object} (h : Beside world types s held objects) := undone.undoing.reads h
  have wrote {objects : List Object} (sees : Sees ((s.by held).seen state.objects) objects) := part_is (sees there (by nofun))
  refine Calls.right (function := function% "added_for (Unnesting, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls, reads h, wrote hide_sees, List.lookup]
  refine (written_family_list_count _ (by exact hide_sees families_there (by nofun)) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls, reads h, List.lookup]
  refine (term_list_count _ (by exact h.is boxes_in) _).mpr ?_
  straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine Meets.times (fun done now => ∃ more, now.objects = state.objects ++ more ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.read (adds% "u") = some (.object u) ∧ now.read (adds% "container") = some x ∧ now.read (adds% "written") = some (.int block.types.length) ∧ now.read (adds% "first·") = some (.int 1)) boxes.length rfl ?_
    ⟨[], by simp [State.counting, write_objects], rfl, rfl, by reads, by reads, by reads; simp [families_long], by reads⟩ ?_
  · rintro turn ⟨locals, _, _, _⟩ within ⟨more, rfl, rfl, rfl, u_is, container_is, written_is, first_is⟩
    replace u_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from u_is)
    replace container_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from container_is)
    replace written_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from written_is)
    replace first_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from first_is)
    obtain ⟨since, h1⟩ := h.makes more
    obtain ⟨one, one_is⟩ : ∃ one, nesting.added[turn]? = some one := ⟨_, List.getElem?_eq_getElem (boxes_long ▸ within)⟩
    obtain ⟨item, item_is, hy⟩ := boxes_each turn one one_is
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is, written_is, first_is, read_made, write_made, reads h1, List.lookup]
    onward term_list_item _ _ (by exact h1.is boxes_in)
    rintro _ _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show (1 + ((turn : Int) + 1) - 1 - 1).toNat = turn by omega] at item_at
    cases item_is.symm.trans item_at
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is, written_is, first_is, read_made, write_made]
    refine Calls.new (same_is one.2 container _ _ _ (by exact (hy.seen since.sees).seen hide_sees) (by exact (hx.seen since.sees).seen hide_sees)) ?_
    rintro _ new ⟨yes, rfl, is, -⟩
    obtain ⟨since2, h2⟩ := h1.makes new
    cases yes with
    | false => turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is, written_is, first_is, read_made, write_made]; exact ⟨⟨more ++ new, by simp⟩, by first | (simp [limitOf]; done) | (simp [limitOf]; rfl)⟩
    | true =>
      cases is rfl
      have key_is : nesting.keys[block.types.length + turn]? = some one.1 := by simp [Nesting.keys, ← stood.long, List.getElem?_append_right, one_is]
      obtain ⟨spoken, spoken_is, varies⟩ := variables_each _ _ key_is
      turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is, written_is, first_is, read_made, write_made, reads h2, List.lookup]
      onward term_list_item _ _ (by exact h2.is variables_in)
      rintro _ _ ⟨rfl, -, item_at⟩
      have item_at := item_at (by omega)
      rw [show ((block.types.length : Int) + (1 + ((turn : Int) + 1) - 1) - 1).toNat = block.types.length + turn by omega] at item_at
      cases spoken_is.symm.trans item_at
      turning [↓(added _ _).calls, ↓(subtracted _ _).calls]
      exact ⟨types, held, _, nesting, plain, one.1, rfl, (Progress.start h undone).goes_on (since.then since2) h2, List.mem_of_getElem? one_is, varies.seen (since.then since2).sees⟩
  · rintro ⟨locals, _, _, _⟩ ⟨more, rfl, rfl, rfl, u_is, container_is, written_is, first_is⟩
    replace u_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from u_is)
    replace container_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from container_is)
    replace written_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from written_is)
    replace first_is := fun objects => (show (State.mk locals state.globals objects state.world).read _ = _ from first_is)
    obtain ⟨since0, h0⟩ := h.makes more
    generalize state.objects ++ more = objects0 at since0 h0 ⊢
    obtain ⟨identity, levels, args, owner', is, blocked', -, -⟩ := id contains
    have hx0 := hx.seen since0.sees
    rw [is] at hx0
    have undoing0 := undone.undoing.seen since0.sees
    have known0 := fun one among => (stood.parameters one among).1
    obtain ⟨head_fits, args_fit⟩ := Solid.parts (is ▸ fits)
    have closed := Fit.all_closed fun one among => (args_fit one among).fit
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is, written_is, first_is, read_made, write_made, reads h0, wrote (Sees.then since0.sees hide_sees), List.lookup]
    obtain ⟨first, first_is⟩ : ∃ first, block.types[0]? = some first := ⟨_, List.getElem?_eq_getElem stood.filled⟩
    obtain ⟨first_item, first_at, first_address, first_name, _, _, rfl, first_there, -⟩ := families_each 0 first first_is
    onward written_family_list_item _ _ (by exact hide_sees (since0.sees families_there (by nofun)) (by nofun))
    rintro _ _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    simp only [Int.reduceSub, Int.toNat_zero] at item_at
    cases first_at.symm.trans item_at
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is, written_is, first_is, read_made, write_made, reads h0, part_is ((Sees.then since0.sees hide_sees) first_there (by nofun)), ↓(same_text _).calls, ↓(texts_joined _ _).calls, ↓nested_mark.calls, List.lookup]
    refine (term_list_count _ (by exact h0.is boxes_in) _).mpr ?_
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward text_of_int _ _
    rintro _ _ ⟨rfl, digits, rfl⟩
    turning [↓(texts_joined _ _).calls, ↓(added _ _).calls, ↓(subtracted _ _).calls, container_is]
    generalize first_name ++ "#" ++ digits = name
    onward head_is _ x _ (by exact hide_sees) hx0
    rintro head _ ⟨rfl, head_⟩
    rw [show ((Term.constant identity levels).applied args).head = .constant identity levels by simp [Term.head_applied, Term.head]] at head_
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, reads h0, List.lookup]
    onward container_cases_goes whole owned _ (by exact h0) (by exact head_)
    rintro cases_ _ ⟨rfl, owner, family, blocked, owns, cases_there⟩
    turning [↓(added _ _).calls, ↓(subtracted _ _).calls, u_is, container_is]
    onward at_container_goes _ (by exact h0) (by exact undoing0) known0 (by exact head_) (by exact hx0) closed head_fits.fit
    rintro header _ ⟨types1, objects1, rfl, since1, h1, declared, declares, header_⟩
    have now1 := ((Progress.start h undone).goes_on since0 h0).goes_on since1 h1
    have all1 := since0.then since1
    have parameters1 := fun one among => all1.solid (stood.parameters one among).2
    -- the container is one of them from now on
    have reads1 := reads h1
    turning [u_is, container_is, read_made, write_made, reads1, List.lookup]
    obtain ⟨since2, h2⟩ := h1.makes [.list [x]]
    obtain ⟨held3, only3, boxes_in3, since3, h3⟩ := h2.turned boxes_in (.list (boxes ++ [x])) (by nofun)
    onward term_list_extended _ (a := C) (b := objects1.length) (Nat.ne_of_lt (List.getElem?_eq_some_iff.mp (h1.is boxes_in)).1) (by exact h2.is boxes_in) (by exact List.getElem?_concat_length)
    rintro _ _ ⟨rfl, rfl⟩
    generalize objects3_is : (objects1 ++ [Object.list [x]]).set C (.list (boxes ++ [x])) = objects3 at since3 h3
    have as3 : s.by held3 = s.by held := only3.by
    have all3 := all1.then (since2.then since3)
    have sees3 : Sees _ _ := all3.sees
    obtain ⟨apart_u, apart_T, apart_C⟩ : (u ≠ T ∧ u ≠ C ∧ u ≠ A) ∧ (T ≠ C ∧ T ≠ A) ∧ C ≠ A := by simpa [and_assoc] using undone.apart
    have undoing3 := undone.undoing.moved (held' := held3) (fun place is object among_ => only3.stays among_ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at is; rcases is with rfl | rfl <;> simp [apart_u, apart_T])) sees3
    obtain ⟨held5, objects5, put5, only5, since5, h5, undoing5⟩ := undoing3.put (Ne.symm apart_u.1) h3 (field := "containers") rfl
    have as5 : s.by held5 = s.by held := only5.by.trans as3
    rw [as3] at since5
    have all5 := since1.then ((since2.then since3).then since5)
    have sees5 : Sees _ _ := all5.sees
    obtain ⟨list, case_items, rfl, listed, count, cases_each⟩ := id cases_there
    turning [State.listed, objects3_is, put5, u_is, container_is, read_made, write_made, List.lookup]
    refine (case_list_count _ (by exact hide_sees (sees5 listed (by nofun)) (by nofun)) _).mpr ?_
    turning []
    refine (range_makes _ _ _ _).mpr ?_
    turning []
    have made6 := h5.makes [.record "Range" [("from", .int 1), ("last", .int case_items.length)]]
    have ranges := h5.stands.sees_new (more := [.record "Range" [("from", .int 1), ("last", .int case_items.length)]]) (object := .record "Range" [("from", .int 1), ("last", .int case_items.length)]) (Nat.le_refl _) (by simp)
    onward Beside.goes (state := State.mk _ _ _ _) (by exact made6.2) fun places stands sees => stands.makes (range_list 1 case_items.length case_items.length (by omega) (State.hiding _ (State.mk _ _ _ _)) objects5.length (sees ranges (by nofun))) fun sees is => is.seen sees
    rintro _ _ ⟨types6, objects6, rfl, since6, h6, places_at, rfl, places_there⟩
    have all6 := made6.1.then since6
    turning [u_is, container_is, read_made, write_made]
    rw [as5] at all6
    have sees6 : Sees _ _ := all6.sees
    have undoing6 := undoing5.seen (Sees.then since5.sees sees6)
    have among_family := owns.among
    have long : ∀ case ∈ family.cases, ∀ made, world.declared case.id = some made → levels.length = made.levels.length := fun case is made declares => by
      obtain ⟨owner, other, declares', declares'', same⟩ := whole.families _ _ _ _ blocked among_family.1 among_family.2 is
      cases declares.symm.trans declares''
      exact (head_fits.fit _ declares').trans same.symm
    onward places_copied (depth := depth) (Itemwise family.cases (CopiesCase world nesting levels args)) (Itemwise.lasts (holds := CopiesCase world nesting levels args) CopiesCase.seen) (by exact h6) (by exact places_there) (by intro place item at_; simp at at_) (fun less low => by
      rintro out results item types7 now at_ h7 globals_ world_ grown sees7 told
      have few : results.length < family.cases.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp [ints] at this; omega
      have case_is := List.getElem?_eq_getElem few
      generalize family.cases[results.length] = case at case_is
      obtain rfl : Value.int (results.length + 1) = item := by
        simp only [ints, List.getElem?_map, List.getElem?_range (count ▸ few), Option.map_some, Option.some.injEq] at at_
        rw [← at_, Int.add_comm]
      have all7 : Later (typedBy types) (typedBy types7) := by obtain ⟨_, rfl⟩ := grown; exact fun is => typedBy_later _ _ (all6.extends (since5.extends (since3.extends (all1.extends is))))
      rw [as5] at sees7
      have from0 : Sees _ _ := Sees.then sees5 (Sees.then sees6 sees7)
      refine (case_copied_goes whole less (place := results.length) (case := case) h7 (undoing6.moved (fun _ _ _ is => List.mem_cons_of_mem _ is) sees7) (fun one among => all7 (known0 one among)) (head_.seen from0) (hx0.seen from0) closed blocked owns case_is
        (cases_there.seen from0 fun _ _ is => is.seen from0) (long case (List.mem_of_getElem? case_is))).beside_so fun types8 objects8 value more8 sees8 is => ?_
      exact Itemwise.next (holds := CopiesCase world nesting levels args) CopiesCase.seen told sees8 case_is is)
    rintro value _ ⟨types7, objects7, rfl, since7, h7, out, results, rfl, results_there, results_long, told⟩
    rw [as5] at since7 results_there told
    have undoing7 := undoing6.seen since7.sees
    turning [u_is, read_made, write_made, undoing7.reads h7, List.lookup]
    refine (type_made _ _ _ _ _).mpr ?_
    turning []
    obtain ⟨since8, h8⟩ := h7.makes ([.record "BlockType" [("name", .text name), ("type", header), ("cases", .object out)]] ++ [.list [.object objects7.length]])
    rw [← List.append_assoc] at since8 h8
    have news_in5 := only5.stays (only3.stays news_in (by simp [Ne.symm apart_C])) (by simp [Ne.symm apart_u.2.2])
    obtain ⟨held9, only9, news_in9, since9, h9⟩ := h8.turned news_in5 (.list (news ++ [.object objects7.length])) (by nofun)
    onward written_family_list_extended _ (a := A) (b := objects7.length + 1) (others := [.object objects7.length]) (Nat.ne_of_lt (Nat.lt_succ_of_lt (List.getElem?_eq_some_iff.mp (h7.is news_in5)).1)) (by exact h8.is news_in5) (by simp)
    rintro _ _ ⟨rfl, rfl⟩
    generalize objects9_is : (objects7 ++ [Object.record "BlockType" [("name", .text name), ("type", header), ("cases", .object out)]] ++ [Object.list [.object objects7.length]]).set A (.list (news ++ [.object objects7.length])) = objects9 at since9 h9
    have as9 : s.by held9 = s.by held := only9.by.trans as5
    rw [as5] at since8 since9
    have sees9 : Sees _ _ := (since8.then since9).sees
    have undoing9 := undoing7.moved (held' := held9) (fun place is object among_ => only9.stays among_ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at is; rcases is with rfl | rfl <;> simp [apart_u, apart_T])) sees9
    obtain ⟨held10, objects10, put10, only10, since10, h10, undoing10⟩ := undoing9.put (Ne.symm apart_u.1) h9 (field := "added") rfl
    have as10 : s.by held10 = s.by held := only10.by.trans as9
    -- everything since the header was made
    turning [State.listed, objects9_is, put10, u_is, read_made, write_made, undoing10.reads h10, List.lookup]
    rw [as9] at since10
    have all10 := since7.then (since8.then (since9.then since10))
    have from1 := since2.then (since3.then (since5.then (all6.then all10)))
    have to10 := all1.then from1
    obtain ⟨copies, header_fits, cases_fit⟩ := Nesting.copied_stands (nesting := nesting) (types := types) (hypotheses := typedBy types) (read := nesting.added.length < done) whole owned blocked owns declares (fun one among => (stood.parameters one among).2) args_fit
    onward Beside.supposes name (state := State.mk _ _ _ _) (by exact h10) (by rw [as10]; exact header_.seen from1.sees) (to10.solid header_fits).fit
    rintro fresh_ _ ⟨types11, objects11, rfl, since11, h11, key, unknown, varies, known⟩
    rw [as10] at since11 varies
    turning []
    obtain ⟨since12, h12⟩ := h11.makes [.list [fresh_]]
    have onlyA : Only [u, C, A] held held10 := (only3.within (by simp)).then ((only5.within (by simp)).then ((only9.within (by simp)).then (only10.within (by simp))))
    have variables_in10 := onlyA.stays variables_in (by simp [Ne.symm apart_u.1, apart_T])
    obtain ⟨held13, only13, variables_in13, since13, h13⟩ := h12.turned variables_in10 (.list (variables ++ [fresh_])) (by nofun)
    onward term_list_extended _ (a := T) (b := objects11.length) (others := [fresh_]) (Nat.ne_of_lt (List.getElem?_eq_some_iff.mp (h11.is variables_in10)).1) (by exact h12.is variables_in10) (by simp)
    rintro _ _ ⟨rfl, rfl⟩
    generalize objects13_is : (objects11 ++ [Object.list [fresh_]]).set T (.list (variables ++ [fresh_])) = objects13 at since13 h13
    have as13 : s.by held13 = s.by held := only13.by.trans as10
    rw [as10] at since12 since13
    have from10 := since11.then (since12.then since13)
    have sees13 : Sees _ _ := (since12.then since13).sees
    obtain ⟨grows, stood'⟩ := stood.more (key := key) (type := ⟨nesting.at levels args declared, family.cases.map (nesting.copied world levels args)⟩) (to10.then from10) (Option.eq_none_iff_forall_ne_some.mpr fun type is => by have := to10.extends is; rw [unknown] at this; cases this)
      (by exact known) contains fits header_fits cases_fit (is ▸ copies) raw
    have undoing13 : Undoing { nesting with added := nesting.added ++ [(key, container)] } s held13 ((s.by held).seen objects13) u (.object written) p T C A := by
      obtain ⟨⟨fields, record_in, record_is⟩, parameters_, -⟩ := undoing10.seen (Sees.then since10.sees from10.sees)
      refine ⟨⟨fields, only13.stays record_in (by simp [apart_u]), record_is⟩, parameters_, _, variables_in13, by simp [variables_long, Nesting.keys]; omega, fun place other at_ => ?_⟩
      have keys_is : ({ nesting with added := nesting.added ++ [(key, container)] } : Nesting).keys = nesting.keys ++ [key] := by simp [Nesting.keys]
      rw [keys_is] at at_
      rcases Nat.lt_or_ge place nesting.keys.length with low | high
      · rw [List.getElem?_append_left low] at at_
        obtain ⟨item, item_is, holds⟩ := variables_each place other at_
        exact ⟨item, by rw [List.getElem?_append_left (by omega)]; exact item_is, holds.seen (to10.then from10).sees⟩
      · have low := (List.getElem?_eq_some_iff.mp at_).1
        obtain rfl : place = nesting.keys.length := by simp at low; omega
        obtain rfl : key = other := by simpa using at_
        exact ⟨fresh_, by rw [← variables_long]; simp, varies.seen sees13⟩
    obtain ⟨held14, objects14, put14, only14, since14, h14, undoing14⟩ := undoing13.put (Ne.symm apart_u.1) h13 (field := "types") rfl
    rw [as13] at since14
    have variables_in14 := only14.stays variables_in13 (by simp [Ne.symm apart_u.1])
    have boxes_in14 := only14.stays (only13.stays (only10.stays (only9.stays (only5.stays boxes_in3 (by simp [Ne.symm apart_u.2.1])) (by simp [apart_C])) (by simp [Ne.symm apart_u.2.1])) (by simp [Ne.symm apart_T.1])) (by simp [Ne.symm apart_u.2.1])
    have news_in14 := only14.stays (only13.stays (only10.stays news_in9 (by simp [Ne.symm apart_u.2.2])) (by simp [Ne.symm apart_T.2])) (by simp [Ne.symm apart_u.2.2])
    turning [State.listed, objects13_is, put14, u_is, written_is, read_made, write_made, undoing14.reads h14, List.lookup]
    refine (term_list_count _ (by exact h14.is boxes_in14) _).mpr ?_
    turning [↓(added _ _).calls]
    onward term_list_item _ _ (by exact h14.is variables_in14)
    rintro _ _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((block.types.length : Int) + ((boxes.length : Int) + 1) - 1).toNat = variables.length by omega] at item_at
    obtain rfl : fresh_ = _ := by simpa using item_at
    turning []
    have last := from10.then since14
    have all14 := to10.then last
    have made_type : WritesType ((s.by held).seen objects14) ⟨nesting.at levels args declared, family.cases.map (nesting.copied world levels args)⟩ (.object objects7.length) := by
      have there7 := h7.stands.sees_new (more := [.record "BlockType" [("name", .text name), ("type", header), ("cases", .object out)]] ++ [.list [.object objects7.length]]) (object := .record "BlockType" [("name", .text name), ("type", header), ("cases", .object out)]) (Nat.le_refl _) (by simp)
      rw [as5, ← List.append_assoc] at there7
      have sees8 : Sees _ _ := (since9.then (since10.then last)).sees
      have cases7 := told.each (nesting.copied world levels args) (holds' := WritesCase ((s.by held).seen objects7)) results_there (by simpa [ints, count] using results_long) fun case value ⟨made, declares, writes⟩ => by rw [Nesting.copied_is declares]; exact writes
      have sees7 : Sees _ _ := (since8.then (since9.then (since10.then last))).sees
      exact ⟨_, _, _, _, rfl, sees8 there7 (by nofun), header_.seen (from1.then last).sees, cases7.seen sees7 fun _ _ is => is.seen sees7⟩
    refine ⟨types11, held14, objects14, _, plain ++ [⟨nesting.at levels args declared, family.cases.map (nesting.copied world levels args)⟩], key, rfl,
      ⟨all14, (onlyA.within (by simp)).then ((only13.within (by simp)).then (only14.within (by simp))), h14, grows, ⟨undoing14.seen since14.sees, undone.writes.seen all14.sees, ⟨_, boxes_in14, ?_⟩, ⟨_, news_in14, ?_⟩, undone.apart, stood'.later since14⟩⟩, by simp, varies.seen (Sees.then sees13 since14.sees)⟩
    · exact ((show Matched _ nesting.added boxes from ⟨boxes_long, boxes_each⟩).imp fun _ _ is => is.seen all14.sees).add (hx.seen all14.sees)
    · exact ((show Matched _ plain news from ⟨news_long, news_each⟩).imp fun _ _ is => is.seen all14.sees).add made_type
rests_on added_for_goes
end Language.Kernel
