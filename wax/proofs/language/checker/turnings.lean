/- What stands for the types a block was given for its containers, and for their cases: the map `turned` that `making` fills. -/
import standing_cases
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)}

list_words turned_list "Turned"
list_set turned_list "Turned"
map_words turnings turned_list "int" "Turned"

/-! ### A map beside -/

/-- A map's four objects. -/
noncomputable def mapped (kind : String) (map : Nat) (places : Nat × Nat × Nat) (keys : List Int) (values slots : List Value) : List (Nat × Object) :=
  [(map, .record kind [("keys", .object places.1), ("values", .object places.2.1), ("slots", .object places.2.2)]), (places.1, .list (keys.map Keyed.held)), (places.2.1, .list values), (places.2.2, .list slots)]
/-- A key entered in a map that changes beside the checker. -/
theorem Beside.enters_key {kind : String} {map : Nat} {places : Nat × Nat × Nat} {keys keys' : List Int} {values values' slots : List Value} {state after : State} (h : Beside world types s (held ++ mapped kind map places keys values slots) state.objects)
    (elsewhere : Elsewhere state after [places.1, places.2.1, places.2.2]) (is : MapOf kind after.objects keys' values' map places) : ∃ slots', Since world types (s.by (held ++ mapped kind map places keys values slots)) state.objects types after.objects ∧ Beside world types s (held ++ mapped kind map places keys' values' slots') after.objects := by
  obtain ⟨-, keys_there, values_there, ⟨slots', -, slots_there⟩, -⟩ := is
  refine ⟨slots', ?_⟩
  unfold mapped at h ⊢
  obtain ⟨since1, h1⟩ := Beside.changes_at (held ++ [_]) (rest := [_, _]) (place := places.1) (old := .list (keys.map Keyed.held)) (by simpa using h) (.list (keys'.map Keyed.held)) (by nofun)
  obtain ⟨since2, h2⟩ := Beside.changes_at (held ++ [_, _]) (rest := [_]) (place := places.2.1) (old := .list values) (by simpa using h1) (.list values') (by nofun)
  obtain ⟨since3, h3⟩ := Beside.changes_at (held ++ [_, _, _]) (rest := []) (place := places.2.2) (old := .list slots) (by simpa using h2) (.list slots') (by nofun)
  have same : ((state.objects.set places.1 (.list (keys'.map Keyed.held))).set places.2.1 (.list values')).set places.2.2 (.list slots') = after.objects := by
    refine List.ext_getElem? fun address => ?_
    have low {place : Nat} {object : Object} (there : after.objects[place]? = some object) : place < state.objects.length := by rw [← elsewhere.count]; exact (List.getElem?_eq_some_iff.mp there).1
    by_cases a : address = places.2.2
    · subst a; rw [slots_there, List.getElem?_set_self (by simpa using low slots_there)]
    rw [List.getElem?_set_ne (Ne.symm a)]
    by_cases b : address = places.2.1
    · subst b; rw [values_there, List.getElem?_set_self (by simpa using low values_there)]
    rw [List.getElem?_set_ne (Ne.symm b)]
    by_cases c : address = places.1
    · subst c; rw [keys_there, List.getElem?_set_self (low keys_there)]
    rw [List.getElem?_set_ne (Ne.symm c)]
    exact (elsewhere.same address (by simp [a, b, c])).symm
  rw [same] at since3 h3
  refine ⟨?_, by simpa using h3⟩
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, Site.by] at since1 since2 since3 ⊢
  exact (since1.then since2).then since3
/-- A map that changes beside the checker is the same map as long as no change was told. -/
theorem MapOf.beside {held' : List (Nat × Object)} {kind : String} {map : Nat} {places : Nat × Nat × Nat} {keys : List Int} {values slots : List Value} {objects after : List Object} (is : MapOf kind objects keys values map places) (h : Beside world types s (held ++ mapped kind map places keys values slots) objects)
    (h' : Beside world types' s (held' ++ mapped kind map places keys values slots) after) : MapOf kind after keys values map places := by
  obtain ⟨-, -, -, ⟨slots', all, there⟩, rest⟩ := is
  cases there.symm.trans (h.is (place := places.2.2) (object := .list slots) (by simp [mapped]))
  exact ⟨h'.is (by simp [mapped]), h'.is (by simp [mapped]), h'.is (by simp [mapped]), ⟨slots, all, h'.is (by simp [mapped])⟩, rest⟩
rests_on Beside.enters_key

/-! ### What a map of containers says -/

/-- What the kernel keeps of a container, or of a case of it. -/
def TurnedHeld (objects : List Object) (container : Container) (value : Value) : Prop := ∃ address x, value = .object address ∧
  objects[address]? = some (.record "Turned" [("container", x), ("place", .int (match container.place with | Option.none => 0 | some place => ((place + 1 : Nat) : Int)))]) ∧ Held objects container.is x
theorem TurnedHeld.seen {objects others : List Object} {container : Container} {value : Value} (sees : Sees objects others) (h : TurnedHeld objects container value) : TurnedHeld others container value :=
  let ⟨address, x, is, there, held⟩ := h; ⟨address, x, is, sees there (by nofun), held.seen sees⟩
/-- A map has an entry for each of these, and no others. -/
def Turnings (objects : List Object) (containers : List (Int × Container)) (keys : List Int) (values : List Value) : Prop :=
  (∀ (place : Nat) key value, keys[place]? = some key → values[place]? = some value → ∃ container, (key, container) ∈ containers ∧ TurnedHeld objects container value) ∧ ∀ one ∈ containers, one.1 ∈ keys
theorem Turnings.seen {objects others : List Object} {containers : List (Int × Container)} {keys : List Int} {values : List Value} (sees : Sees objects others) (h : Turnings objects containers keys values) : Turnings others containers keys values :=
  ⟨fun place key value is is' => let ⟨one, among, held⟩ := h.1 place key value is is'; ⟨one, among, held.seen sees⟩, h.2⟩
theorem Turnings.enters {objects : List Object} {containers : List (Int × Container)} {keys keys' : List Int} {values values' : List Value} {key : Int} {container : Container} {value : Value} (h : Turnings objects containers keys values) (is : TurnedHeld objects container value)
    (entered : Entered keys values key value keys' values') : Turnings objects (containers ++ [(key, container)]) keys' values' := by
  refine ⟨fun place k v is_k is_v => ?_, fun one among => ?_⟩
  · rcases entered.either place k v is_k is_v with ⟨a, b⟩ | ⟨rfl, rfl⟩
    · obtain ⟨one, among, held⟩ := h.1 place k v a b; exact ⟨one, List.mem_append_left _ among, held⟩
    · exact ⟨container, by simp, is⟩
  · rcases List.mem_append.mp among with among | among
    · exact entered.among _ (.inl (h.2 one among))
    · obtain rfl := List.mem_singleton.mp among; exact entered.among _ (.inr rfl)
/-- One entered: `m.turned[key] = Turned(…)`. -/
theorem turned_enters (depth : Nat) {map : Nat} {places : Nat × Nat × Nat} {keys : List Int} {values slots : List Value} {containers : List (Int × Container)} {container : Container} {key : Int} {value : Value} {state : State}
    (h : Beside world types s (held ++ mapped "map<int, Turned>" map places keys values slots) state.objects) (is : MapOf "map<int, Turned>" state.objects keys values map places)
    (says : Turnings ((s.by (held ++ mapped "map<int, Turned>" map places keys values slots)).seen state.objects) containers keys values) (one : TurnedHeld ((s.by (held ++ mapped "map<int, Turned>" map places keys values slots)).seen state.objects) container value) :
    Calls (checking depth) (key% "set (Turned, map<int, Turned>, int) -> ø") [value, .object map, .int key] state (Right fun _ after => ∃ objects' keys' values' slots', after = { state with objects := objects' } ∧
      Since world types (s.by (held ++ mapped "map<int, Turned>" map places keys values slots)) state.objects types objects' ∧ Beside world types s (held ++ mapped "map<int, Turned>" map places keys' values' slots') objects' ∧ MapOf "map<int, Turned>" objects' keys' values' map places ∧
      Turnings ((s.by (held ++ mapped "map<int, Turned>" map places keys' values' slots')).seen objects') (containers ++ [(key, container)]) keys' values') := by
  refine (turnings_set depth value key state is).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨elsewhere, keys', values', is', entered⟩ := given
  obtain ⟨slots', since, h'⟩ := h.enters_key elsewhere is'
  have same : (s.by (held ++ mapped "map<int, Turned>" map places keys values slots)) = s.by (held ++ mapped "map<int, Turned>" map places keys' values' slots') := by simp [Site.by, mapped]
  refine ⟨after.objects, keys', values', slots', ?_, since, h', is', ?_⟩
  · obtain ⟨a, b, c, d⟩ := after; obtain ⟨a', b', c', d'⟩ := state; have := elsewhere.locals; have := elsewhere.globals; have := elsewhere.world; simp_all
  · rw [← same]; exact (says.seen since.sees).enters (one.seen since.sees) entered
theorem turned_made (a b : Value) (state : State) (post : Post) : Calls exported (key% "Turned (Term, int) -> Turned") [a, b] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Turned" [("container", a), ("place", b)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
rests_on turned_enters

/-! ### What was added -/

/-- What stands for a container: a variable, and one for each of its cases. -/
structure StandIn where
  key : Int
  is : Term
  cases : List Int
def StandIn.containers (one : StandIn) : List (Int × Container) := (one.key, ⟨one.is, none⟩) :: one.cases.mapIdx fun place id => (id, ⟨one.is, some place⟩)
/-- The variables of an added type's cases are made. -/
def StoodIn (news : List Int) (nested : List Term) (added : List WrittenType) (at_ : Nat) (before after : List Term) (one : StandIn) : Prop :=
  news[at_]? = some one.key ∧ nested[at_]? = some one.is ∧ ∃ type, added[at_]? = some type ∧ one.cases.length = type.cases.length ∧ Chained before (Supposes type.cases) one.cases after
theorem Supposes.later {asked : List Term} {made : List Int} {before now : List Term} (h : Chained before (Supposes asked) made now) : Later (typedBy before) (typedBy now) :=
  (h.each fun ⟨_, _, grown, _⟩ => grown).1
theorem StoodIn.grows {news : List Int} {nested : List Term} {added : List WrittenType} {at_ : Nat} {before after : List Term} {one : StandIn} (h : StoodIn news nested added at_ before after one) : Later (typedBy before) (typedBy after) :=
  let ⟨_, _, _, _, _, chain⟩ := h; Supposes.later chain
/-- A list of lists of terms. -/
def Rowed (objects : List Object) (rows : List (List Term)) (items : List Value) : Prop := items.length = rows.length ∧ ∀ (place : Nat) row, rows[place]? = some row → ∃ item, items[place]? = some item ∧ AllHeld objects row item
theorem Rowed.seen {objects others : List Object} {rows : List (List Term)} {items : List Value} (sees : Sees objects others) (h : Rowed objects rows items) : Rowed others rows items :=
  ⟨h.1, fun place row is => let ⟨item, at_, held⟩ := h.2 place row is; ⟨item, at_, held.seen sees⟩⟩
theorem Rowed.next {objects : List Object} {rows : List (List Term)} {items : List Value} {row : List Term} {item : Value} (h : Rowed objects rows items) (is : AllHeld objects row item) : Rowed objects (rows ++ [row]) (items ++ [item]) := by
  refine ⟨by simp [h.1], fun place other at_ => ?_⟩
  rcases Nat.lt_or_ge place rows.length with low | high
  · rw [List.getElem?_append_left low] at at_
    rw [List.getElem?_append_left (by rw [h.1]; exact low)]; exact h.2 place other at_
  · have := (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl : place = rows.length := by simp at this; omega
    obtain rfl : row = other := by simpa using at_
    exact ⟨item, by rw [← h.1]; exact List.getElem?_concat_length, is⟩
rests_on Rowed.next
end Language.Kernel
