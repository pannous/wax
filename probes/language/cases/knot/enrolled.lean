/- What an environment holds for itself: its log, its maps from names and to them, its promises. Each part has places of its own, so changing one leaves the others. -/
import removing
import tells
import remembering
import growing
import followed
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The parts of an environment that change. -/
inductive Part
  | record | log | kept | promised | ids | outer | core | axioms | taken | called
deriving DecidableEq
def Part.all : List Part := [.record, .log, .kept, .promised, .ids, .outer, .core, .axioms, .taken, .called]
theorem Part.among (p : Part) : p ∈ Part.all := by cases p <;> simp [Part.all]
/-- A map and its keys, values and slots. -/
abbrev MapPlaces := Nat × Nat × Nat × Nat
/-- Where the parts of an environment stand. -/
structure Roll where
  record : Nat
  log : Nat
  kept : Nat
  promised : MapPlaces
  ids : MapPlaces
  outer : MapPlaces
  core : MapPlaces
  axioms : MapPlaces
  taken : MapPlaces
  called : MapPlaces
def spread (m : MapPlaces) : List Nat := [m.1, m.2.1, m.2.2.1, m.2.2.2]
def Roll.places (r : Roll) : Part → List Nat
  | .record => [r.record]
  | .log => [r.log]
  | .kept => [r.kept]
  | .promised => spread r.promised
  | .ids => spread r.ids
  | .outer => spread r.outer
  | .core => spread r.core
  | .axioms => spread r.axioms
  | .taken => spread r.taken
  | .called => spread r.called
def Roll.own (r : Roll) (address : Nat) : Bool := Part.all.any fun p => (r.places p).contains address
/-- The objects but the environment's own. -/
abbrev Roll.seen (r : Roll) (objects : List Object) : List Object := hide r.own objects
theorem Roll.own_is {r : Roll} {address : Nat} : r.own address = true ↔ ∃ p, address ∈ r.places p := by
  simp only [Roll.own, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨p, _, is⟩ => ⟨p, is⟩, fun ⟨p, is⟩ => ⟨p, p.among, is⟩⟩

/-- A map from names to ids. -/
def Naming.Names (objects : List Object) (m : MapPlaces) : Prop := ∃ (keys : List String) (values : List Value), MapOf "map<text, int>" objects keys values m.1 m.2 ∧ ∀ value ∈ values, ∃ n : Int, value = .int n
/-- What an environment's fields say. -/
structure Fields (world : World) (seen : List Object) (r : Roll) (fields : List (String × Value)) : Prop where
  log : fields.lookup "log" = some (.object r.log)
  kept : fields.lookup "kept" = some (.object r.kept)
  promised : fields.lookup "promised" = some (.object r.promised.1)
  ids : fields.lookup "ids" = some (.object r.ids.1)
  outer : fields.lookup "outer" = some (.object r.outer.1)
  core : fields.lookup "core" = some (.object r.core.1)
  axioms : fields.lookup "axioms" = some (.object r.axioms.1)
  taken : fields.lookup "taken_back" = some (.object r.taken.1)
  called : fields.lookup "called" = some (.object r.called.1)
  speaks : Speaks world seen fields
  /-- no certificate vouches for a declaration -/
  strict : ∃ key, fields.lookup "vouched" = some (.function key []) ∧ endless.contains key = false ∧ ∀ value, Gives exported key [value] (.truth false)
/-- What stands in a part. An id that is promised is an assumption of the world. -/
def Fact (world : World) (seen objects : List Object) (r : Roll) : Part → Prop
  | .record => ∃ fields, objects[r.record]? = some (.record "Environment" fields) ∧ Fields world seen r fields
  | .log => ∃ items, objects[r.log]? = some (.list items) ∧ (∀ (id : Int) value, 0 < id → items[(id - 1).toNat]? = some value → ∃ declared, world.declared id = some declared ∧ Declares seen declared value ∧ Founds world seen id value) ∧
      ∀ id declared, world.declared id = some declared → 0 < id ∧ id ≤ items.length
  | .kept => ∃ items, objects[r.kept]? = some (.list items)
  | .promised => ∃ (keys : List Int) (values : List Value), MapOf "map<int, bool>" objects keys values r.promised.1 r.promised.2 ∧ ∀ id ∈ keys, ∃ declared, world.declared id = some declared ∧ declared.kind = .postulate
  | .ids => Naming.Names objects r.ids
  | .outer => Naming.Names objects r.outer
  | .core => Naming.Names objects r.core
  | .axioms => ∃ (keys : List Int) (values : List Value), MapOf "map<int, list<int>>" objects keys values r.axioms.1 r.axioms.2 ∧ ∀ value ∈ values, ∃ address ints, value = .object address ∧ seen[address]? = some (.list (List.map Value.int ints))
  | .taken => ∃ (keys : List Int) (values : List Value), MapOf "map<int, bool>" objects keys values r.taken.1 r.taken.2
  | .called => ∃ (keys : List Int) (values : List Value), MapOf "map<int, bool>" objects keys values r.called.1 r.called.2
/-- An environment whose parts stand apart and hold what the world says. -/
structure Enrolled (world : World) (r : Roll) (objects : List Object) : Prop where
  single : ∀ p q address, address ∈ r.places p → address ∈ r.places q → p = q
  inside : ∀ p, ∀ address ∈ r.places p, address < objects.length
  facts : ∀ p, Fact world (r.seen objects) objects r p

variable {world : World} {seen seen' objects objects' : List Object} {r : Roll}
theorem MapHeld.still {κ : Type} [Keyed κ] {kind : String} {keys : List κ} {values : List Value} {m : MapPlaces} {said : List Value → Prop} (h : MapHeld kind objects keys values m.1 m.2 said) (same : ∀ address ∈ spread m, objects'[address]? = objects[address]?) :
    MapHeld kind objects' keys values m.1 m.2 said := by
  obtain ⟨a, b, c, ⟨slots, all, d⟩, rest⟩ := h
  exact ⟨by rw [same _ (by simp [spread]), a], by rw [same _ (by simp [spread]), b], by rw [same _ (by simp [spread]), c], ⟨slots, all, by rw [same _ (by simp [spread]), d]⟩, rest⟩
theorem Naming.Names.still {m : MapPlaces} (h : Naming.Names objects m) (same : ∀ address ∈ spread m, objects'[address]? = objects[address]?) : Naming.Names objects' m :=
  let ⟨keys, values, is, all⟩ := h; ⟨keys, values, MapHeld.still is same, all⟩
theorem Fields.later {fields : List (String × Value)} (h : Fields world seen r fields) (sees : Sees seen seen') : Fields world seen' r fields := { h with speaks := h.speaks.seen sees }
/-- A part whose places are as they were says what it said. -/
theorem Fact.still {p : Part} (h : Fact world seen objects r p) (sees : Sees seen seen') (same : ∀ address ∈ r.places p, objects'[address]? = objects[address]?) : Fact world seen' objects' r p := by
  cases p with
  | record => obtain ⟨fields, there, is⟩ := h; exact ⟨fields, by rw [same _ (by simp [Roll.places]), there], is.later sees⟩
  | log =>
    obtain ⟨items, there, each, all⟩ := h
    exact ⟨items, by rw [same _ (by simp [Roll.places]), there], fun id value high is => let ⟨declared, known, says, founds⟩ := each id value high is; ⟨declared, known, says.seen sees, founds.seen sees⟩, all⟩
  | kept => obtain ⟨items, there⟩ := h; exact ⟨items, by rw [same _ (by simp [Roll.places]), there]⟩
  | promised => obtain ⟨keys, values, is, all⟩ := h; exact ⟨keys, values, MapHeld.still is same, all⟩
  | ids | outer | core => exact Naming.Names.still h same
  | axioms => obtain ⟨keys, values, is, all⟩ := h; exact ⟨keys, values, MapHeld.still is same, fun value among => let ⟨address, ints, is, there⟩ := all value among; ⟨address, ints, is, sees there (by nofun)⟩⟩
  | taken => obtain ⟨keys, values, is⟩ := h; exact ⟨keys, values, MapHeld.still is same⟩
  | called => obtain ⟨keys, values, is⟩ := h; exact ⟨keys, values, MapHeld.still is same⟩

/-- With new objects beside the old all stands as before. -/
theorem Enrolled.beside (h : Enrolled world r objects) (more : List Object) : Enrolled world r (objects ++ more) := by
  have sees : Sees (r.seen objects) (r.seen (objects ++ more)) := by
    rw [Roll.seen, Roll.seen, hide_more fun address is => let ⟨p, among⟩ := Roll.own_is.mp is; h.inside p _ among]; exact Sees.more _
  exact ⟨h.single, fun p address among => by have := h.inside p address among; simp; omega, fun p => (h.facts p).still sees fun address among => List.getElem?_append_left (h.inside p address among)⟩
theorem Roll.seen_same (p : Part) (long : objects'.length = objects.length) (same : ∀ address, address ∉ r.places p → objects'[address]? = objects[address]?) : r.seen objects' = r.seen objects := by
  apply List.ext_getElem?; intro address
  simp only [Roll.seen, hide, List.getElem?_mapIdx]
  by_cases mine : address ∈ r.places p
  · have own : r.own address = true := Roll.own_is.mpr ⟨p, mine⟩
    simp only [own, if_true]
    by_cases inside : address < objects.length
    · rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (long ▸ inside)]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [same _ mine]
/-- With one part changed the others say what they said. -/
theorem Enrolled.changed (h : Enrolled world r objects) (p : Part) (long : objects'.length = objects.length) (same : ∀ address, address ∉ r.places p → objects'[address]? = objects[address]?)
    (now : Fact world (r.seen objects) objects' r p) : Enrolled world r objects' := by
  refine ⟨h.single, fun q address among => long ▸ h.inside q address among, fun q => ?_⟩
  rw [Roll.seen_same p long same]
  by_cases is : q = p
  · exact is ▸ now
  · exact (h.facts q).still (fun there _ => there) fun address among => same _ fun mine => is (h.single _ _ _ among mine)
rests_on Enrolled.changed

/-- What the environment tells whoever asks. -/
theorem Enrolled.tells (h : Enrolled world r objects) : Tells world objects (.object r.record) := by
  have sees : Sees (r.seen objects) objects := hide_sees
  obtain ⟨fields, there, is⟩ := h.facts .record
  obtain ⟨items, listed, each, -⟩ := h.facts .log
  obtain ⟨keys, values, taken⟩ := h.facts .taken
  exact ⟨r.record, fields, r.log, items, rfl, there, is.log, listed, fun id value high at_ => let ⟨declared, known, says, founds⟩ := each id value high at_; ⟨declared, known, says.seen sees, founds.seen sees⟩, is.speaks.seen sees,
    r.taken.1, keys, values, r.taken.2, is.taken, taken⟩

/-! ### Another declaration -/

theorem Speaks.replaced {fields : List (String × Value)} (h : Speaks world seen fields) (field : String) (value : Value) (apart : field ∉ ["literals", "numbers", "quotients", "integers"]) : Speaks world seen (replaced field value fields) := by
  obtain ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  exact ⟨literals, numbers, quotients, by rw [lookup_replaced, if_neg (Ne.symm apart.1), a], by rw [lookup_replaced, if_neg (Ne.symm apart.2.1), b], by rw [lookup_replaced, if_neg (Ne.symm apart.2.2.1), c], d, e, f, integers, by rw [lookup_replaced, if_neg (Ne.symm apart.2.2.2), i], j, k⟩
/-- The field written with what it held says the same. -/
theorem Fields.kept_again {fields : List (String × Value)} (h : Fields world seen r fields) : Fields world seen r (replaced "kept" (.object r.kept) fields) := by
  constructor <;> first | exact h.speaks.replaced _ _ (by decide) | (simpa [lookup_replaced] using h.strict) | simp [lookup_replaced, h.log, h.promised, h.ids, h.outer, h.core, h.axioms, h.taken, h.called]
theorem Fields.log_again {fields : List (String × Value)} (h : Fields world seen r fields) : Fields world seen r (replaced "log" (.object r.log) fields) := by
  constructor <;> first | exact h.speaks.replaced _ _ (by decide) | (simpa [lookup_replaced] using h.strict) | simp [lookup_replaced, h.kept, h.promised, h.ids, h.outer, h.core, h.axioms, h.taken, h.called]
/-- In the world with this declaration too, whatever part names neither it nor its promise stands. -/
theorem Fact.with {p : Part} {id : Int} {declared : Declared} (h : Fact world seen objects r p) (apart : p ≠ .log) (kept : p = .promised → ∃ keys values, MapOf "map<int, bool>" objects keys values r.promised.1 r.promised.2 ∧ id ∉ keys ∧ ∀ other ∈ keys, ∃ declared, world.declared other = some declared ∧ declared.kind = .postulate) :
    Fact (world.with id declared) seen objects r p := by
  cases p with
  | record => obtain ⟨fields, there, is⟩ := h; exact ⟨fields, there, ⟨is.log, is.kept, is.promised, is.ids, is.outer, is.core, is.axioms, is.taken, is.called, is.speaks, is.strict⟩⟩
  | log => exact absurd rfl apart
  | promised =>
    obtain ⟨keys, values, is, none, all⟩ := kept rfl
    exact ⟨keys, values, is, fun other among => let ⟨before, known, assumed⟩ := all other among; ⟨before, by rw [World.with_apart (fun same => none (by rw [← same]; exact among)), known], assumed⟩⟩
  | kept | ids | outer | core | axioms | taken | called => exact h
rests_on Enrolled.tells
rests_on Fact.with
end Language.Kernel
