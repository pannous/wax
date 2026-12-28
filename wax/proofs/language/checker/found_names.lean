/- Which ids an environment gives a name, as its record says: what a promise waits under. -/
import enrolling
namespace Language.Kernel
open Language.Forms
variable {world : World} {r : Roll} {waits : Int → Prop} {objects : List Object}

/-- One of the maps of this environment has the id under the name. -/
def Under (objects : List Object) (e : Value) (name : String) (id : Int) : Prop :=
  ∃ field ∈ ["ids", "outer", "core"], ∃ (record : Nat) (parts : List (String × Value)) (map keys values : Nat) (slots : Value) (names ids : List Value) (place : Nat), e = .object record ∧ objects[record]? = some (.record "Environment" parts) ∧ parts.lookup field = some (.object map) ∧
    objects[map]? = some (.record "map<text, int>" [("keys", .object keys), ("values", .object values), ("slots", slots)]) ∧ objects[keys]? = some (.list names) ∧ objects[values]? = some (.list ids) ∧ names[place]? = some (.text name) ∧ ids[place]? = some (.int id)
/-- No promise waits under the name. -/
def Unawaited (waits : Int → Prop) (objects : List Object) (e : Value) (name : String) : Prop := ∀ id, waits id → ¬ Under objects e name id

theorem Naming.Names.under {fits : String → Int → Prop} {m : MapPlaces} {field : String} {parts : List (String × Value)} (h : Naming.Names fits objects m) (one : field ∈ ["ids", "outer", "core"]) (there : objects[r.record]? = some (.record "Environment" parts)) (is : parts.lookup field = some (.object m.1)) :
    Naming.Names (fun name id => fits name id ∧ Under objects (.object r.record) name id) objects m := by
  obtain ⟨keys, values, held, ints, each⟩ := h
  refine ⟨keys, values, held, ints, fun name id is' => ⟨each name id is', ?_⟩⟩
  obtain ⟨place, key, value⟩ := is'
  exact ⟨field, one, _, parts, _, _, _, _, _, _, place, rfl, there, is, held.1, held.2.1, held.2.2.1, by simp [key]; rfl, value⟩
/-- Those that wait are found under their names: so says the record. -/
theorem Enrolled.under (h : Enrolled world r objects) : Enrolled world { r with means := fun name id => r.means name id ∧ Under objects (.object r.record) name id } objects := by
  obtain ⟨parts, there, is⟩ := h.facts .record
  have more {name : String} {id : Int} (is : r.Fits name id ∧ Under objects (.object r.record) name id) : Roll.Fits { r with means := fun name id => r.means name id ∧ Under objects (.object r.record) name id } name id := fun waits => ⟨is.1 waits, is.2⟩
  exact h.meaning (((h.facts .ids).under (r := r) (by simp) there is.ids).fit fun _ _ => more) (((h.facts .outer).under (r := r) (by simp) there is.outer).fit fun _ _ => more) (((h.facts .core).under (r := r) (by simp) there is.core).fit fun _ _ => more)
/-- What is said less of those that wait stands too. -/
theorem Enrolled.fits {means : String → Int → Prop} (h : Enrolled world { r with means } objects) (more : ∀ name id, means name id → r.means name id) : Enrolled world r objects :=
  Enrolled.meaning (r := { r with means }) (means := r.means) h ((h.facts .ids).fit fun name id fits waits => more name id (fits waits)) ((h.facts .outer).fit fun name id fits waits => more name id (fits waits)) ((h.facts .core).fit fun name id fits waits => more name id (fits waits))
theorem Goes.fits {means : String → Int → Prop} {state after : State} (h : Goes world { r with means } state after) (more : ∀ name id, means name id → r.means name id) : Goes world r state after := ⟨h.globals, h.output, h.sees, h.enrolled.fits more⟩
rests_on Enrolled.under
end Language.Kernel
