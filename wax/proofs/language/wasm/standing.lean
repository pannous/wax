/- What the values, the names and the variables of a running program are in its wasm: which words and references stand for
   which values, and where among the locals each name's value is. -/
import rows
import forms
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Value State)

/-- A name's place among the locals and its type; the first entry of a name counts. -/
abbrev Slots := List (String × localidx × Ty)

/-- No other name has this place. -/
def Slots.free (slots : Slots) (place : localidx) (key : String) : Prop := ∀ entry ∈ slots, entry.2.1 = place → entry.1 = key
def Slots.unused (slots : Slots) (place : localidx) : Prop := ∀ entry ∈ slots, entry.2.1 ≠ place

/-- This place is there for the name: no other name has it, and the name is new or stands there already. -/
def Slots.takes (slots : Slots) (key : String) (place : localidx) (size : Nat) (type : Ty) : Prop := slots.free place key ∧ place.toNat < size ∧ (slots.lookup key = none ∨ slots.lookup key = some (place, type))

/-- What these names hold, those names hold too. -/
def Slots.inside (known slots : Slots) : Prop := ∀ entry ∈ known, slots.lookup entry.1 = known.lookup entry.1

instance {slots : Slots} : Decidable (slots.free place key) := inferInstanceAs (Decidable (∀ entry ∈ slots, entry.2.1 = place → entry.1 = key))
instance {slots : Slots} : Decidable (slots.takes key place size type) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance {slots : Slots} : Decidable (slots.unused place) := inferInstanceAs (Decidable (∀ entry ∈ slots, entry.2.1 ≠ place))
instance {known slots : Slots} : Decidable (known.inside slots) := inferInstanceAs (Decidable (∀ entry ∈ known, slots.lookup entry.1 = known.lookup entry.1))

variable {functions : Array funcinst} {heap : Heap functions}

/-- A value of this type in a store, as the stack holds it. -/
inductive Stands (heap : Heap functions) (s : store) : Ty → Value → List val → Prop where
  | int : heap.holds s word n → Stands heap s .int (.int n) [int64 word]
  | truth : Stands heap s .truth (.truth yes) [number (.I32 (boolToU32 yes))]
  /-- a value nothing asks for: a statement's -/
  | nothing : Stands heap s .nothing value []
  | text : heap.text s v t → Stands heap s .text (.text t) [v]
  | case {made : Shape} {vs : List val} {parts : List Value} : heap.cases.lookup word = some made → heap.types made.place = some type →
      s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ → parts.length = made.parts.length → vs.length = made.parts.length →
      (∀ (i : Nat) type part v, made.parts[i]? = some type → parts[i]? = some part → vs[i]? = some v → Stands heap s type part [v]) →
      Stands heap s (.enum made.enum) (.case word parts) [.ref (.REF_STRUCT_ADDR address)]

  /-- An instance is held by its place, the same place among the objects of the store and of the forms. -/
  | record {made : Class} : heap.classes.lookup word = some made → heap.types made.place = some type → (heap.objects s)[place]? = some address →
      kind s address = some (type, some (.val (number (.I32 made.tag)))) → Stands heap s (.record word) (.object place) [.ref (.REF_STRUCT_ADDR address)]

/-- Several values, the last on top. -/
inductive StandAll (heap : Heap functions) (s : store) : List Ty → List Value → List val → Prop where
  | nil : StandAll heap s [] [] []
  | cons : Stands heap s type value one → StandAll heap s types values more → StandAll heap s (type :: types) (value :: values) (more ++ one)

theorem Stands.later (h : Stands heap s type value vs) (later : heap.Later s s') : Stands heap s' type value vs := by
  induction h with
  | int holds => exact .int (later.2.1 _ _ holds)
  | text is => exact .text (later.2.2.1 _ _ is)
  | case known typed there parts size _ ih => exact .case known typed (later.2.2.2.1 _ _ there ⟨_, _, known, typed⟩) parts size ih
  | record known typed there kind => have after := later.2.2.2.2 _ _ there; exact .record known typed after.1 (after.2.trans kind)
  | truth => exact .truth
  | nothing => exact .nothing
theorem StandAll.one (h : StandAll heap s [type] [value] vs) : Stands heap s type value vs := by
  cases h with | cons one none => cases none; simpa using one
theorem Stands.all (h : Stands heap s type value vs) : StandAll heap s [type] [value] vs := by simpa using StandAll.cons h .nil

theorem lookup_filtered {name key : String} {value : Value} {variables : List (String × Value)} (other : (name == key) = false) (h : variables.lookup name = some value) :
    (variables.filter (·.1 != key)).lookup name = some value := by
  induction variables with
  | nil => simp at h
  | cons first variables ih =>
    obtain ⟨k, v⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same =>
      simp only [beq_iff_eq] at same; subst same
      have : (name != key) = true := by simp [bne, other]
      rw [List.filter_cons, ite_eq_left this, List.lookup_cons]; simpa using h
    · next apart =>
      rw [List.filter_cons]; split
      · rw [List.lookup_cons, apart]; exact ih h
      · exact ih h

/-- An object as a struct: a tag, and each field's value at its place. -/
inductive Shaped (heap : Heap functions) (s : store) : Language.Forms.Object → structaddr → Prop where
  | record {made : Class} {vs : List val} {fields : List (String × Value)} : heap.classes.lookup word = some made → heap.types made.place = some type →
      s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ → vs.length = made.parts.length →
      (∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v]) →
      Shaped heap s (.record word fields) address

/-- The forms' objects are the store's, one by one. -/
structure Held (heap : Heap functions) (objects : List Language.Forms.Object) (s : store) : Prop where
  size : (heap.objects s).length = objects.length
  shaped : ∀ (place : Nat) object address, objects[place]? = some object → (heap.objects s)[place]? = some address → Shaped heap s object address

theorem Shaped.later {object : Language.Forms.Object} (h : Shaped heap s object address) (later : heap.Later s s') (kept : s'.STRUCTS[address]? = s.STRUCTS[address]?) : Shaped heap s' object address := by
  cases h with
  | record known typed there size holds =>
    exact .record known typed (kept.trans there) size fun i name type one two => let ⟨value, v, a, b, c⟩ := holds i name type one two; ⟨value, v, a, b, c.later later⟩
theorem Held.quiet {objects : List Language.Forms.Object} (h : Held heap objects s) (quiet : heap.Quiet s s') : Held heap objects s' where
  size := by rw [quiet.objects]; exact h.size
  shaped place object address one two := by
    rw [quiet.objects] at two
    exact (h.shaped place object address one two).later quiet.later (quiet.kept _ (List.mem_of_getElem? two))

/-- Each known name's value stands in its local, and each object in the store. -/
structure Good (heap : Heap functions) (size : Nat) (slots : Slots) (state : State) (s : store) (locals : Locals) : Prop where
  size_is : locals.size = size
  objects : Held heap state.objects s
  holds : ∀ key place type, slots.lookup key = some (place, type) → ∃ value v, state.locals.lookup key = some value ∧ At locals place v ∧ Stands heap s type value [v]

theorem Good.holds_later {state : State} (h : Good heap size slots state s locals) (later : heap.Later s s') :
    ∀ key place type, slots.lookup key = some (place, type) → ∃ value v, state.locals.lookup key = some value ∧ At locals place v ∧ Stands heap s' type value [v] :=
  fun key place type known => let ⟨value, v, a, b, c⟩ := h.holds key place type known; ⟨value, v, a, b, c.later later⟩
theorem Good.quiet {state : State} (h : Good heap size slots state s locals) (quiet : heap.Quiet s s') : Good heap size slots state s' locals :=
  ⟨h.size_is, h.objects.quiet quiet, h.holds_later quiet.later⟩

theorem lookup_mem {slots : List (String × α)} (h : slots.lookup key = some entry) : (key, entry) ∈ slots := by
  induction slots with
  | nil => simp at h
  | cons first slots ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_grows {slots : Slots} {name : String} {place : localidx} {type : Ty} (same : slots.lookup name = none ∨ slots.lookup name = some (place, type)) (h : slots.lookup key = some entry) :
    ((name, place, type) :: slots).lookup key = some entry := by
  rw [List.lookup_cons]
  split
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    rcases same with none | same
    · rw [none] at h; cases h
    · rw [same] at h; exact h
  · exact h

theorem Good.scratch {state : State} (h : Good heap size slots state s locals) (unused : slots.unused place) : Good heap size slots state s (locals.set! place.toNat v) :=
  ⟨by rw [size_set]; exact h.size_is, h.objects, fun key at_place type known =>
    let ⟨value, v, a, b, c⟩ := h.holds key at_place type known
    ⟨value, v, a, at_other (unused _ (lookup_mem known)) b, c⟩⟩

theorem Good.fewer {state : State} (h : Good heap size after state s locals) (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry) : Good heap size slots state s locals :=
  ⟨h.size_is, h.objects, fun key place type known => h.holds key place type (grows known)⟩
theorem Good.scratches {state : State} (h : Good heap size slots state s locals) (l_unused : slots.unused l) (r_unused : slots.unused r) (o_unused : slots.unused o) :
    Good heap size slots state s (((locals.set! r.toNat a).set! l.toNat b).set! o.toNat c) := ((h.scratch r_unused).scratch l_unused).scratch o_unused

/-- Writing a name: its new value stands in its local, every other name's where it stood. -/
theorem Good.write {state : State} (h : Good heap size slots state s locals) (free : slots.free place key) (inside : place.toNat < size) (stands : Stands heap s type value [v]) :
    Good heap size ((key, place, type) :: slots) (state.write key value) s (locals.set! place.toNat (some v)) := by
  have write : state.write key value = { state with locals := Language.Forms.replaced key value state.locals } := by
    simp [State.write]
  rw [write]
  refine ⟨by rw [size_set]; exact h.size_is, h.objects, fun name at_place at_type known => ?_⟩
  rw [List.lookup_cons] at known
  split at known
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    cases known
    exact ⟨value, v, by simp [Language.Forms.replaced], at_same (by rw [h.size_is]; exact inside), stands⟩
  · next is =>
    have other : (name == key) = false := by simpa using is
    obtain ⟨old, w, read, there, good⟩ := h.holds name at_place at_type known
    refine ⟨old, w, ?_, at_other (fun same => ?_) there, good⟩
    · show List.lookup name (Language.Forms.replaced key value state.locals) = some old
      rw [Language.Forms.replaced, List.lookup_cons, other]
      exact lookup_filtered other read
    · have : name = key := free _ (lookup_mem known) same
      simp [this] at other

theorem StandAll.later (h : StandAll heap s types values vs) (later : heap.Later s s') : StandAll heap s' types values vs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (one.later later) ih

theorem Stands.single (h : Stands heap s type value vs) (some_value : type ≠ .nothing) : ∃ v, vs = [v] := by
  cases h with
  | nothing => exact absurd rfl some_value
  | _ => exact ⟨_, rfl⟩

theorem Slots.inside.grows {known slots : Slots} (h : known.inside slots) : ∀ {key entry}, known.lookup key = some entry → slots.lookup key = some entry :=
  fun found => (h _ (lookup_mem found)).trans found
end Language.Wasm
