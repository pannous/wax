/- What the values, the names and the variables of a running program are in its wasm: which words and references stand for
   which values, and where among the locals each name's value is. -/
import rows
import arrays
import forms
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State)

/-- What a local is kept for: a name of the program's own, or a function whose arguments are still computed. -/
inductive Key where | own (name : String) | asked (depth : Nat) deriving DecidableEq, Repr
instance : Coe String Key := ⟨.own⟩
/-- The functions whose arguments are being computed. -/
abbrev Pins := Nat → Option Value
def Pins.known (pins : Pins) (state : State) : Key → Option Value | .own name => state.locals.lookup name | .asked depth => pins depth
/-- A name's place among the locals and its type; the first entry of a name counts. -/
abbrev Slots := List (Key × localidx × Ty)

/-- No other name has this place. -/
def Slots.free (slots : Slots) (place : localidx) (key : Key) : Prop := ∀ entry ∈ slots, entry.2.1 = place → entry.1 = key
def Slots.unused (slots : Slots) (place : localidx) : Prop := ∀ entry ∈ slots, entry.2.1 ≠ place

/-- This place is there for the name: no other name has it, and the name is new or stands there already. -/
def Slots.takes (slots : Slots) (key : Key) (place : localidx) (size : Nat) (type : Ty) : Prop := slots.free place key ∧ place.toNat < size ∧ (slots.lookup key = none ∨ slots.lookup key = some (place, type))

/-- What these names hold, those names hold too. -/
def Slots.inside (known slots : Slots) : Prop := ∀ entry ∈ known, slots.lookup entry.1 = known.lookup entry.1

instance {slots : Slots} : Decidable (slots.free place key) := inferInstanceAs (Decidable (∀ entry ∈ slots, entry.2.1 = place → entry.1 = key))
instance {slots : Slots} : Decidable (slots.takes key place size type) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance {slots : Slots} : Decidable (slots.unused place) := inferInstanceAs (Decidable (∀ entry ∈ slots, entry.2.1 ≠ place))
instance {known slots : Slots} : Decidable (known.inside slots) := inferInstanceAs (Decidable (∀ entry ∈ known, slots.lookup entry.1 = known.lookup entry.1))

variable {functions : Array funcinst} {heap : Heap functions}

/-- A value of this type in a store, as the stack holds it. -/
inductive Stands (heap : Heap functions) (s : Memory) : Ty → Value → List val → Prop where
  | int : heap.holds s word n → Stands heap s .int (.int n) [int64 word]
  | small : heap.holds s word n → n.natAbs < 2 ^ bits → Stands heap s (.small bits) (.int n) [int64 word]
  /-- a word that is the word of no int stands where an int does; an operation on ints says nothing of it -/
  | bare : word.toBitVec.toInt = n → ¬ Small n → Stands heap s .int (.bare n) [int64 word]
  /-- the lower half of a word an int stands as -/
  | narrow : Worded heap.holds s word value → Stands heap s .narrow value [number (.I32 word.toUInt32)]
  | truth : Stands heap s .truth (.truth yes) [number (.I32 (boolToU32 yes))]
  /-- a value nothing asks for: a statement's -/
  | nothing : Stands heap s .nothing value []
  | text : heap.text s v t → Stands heap s .text (.text t) [v]
  | case {made : Shape} {vs : List val} {parts : List Value} : heap.cases.lookup word = some made → heap.types made.place = some type →
      s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ → parts.length = made.parts.length → vs.length = made.parts.length →
      (∀ (i : Nat) type part v, made.parts[i]? = some type → parts[i]? = some part → vs[i]? = some v → Stands heap s type part [v]) →
      Stands heap s (.enum made.enum) (.case word parts) [.ref (.REF_STRUCT_ADDR address)]

  /-- An object is held by its place, the same place among the objects of the store and of the forms. -/
  | record : s.placed[place]? = some (address, .record word) → Stands heap s (.record word) (.object place) [.ref (.REF_STRUCT_ADDR address)]
  | list : s.placed[place]? = some (address, .list item) → Stands heap s (.list item) (.object place) [.ref (.REF_STRUCT_ADDR address)]
  /-- a list that is only read: its items may be missing for all its reader knows -/
  | seen : s.placed[place]? = some (address, .list inner) → inner.seen_as item → Stands heap s (.seen item) (.object place) [.ref (.REF_STRUCT_ADDR address)]
  /-- a function without its place in the table: one that keeps nothing is nothing, so nobody reads what stands there; another is the struct of the
      variables it keeps -/
  | free {made : Closure} : heap.closures.lookup key = some made → made.kept = none → Stands heap s (.inner key) (.function key []) [v]
  | inner {made : Closure} {held : List (String × Value)} {vs : List val} : heap.closures.lookup key = some made → made.kept = some place → heap.types place = some type →
      s.STRUCTS[address]? = some ⟨type, (vs.map .val).toArray⟩ → held.map (·.1) = made.captured.map (·.1) → vs.length = made.captured.length →
      (∀ (i : Nat) name type entry v, made.captured[i]? = some (name, type) → held[i]? = some entry → vs[i]? = some v → Stands heap s type entry.2 [v]) →
      Stands heap s (.inner key) (.function key held) [.ref (.REF_STRUCT_ADDR address)]
  /-- a function as any of its kind: a struct of its place in the table and of itself without it -/
  | closure {made : Closure} : heap.closures.lookup key = some made → (slot, kind) ∈ made.slots → heap.closing = some place → heap.types place = some type →
      s.STRUCTS[address]? = some ⟨type, #[.val (number (.I32 (heap.base + UInt32.ofNat slot))), .val beside]⟩ → Stands heap s (.inner key) (.function key held) [beside] →
      Stands heap s (.function kind) (.function key held) [.ref (.REF_STRUCT_ADDR address)]
  /-- a value that may be missing: no reference, or a box with it -/
  | absent : Stands heap s (.optional item) .nothing [.ref .REF_NULL_ADDR]
  | boxed : heap.boxes.lookup item = some place → heap.types place = some type → s.STRUCTS[address]? = some ⟨type, #[.val v]⟩ → item = .int ∨ item = .truth → Stands heap s item value [v] →
      Stands heap s (.optional item) value [.ref (.REF_STRUCT_ADDR address)]
  | present : item.refers = true → Stands heap s item value [v] → Stands heap s (.optional item) value [v]
  /-- a value of any type: nothing, an int in its box, or another as the reference it is -/
  | any_none : Stands heap s .any .nothing [.ref .REF_NULL_ADDR]
  | any_int : Stands heap s (.optional .int) (.int n) [v] → Stands heap s .any (.int n) [v]
  | any_there : (∀ n, value ≠ .int n) → value ≠ .nothing → Stands heap s .any value [.ref (.REF_STRUCT_ADDR address)]

/-- Several values, the last on top. -/
inductive StandAll (heap : Heap functions) (s : Memory) : List Ty → List Value → List val → Prop where
  | nil : StandAll heap s [] [] []
  | cons : Stands heap s type value one → StandAll heap s types values more → StandAll heap s (type :: types) (value :: values) (more ++ one)

theorem Worded.later (h : Worded holds s word value) (later : ∀ word n, holds s word n → holds s' word n) : Worded holds s' word value := by
  unfold Worded at *; split at h <;> first | exact later _ _ h | exact h
theorem Stands.later (h : Stands heap s type value vs) (later : heap.Later s s') : Stands heap s' type value vs := by
  induction h with
  | int holds => exact .int (later.2.1 _ _ holds)
  | bare is large => exact .bare is large
  | small holds few => exact .small (later.2.1 _ _ holds) few
  | narrow is => exact .narrow (is.later later.2.1)
  | text is => exact .text (later.2.2.1 _ _ is)
  | any_none => exact .any_none
  | any_int _ ih => exact .any_int ih
  | any_there other there => exact .any_there other there
  | case known typed there parts size _ ih => exact .case known typed (later.2.2.2.1 _ _ there ⟨_, Heap.case_frozen known, typed⟩) parts size ih
  | record there => exact .record (later.2.2.2.2 _ _ there)
  | list there => exact .list (later.2.2.2.2 _ _ there)
  | seen there as_ => exact .seen (later.2.2.2.2 _ _ there) as_
  | truth => exact .truth
  | nothing => exact .nothing
  | free known none => exact .free known none
  | absent => exact .absent
  | present refers _ ih => exact .present refers ih
  | boxed known typed there plain _ ih => exact .boxed known typed (later.2.2.2.1 _ _ there ⟨_, Heap.box_frozen known, typed⟩) plain ih
  | inner known kept typed there names size _ ih => exact .inner known kept typed (later.2.2.2.1 _ _ there ⟨_, Heap.kept_frozen known kept, typed⟩) names size ih
  | closure known slot closing typed there _ ih => exact .closure known slot closing typed (later.2.2.2.1 _ _ there ⟨_, Heap.closing_frozen closing, typed⟩) ih
theorem StandAll.one (h : StandAll heap s [type] [value] vs) : Stands heap s type value vs := by
  cases h with | cons one none => cases none; simpa using one
theorem Stands.all (h : Stands heap s type value vs) : StandAll heap s [type] [value] vs := by simpa using StandAll.cons h .nil

/-- A reference is one to a struct. -/
theorem Stands.reference (h : Stands heap s type value vs) (refers : type.refers = true) : ∃ address, vs = [.ref (.REF_STRUCT_ADDR address)] := by
  cases h with
  | text is => obtain ⟨address, rfl⟩ := heap.text_held is; exact ⟨address, rfl⟩
  | case | record | list | seen | closure => exact ⟨_, rfl⟩
  | _ => simp [Ty.refers] at refers
theorem Ty.fits_cases {type wider : Ty} (fits : type.fits wider) : type = wider ∨ (∃ bits, type = .small bits ∧ (wider = .int ∨ ∃ more, wider = .small more ∧ bits ≤ more)) ∨ (type.refers = true ∧ wider = .optional type) ∨
    (wider = .any ∧ (type.refers = true ∨ ∃ item, type = .optional item ∧ (item = .int ∨ item = .truth ∨ item.refers = true))) ∨
    (∃ inner item, inner.seen_as item ∧ (type = .list inner ∧ (wider = .seen item ∨ wider = .optional (.seen item)) ∨ type = .optional (.list inner) ∧ wider = .optional (.seen item))) := by
  unfold Ty.fits at fits
  split at fits
  · exact .inr (.inl ⟨_, rfl, .inr ⟨_, rfl, fits⟩⟩)
  · exact .inr (.inl ⟨_, rfl, .inl rfl⟩)
  · exact .inr (.inr (.inr (.inr ⟨_, _, fits, .inl ⟨rfl, .inl rfl⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, fits, .inl ⟨rfl, .inr rfl⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, fits, .inr ⟨rfl, rfl⟩⟩)))
  · rcases fits with rfl | ⟨refers, rfl⟩
    · exact .inl rfl
    · exact .inr (.inr (.inl ⟨refers, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, .inr ⟨_, rfl, fits⟩⟩)))
  · rcases fits with rfl | refers
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inl ⟨rfl, .inl refers⟩)))
  · exact .inl fits
/-- A reference to a value of a known type is one to a value of any. -/
theorem Stands.any_of (h : Stands heap s type value vs) (refers : type.refers = true) : Stands heap s .any value vs := by
  obtain ⟨_, rfl⟩ := h.reference refers
  cases h <;> first | cases refers; done | exact .any_there (fun _ is => by cases is) (fun is => by cases is)
theorem Stands.fitted {type wider : Ty} (h : Stands heap s type value vs) (fits : type.fits wider) : Stands heap s wider value vs := by
  rcases Ty.fits_cases fits with rfl | ⟨bits, rfl, rfl | ⟨more, rfl, less⟩⟩ | ⟨refers, rfl⟩ | ⟨rfl, refers | ⟨_, rfl, held⟩⟩ | ⟨inner, item, as_, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · cases h with | small holds few => exact .int holds
  · cases h with | small holds few => exact .small holds (Nat.lt_of_lt_of_le few (Nat.pow_le_pow_right (by decide) less))
  · obtain ⟨_, rfl⟩ := h.reference refers; exact .present refers h
  · exact h.any_of refers
  · cases h with
    | absent => exact .any_none
    | present refers inner => exact inner.any_of refers
    | boxed known typed there plain inner =>
      cases inner <;> first | exact .any_int (.boxed known typed there plain (.int ‹_›)) | (rcases plain with h | h <;> cases h; done) | exact .any_there (fun _ is => by cases is) (fun is => by cases is)
  · cases h with | list there => exact .seen there as_
  · cases h with | list there => exact .present rfl (.seen there as_)
  · cases h with
    | absent => exact .absent
    | boxed _ _ _ plain => rcases plain with h | h <;> cases h
    | present _ inner => cases inner with | list there => exact .present rfl (.seen there as_)
theorem StandAll.fitted (h : StandAll heap s types values vs) : ∀ {more}, Ty.all_fit types more → StandAll heap s more values vs := by
  induction h with
  | nil => intro more fits; cases more with | nil => exact .nil | cons => cases fits
  | cons one _ ih => intro more fits; cases more with | nil => cases fits | cons => exact .cons (one.fitted fits.1) (ih fits.2)
/-- A value of a type that has numbers is one of them. -/
theorem Stands.numbered (h : Stands heap s type value vs) (some_number : type.has 0) : (∃ n word, value = .int n ∧ vs = [int64 word] ∧ heap.holds s word n ∧ type.has n) ∨ ∃ n, value = .bare n := by
  cases h with
  | int holds => exact .inl ⟨_, _, rfl, rfl, holds, trivial⟩
  | small holds few => exact .inl ⟨_, _, rfl, rfl, holds, few⟩
  | bare => exact .inr ⟨_, rfl⟩
  | _ => exact absurd some_number (by simp [Ty.has])
theorem Stands.whole (h : Stands heap s .int value vs) : (∃ n word, value = .int n ∧ vs = [int64 word] ∧ heap.holds s word n) ∨ ∃ n, value = .bare n :=
  (h.numbered trivial).imp (fun ⟨n, word, one, two, holds, _⟩ => ⟨n, word, one, two, holds⟩) id
theorem Stands.object (h : Stands heap s (.list item) value vs) : ∃ place, value = .object place := by cases h; exact ⟨_, rfl⟩
/-- A value where an int is asked is a word. -/
theorem Stands.is_word (h : Stands heap s .int value vs) : ∃ word, vs = [int64 word] ∧ Worded heap.holds s word value := by
  cases h with
  | int holds => exact ⟨_, rfl, holds⟩
  | bare is large => exact ⟨_, rfl, is, large⟩
theorem Stands.of_word (is : Worded heap.holds s word value) : Stands heap s .int value [int64 word] := by
  unfold Worded at is
  split at is
  · exact .int is
  · exact .bare is.1 is.2
  · exact is.elim
theorem Stands.of_number (has : Ty.has type n) (holds : heap.holds s word n) : Stands heap s type (.int n) [int64 word] := by
  cases type <;> first | exact .int holds | exact .small holds has | exact absurd has (by simp [Ty.has])
/-- With a number a type has every one that is no larger. -/
theorem Ty.has.less {type : Ty} (h : type.has n) (less : m.natAbs ≤ n.natAbs) : type.has m := by
  cases type <;> simp only [Ty.has] at h ⊢; omega

theorem lookup_replaced {name key : String} {value : Value} (other : (name == key) = false) : ∀ {variables : List (String × Value)}, (Language.Forms.replaced key value variables).lookup name = variables.lookup name := by
  intro variables
  rw [Language.Forms.replaced, List.lookup_cons, other]
  induction variables with
  | nil => rfl
  | cons first variables ih =>
    obtain ⟨k, v⟩ := first
    by_cases same : k = key
    · subst same; simpa [List.lookup_cons, other] using ih
    · rw [List.filter_cons_of_pos (by simpa using same), List.lookup_cons, List.lookup_cons]; cases name == k <;> simp_all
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

/-- Where a list keeps its items: how many, in which array, from which place on; and up to which place other lists share the array. -/
structure Span where
  count : u32
  array : arrayaddr
  start : u32
  shares : u32
def Span.fields (span : Span) : Array fieldval :=
  #[.val (number (.I32 span.count)), .val (.ref (.REF_ARRAY_ADDR span.array)), .val (number (.I32 span.start)), .val (number (.I32 span.shares))]
/-- The place after the list's last item. -/
def Span.stop (span : Span) : Nat := span.start.toNat + span.count.toNat
/-- The struct here is a list's, with this span. -/
def Memory.spans (s : Memory) (address : structaddr) (span : Span) : Prop := ∃ type, s.STRUCTS[address]? = some ⟨type, span.fields⟩

/-- What two lists of one array know of each other: neither reads past what the other holds for shared, and one of them holds all of the array for shared. -/
def Memory.beside (s : Memory) (first second : Span) : Prop := first.stop ≤ second.shares.toNat ∧ second.stop ≤ first.shares.toNat ∧
  ∀ kept, s.ARRAYS[first.array]? = some kept → first.shares.toNat = kept.FIELDS.size ∨ second.shares.toNat = kept.FIELDS.size
theorem Memory.beside.turned {s : Memory} (h : s.beside first second) (same : first.array = second.array) : s.beside second first :=
  ⟨h.2.1, h.1, fun kept is => (h.2.2 kept (same ▸ is)).symm⟩

/-- An object as a struct of its type: an instance's fields' values, each at its place, or a list's span and its items in the array. -/
inductive Shaped (heap : Heap functions) (s : Memory) : Language.Forms.Object → structaddr × Ty → Prop where
  | record {made : Class} {vs : List val} {fields : List (String × Value)} : heap.classes.lookup word = some made → heap.types made.place = some type →
      s.STRUCTS[address]? = some ⟨type, ((made.front ++ vs).map .val).toArray⟩ → vs.length = made.parts.length →
      (∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v]) →
      Shaped heap s (.record word fields) (address, .record word)
  | list {span : Span} {held : arrayinst} {items : List Value} : s.spans address span → span.array ∈ s.arrays → s.ARRAYS[span.array]? = some held →
      held.FIELDS.size < 2 ^ 32 → (∀ field ∈ held.FIELDS, ∃ v, field = .val v) → span.count.toNat = items.length → span.stop ≤ held.FIELDS.size → span.shares.toNat ≤ held.FIELDS.size → (span.start = 0 ∨ span.shares.toNat = held.FIELDS.size) →
      (∀ (i : Nat) value, items[i]? = some value → ∃ v, held.FIELDS[span.start.toNat + i]? = some (.val v) ∧ Stands heap s item value [v]) →
      Shaped heap s (.list items) (address, .list item)

/-- What is shared has its value in its global, where it has one; and of a constant the module says whether it has. -/
structure Shared.Holds (shared : Shared) (heap : Heap functions) (s : Memory) (value : Option Value) : Prop where
  held : ∀ given, value = some given → ∃ kept, s.GLOBALS[shared.held]? = some kept ∧ Stands heap s shared.type given [kept.VALUE]
  filled : ∀ address, shared.filled = some address → ∃ kept, s.GLOBALS[address]? = some kept ∧ kept.VALUE = number (.I32 (boolToU32 value.isSome))
theorem Shared.Holds.later {shared : Shared} {value : Option Value} (h : shared.Holds heap s value) (later : heap.Later s s') (same : ∀ address ∈ shared.places, s'.GLOBALS[address]? = s.GLOBALS[address]?) : shared.Holds heap s' value where
  held given is := let ⟨kept, there, stands⟩ := h.held given is; ⟨kept, (same _ (by simp [Shared.places])).trans there, stands.later later⟩
  filled address is := let ⟨kept, there, yes⟩ := h.filled address is; ⟨kept, (same _ (by simp [Shared.places, is])).trans there, yes⟩

/-- The forms' objects are the store's, one by one; and where two lists share an array, each knows how far the other reads in it. -/
structure Held (heap : Heap functions) (objects : List Language.Forms.Object) (globals : List (String × Value)) (world : Language.Host.World) (s : Memory) : Prop where
  size : s.placed.length = objects.length
  shaped : ∀ (place : Nat) object entry, objects[place]? = some object → s.placed[place]? = some entry → Shaped heap s object entry
  apart : ∀ (one two : Nat) (a b : structaddr) (type other : Ty) (first second : Span), one ≠ two → s.placed[one]? = some (a, .list type) → s.placed[two]? = some (b, .list other) →
    s.spans a first → s.spans b second → first.array = second.array → s.beside first second
  shared : ∀ key shared, heap.shared.lookup key = some shared → shared.Holds heap s (globals.lookup key)
  outside : heap.outside s world

theorem Shaped.later {object : Language.Forms.Object} (h : Shaped heap s object entry) (later : heap.Later s s') (kept : s'.STRUCTS[entry.1]? = s.STRUCTS[entry.1]?)
    (items : ∀ array ∈ s.arrays, array ∈ s'.arrays ∧ s'.ARRAYS[array]? = s.ARRAYS[array]?) : Shaped heap s' object entry := by
  cases h with
  | record known typed there size holds =>
    exact .record known typed (kept.trans there) size fun i name type one two => let ⟨value, v, a, b, c⟩ := holds i name type one two; ⟨value, v, a, b, c.later later⟩
  | list spans own there few plain count room shares start holds =>
    obtain ⟨own, same⟩ := items _ own
    exact .list (let ⟨type, is⟩ := spans; ⟨type, kept.trans is⟩) own (same.trans there) few plain count room shares start fun i value is => let ⟨v, a, b⟩ := holds i value is; ⟨v, a, b.later later⟩
theorem Memory.spans.one {s : Memory} (h : s.spans address span) (other : s.spans address span') : span = span' := by
  obtain ⟨_, one⟩ := h; obtain ⟨_, two⟩ := other
  have same := one.symm.trans two
  simp only [Option.some.injEq, structinst.mk.injEq, Span.fields, Array.mk.injEq, List.cons.injEq, fieldval.val.injEq, number] at same
  cases span; cases span'; simp_all
theorem Held.own_array {objects : List Language.Forms.Object} {s : Memory} {place : Nat} {item : Ty} (h : Held heap objects globals world s) (there : s.placed[place]? = some (address, .list item)) (is : s.spans address span) : span.array ∈ s.arrays := by
  have inside : place < objects.length := h.size ▸ (List.getElem?_eq_some_iff.mp there).1
  have shaped := h.shaped _ _ _ (List.getElem?_eq_getElem inside) there
  generalize objects[place] = one at shaped
  cases shaped with | list spans own => exact is.one spans ▸ own
theorem Held.shared_later {objects : List Language.Forms.Object} (h : Held heap objects globals world s) (later : heap.Later s s') (same : s'.GLOBALS = s.GLOBALS) :
    ∀ key shared, heap.shared.lookup key = some shared → shared.Holds heap s' (globals.lookup key) :=
  fun key shared known => (h.shared key shared known).later later fun _ _ => by rw [same]
theorem Held.calm {objects : List Language.Forms.Object} (h : Held heap objects globals world s) (quiet : heap.Calm s s') (outside : heap.outside s' world') : Held heap objects globals world' s' where
  size := by rw [quiet.objects]; exact h.size
  shaped place object entry one two := by
    rw [quiet.objects] at two
    exact (h.shaped place object entry one two).later quiet.later (quiet.kept _ (List.mem_of_getElem? two)) fun array member => ⟨quiet.arrays ▸ member, quiet.items array member⟩
  apart one two a b type other first second no at_one at_two is_one is_two := by
    rw [quiet.objects] at at_one at_two
    have is_one : s.spans a first := let ⟨type, is⟩ := is_one; ⟨type, (quiet.kept _ (List.mem_of_getElem? at_one)).symm.trans is⟩
    have is_two : s.spans b second := let ⟨type, is⟩ := is_two; ⟨type, (quiet.kept _ (List.mem_of_getElem? at_two)).symm.trans is⟩
    intro same
    have ⟨a, b, c⟩ := h.apart one two a b type other first second no at_one at_two is_one is_two same
    exact ⟨a, b, fun kept is => c kept ((quiet.items _ (h.own_array at_one is_one)).symm.trans is)⟩
  shared key shared known := (h.shared key shared known).later quiet.later (quiet.globals _ (lookup_mem known))
  outside := outside
theorem Held.quiet {objects : List Language.Forms.Object} (h : Held heap objects globals world s) (quiet : heap.Quiet s s') : Held heap objects globals world s' := h.calm quiet.toCalm (quiet.still _ h.outside)

/-- Each known name's value stands in its local, and each object in the store. -/
structure Good (heap : Heap functions) (pins : Pins) (size : Nat) (slots : Slots) (state : State) (s : Memory) (locals : Locals) : Prop where
  size_is : locals.size = size
  objects : Held heap state.objects state.globals state.world s
  holds : ∀ key place type, slots.lookup key = some (place, type) → ∃ value v, pins.known state key = some value ∧ At locals place v ∧ Stands heap s type value [v]

theorem Good.holds_later {state : State} (h : Good heap pins size slots state s locals) (later : heap.Later s s') :
    ∀ key place type, slots.lookup key = some (place, type) → ∃ value v, pins.known state key = some value ∧ At locals place v ∧ Stands heap s' type value [v] :=
  fun key place type known => let ⟨value, v, a, b, c⟩ := h.holds key place type known; ⟨value, v, a, b, c.later later⟩
theorem Good.quiet {state : State} (h : Good heap pins size slots state s locals) (quiet : heap.Quiet s s') : Good heap pins size slots state s' locals :=
  ⟨h.size_is, h.objects.quiet quiet, h.holds_later quiet.later⟩


theorem lookup_grows {slots : Slots} {key name : Key} {place : localidx} {type : Ty} (same : slots.lookup name = none ∨ slots.lookup name = some (place, type)) (h : slots.lookup key = some entry) :
    ((name, place, type) :: slots).lookup key = some entry := by
  rw [List.lookup_cons]
  split
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    rcases same with none | same
    · rw [none] at h; cases h
    · rw [same] at h; exact h
  · exact h

theorem Good.scratch {state : State} (h : Good heap pins size slots state s locals) (unused : slots.unused place) : Good heap pins size slots state s (locals.set! place.toNat v) :=
  ⟨by rw [size_set]; exact h.size_is, h.objects, fun key at_place type known =>
    let ⟨value, v, a, b, c⟩ := h.holds key at_place type known
    ⟨value, v, a, at_other (unused _ (lookup_mem known)) b, c⟩⟩

theorem Good.fewer {state : State} (h : Good heap pins size after state s locals) (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry) : Good heap pins size slots state s locals :=
  ⟨h.size_is, h.objects, fun key place type known => h.holds key place type (grows known)⟩
theorem Good.scratches {state : State} (h : Good heap pins size slots state s locals) (l_unused : slots.unused l) (r_unused : slots.unused r) (o_unused : slots.unused o) :
    Good heap pins size slots state s (((locals.set! r.toNat a).set! l.toNat b).set! o.toNat c) := ((h.scratch r_unused).scratch l_unused).scratch o_unused

/-- Writing a name: its new value stands in its local, every other name's where it stood. -/
theorem Good.write {state : State} {key : String} (h : Good heap pins size slots state s locals) (free : slots.free place key) (inside : place.toNat < size) (stands : Stands heap s type value [v]) :
    Good heap pins size ((key, place, type) :: slots) (state.write key value) s (locals.set! place.toNat (some v)) := by
  have write : state.write key value = { state with locals := Language.Forms.replaced key value state.locals } := by
    simp [State.write]
  rw [write]
  refine ⟨by rw [size_set]; exact h.size_is, h.objects, fun name at_place at_type known => ?_⟩
  rw [List.lookup_cons] at known
  split at known
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    cases known
    exact ⟨value, v, by simp [Pins.known, Language.Forms.replaced], at_same (by rw [h.size_is]; exact inside), stands⟩
  · next is =>
    have other : (name == key) = false := by simpa using is
    obtain ⟨old, w, read, there, good⟩ := h.holds name at_place at_type known
    refine ⟨old, w, ?_, at_other (fun same => ?_) there, good⟩
    · cases name with
      | asked depth => exact read
      | own name =>
        have other : (name == key) = false := beq_eq_false_iff_ne.mpr fun same => by simp [same] at is
        show List.lookup name (Language.Forms.replaced key value state.locals) = some old
        rw [Language.Forms.replaced, List.lookup_cons, other]
        exact lookup_filtered other read
    · have : name = .own key := free _ (lookup_mem known) same
      simp [this] at other

/-- While a function's arguments are computed the function waits in a local. -/
def Pins.asking (pins : Pins) (depth : Nat) (function : Value) : Pins := fun other => if other = depth then some function else pins other
theorem Good.asking {state : State} (h : Good heap pins size slots state s locals) (unused : slots.unused place) (inside : place.toNat < size) (stands : Stands heap s type function [v]) :
    Good heap (pins.asking depth function) size ((.asked depth, place, type) :: slots) state s (locals.set! place.toNat (some v)) := by
  refine ⟨by rw [size_set]; exact h.size_is, h.objects, fun name at_place at_type known => ?_⟩
  rw [List.lookup_cons] at known
  split at known
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    cases known
    exact ⟨function, v, by simp [Pins.known, Pins.asking], at_same (by rw [h.size_is]; exact inside), stands⟩
  · next is =>
    obtain ⟨old, w, read, there, good⟩ := h.holds name at_place at_type known
    refine ⟨old, w, ?_, at_other (unused _ (lookup_mem known)) there, good⟩
    cases name with
    | own => exact read
    | asked other =>
      have : other ≠ depth := fun same => by simp [same] at is
      simpa [Pins.known, Pins.asking, this] using read
/-- Then it is waited for no more. -/
theorem Good.asked {state : State} (h : Good heap (pins.asking depth function) size after state s locals) (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry)
    (fresh : slots.lookup (.asked depth) = none) : Good heap pins size slots state s locals := by
  refine ⟨h.size_is, h.objects, fun name at_place at_type known => ?_⟩
  obtain ⟨old, w, read, more⟩ := h.holds name at_place at_type (grows known)
  refine ⟨old, w, ?_, more⟩
  cases name with
  | own => exact read
  | asked other =>
    have : other ≠ depth := fun same => by rw [same, fresh] at known; cases known
    simpa [Pins.known, Pins.asking, this] using read

theorem StandAll.later (h : StandAll heap s types values vs) (later : heap.Later s s') : StandAll heap s' types values vs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (one.later later) ih

theorem Stands.single (h : Stands heap s type value vs) (some_value : type ≠ .nothing) : ∃ v, vs = [v] := by
  cases h with
  | nothing => exact absurd rfl some_value
  | _ => exact ⟨_, rfl⟩

/-- What stands as any value is an int in its box or no int. -/
theorem Stands.maybe_int (h : Stands heap s type value vs) (held : type = .optional .int ∨ type = .any) : Stands heap s (.optional .int) value vs ∨ ∀ n, value ≠ .int n := by
  rcases held with rfl | rfl
  · exact .inl h
  · cases h with
    | any_none => exact .inl .absent
    | any_int is => exact .inl is
    | any_there other => exact .inr other
/-- A value of a type that asks for one is not missing. -/
theorem Stands.there (h : Stands heap s type value [v]) (sure : type.sure = true) : value ≠ .nothing := by
  rintro rfl
  cases h with
  | absent | boxed | present | any_none | any_there => cases sure
  | narrow is => exact is

theorem Slots.inside.grows {known slots : Slots} (h : known.inside slots) : ∀ {key entry}, known.lookup key = some entry → slots.lookup key = some entry :=
  fun found => (h _ (lookup_mem found)).trans found

/-! ### What a function that does an operation is asked -/

/-- The function at this place does the operation: called with what stands for the operation's values, it leaves the objects
    and the value the operation gives, or it ends as the operation does; nothing is said where that needs too much room. -/
def Heap.Operates (heap : Heap functions) (m : moduleinst) (x : funcidx) (operation : String) (takes : List Ty) (gives : Ty) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under values vs type rest after outcome} {state : State}, heap.ready s → Held heap state.objects state.globals state.world s → StandAll heap s takes values vs →
    Within d (s, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      state.outgrown operation values = true ∨ ∃ s' : Memory, heap.Later s s' ∧ Held heap (state.operate operation values).1.objects (state.operate operation values).1.globals (state.operate operation values).1.world s' ∧
        ((∃ value vs', (state.operate operation values).2 = .value value ∧ Stands heap s' gives value vs' ∧ Within d (s', own) (under ++ pushed vs') rest after outcome) ∨
          (after = ((s' : store), own) ∧ ∃ t exception, (state.operate operation values).2 = .raised (.text t) ∧ heap.raised s' exception t ∧ outcome = .thrown exception))

/-- What does an operation on a list whose items may be missing, and the same on one whose items are all there, does it on one that is only read. -/
theorem Heap.Operates.seen {heap : Heap functions} (one : heap.Operates m x operation (.list (.optional item) :: more) gives) (one_fits : gives.fits wider)
    (two : heap.Operates m x operation (.list item :: more) gives') (two_fits : gives'.fits wider) : heap.Operates m x operation (.seen item :: more) wider := by
  have wide {type : Ty} {takes : List Ty} (operates : heap.Operates m x operation takes type) (fits : type.fits wider) : heap.Operates m x operation takes wider := by
    obtain ⟨address, there, does⟩ := operates
    refine ⟨address, there, fun ready held stands ends => (does ready held stands ends).imp id fun ⟨s', later, held', h⟩ => ⟨s', later, held', h.imp (fun ⟨value, vs, is, stands, h⟩ => ⟨value, vs, is, stands.fitted fits, h⟩) id⟩⟩
  obtain ⟨address, there, one⟩ := wide one one_fits
  obtain ⟨_, there', two⟩ := wide two two_fits
  cases there.symm.trans there'
  refine ⟨address, there, fun ready held stands ends => ?_⟩
  cases stands with | cons first others =>
  cases first with | seen at_ as_ =>
  rcases as_ with rfl | ⟨_, rfl⟩
  · exact one ready held (.cons (.list at_) others) ends
  · exact two ready held (.cons (.list at_) others) ends

/-- This code raises the text. -/
def Heap.Refuses (heap : Heap functions) (m : moduleinst) (code : List instr) (t : String) : Prop :=
  ∀ {d} {s : Memory} {locals after outcome}, heap.ready s → Within d (s, ⟨locals, m⟩) [] code after outcome →
    ∃ (s' : Memory) (exception : exnaddr), heap.Quiet s s' ∧ heap.raised s' exception t ∧ after = ((s' : store), ⟨locals, m⟩) ∧ outcome = .thrown exception

/-- The module's own types stand behind each list. -/
def Heap.Listed (heap : Heap functions) (m : moduleinst) : Prop := ∀ item (made : Listing), heap.lists.lookup item = some made →
  (∃ type fields, heap.types made.place = some type ∧ m.TYPES[made.place.toNat]? = some type ∧ expanddt type = some (.STRUCT fields) ∧ fields.length = 4 ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held) ∧
    ∃ array blank, Holds m made.items array blank

abbrev noSuchItem : String := "this list has no item at this place"
abbrev noItemLeft : String := "pop of an empty list"
end Language.Wasm
