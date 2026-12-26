exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('calls.lean',[("/-- A struct of a tag","/-- The struct an object of this type is. -/\ndef Heap.holder : Ty → Option typeidx := Language.Wasm.holder heap.classes heap.lists\n/-- A struct of a tag")])
cut('standing.lean',"  /-- An instance is held by its place","/-- Several values,","""  /-- An object is held by its place, the same place among the objects of the store and of the forms. -/
  | object : s.placed[place]? = some (address, type) → Stands heap s type (.object place) [.ref (.REF_STRUCT_ADDR address)]

""")
edit('standing.lean',[("  | record known typed there kind => have after := later.2.2.2.2 _ _ there; exact .record known typed after.1 (after.2.trans kind)\n","  | object there => exact .object (later.2.2.2.2 _ _ there)\n")])
cut('standing.lean',"/-- An object as a struct:","/-- Each known name's value","""/-- Where a list keeps its items: how many, in which array, from which place on; and up to which place other lists share the array. -/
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

/-- An object as a struct of its type: an instance's tag and each field's value at its place, or a list's span and its items in the array. -/
inductive Shaped (heap : Heap functions) (s : Memory) : Language.Forms.Object → structaddr × Ty → Prop where
  | record {made : Class} {vs : List val} {fields : List (String × Value)} : heap.classes.lookup word = some made → heap.types made.place = some type →
      s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ → vs.length = made.parts.length →
      (∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v]) →
      Shaped heap s (.record word fields) (address, .record word)
  | list {span : Span} {held : arrayinst} {items : List Value} : s.spans address span → span.array ∈ s.arrays → s.ARRAYS[span.array]? = some held →
      span.count.toNat = items.length → span.stop ≤ held.FIELDS.size → span.shares.toNat ≤ held.FIELDS.size → (span.start = 0 ∨ span.shares.toNat = held.FIELDS.size) →
      (∀ (i : Nat) value, items[i]? = some value → ∃ v, held.FIELDS[span.start.toNat + i]? = some (.val v) ∧ Stands heap s item value [v]) →
      Shaped heap s (.list items) (address, .list item)

/-- The forms' objects are the store's, one by one; and where two lists share an array, each knows how far the other reads in it. -/
structure Held (heap : Heap functions) (objects : List Language.Forms.Object) (s : Memory) : Prop where
  size : s.placed.length = objects.length
  shaped : ∀ (place : Nat) object entry, objects[place]? = some object → s.placed[place]? = some entry → Shaped heap s object entry
  apart : ∀ (one two : Nat) (a b : structaddr) (type other : Ty) (first second : Span), one ≠ two → s.placed[one]? = some (a, .list type) → s.placed[two]? = some (b, .list other) →
    s.spans a first → s.spans b second → first.array = second.array → first.stop ≤ second.shares.toNat

theorem Shaped.later {object : Language.Forms.Object} (h : Shaped heap s object entry) (later : heap.Later s s') (kept : s'.STRUCTS[entry.1]? = s.STRUCTS[entry.1]?)
    (items : ∀ array ∈ s.arrays, array ∈ s'.arrays ∧ s'.ARRAYS[array]? = s.ARRAYS[array]?) : Shaped heap s' object entry := by
  cases h with
  | record known typed there size holds =>
    exact .record known typed (kept.trans there) size fun i name type one two => let ⟨value, v, a, b, c⟩ := holds i name type one two; ⟨value, v, a, b, c.later later⟩
  | list spans own there count room shares start holds =>
    obtain ⟨own, same⟩ := items _ own
    exact .list (let ⟨type, is⟩ := spans; ⟨type, kept.trans is⟩) own (same.trans there) count room shares start fun i value is => let ⟨v, a, b⟩ := holds i value is; ⟨v, a, b.later later⟩
theorem Held.quiet {objects : List Language.Forms.Object} (h : Held heap objects s) (quiet : heap.Quiet s s') : Held heap objects s' where
  size := by rw [quiet.objects]; exact h.size
  shaped place object entry one two := by
    rw [quiet.objects] at two
    exact (h.shaped place object entry one two).later quiet.later (quiet.kept _ (List.mem_of_getElem? two)) fun array member => ⟨quiet.arrays ▸ member, quiet.items array member⟩
  apart one two a b type other first second no at_one at_two is_one is_two := by
    rw [quiet.objects] at at_one at_two
    exact h.apart one two a b type other first second no at_one at_two (let ⟨type, is⟩ := is_one; ⟨type, (quiet.kept _ (List.mem_of_getElem? at_one)).symm.trans is⟩) (let ⟨type, is⟩ := is_two; ⟨type, (quiet.kept _ (List.mem_of_getElem? at_two)).symm.trans is⟩)

""")
