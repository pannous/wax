/- What code does with the program's lists in the store: a list's struct and the array of its items are written, and every
   other list, and every instance, stays the object it was. -/
import records
import arrays
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State Object)

variable {functions : Array funcinst} {heap : Heap functions}

/-! ### A list in the store -/

/-- A list that may be only read is a list of items of some type. -/
theorem Stands.of_list (stands : Stands heap s type value [v]) (lists : type.lists = true) : ∃ item, Stands heap s (.list item) value [v] := by
  cases stands with
  | list there => exact ⟨_, .list there⟩
  | seen there => exact ⟨_, .list there⟩
  | _ => cases lists

theorem Stands.one_of_object (stands : Stands heap s type value vs) (object : type.object = true) : ∃ v, vs = [v] := by cases stands <;> first | exact ⟨_, rfl⟩ | cases object
/-- An object is held by its place. -/
theorem Stands.placed (stands : Stands heap s type value [v]) (object : type.object = true) : ∃ (place : Nat) (address : structaddr) (kept : Ty), value = .object place ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ s.placed[place]? = some (address, kept) := by
  cases stands with
  | record there | list there | seen there => exact ⟨_, _, _, rfl, rfl, there⟩
  | _ => cases object
/-- One that may be missing is held by its place too, or by no reference. -/
theorem Stands.identified (stands : Stands heap s type value vs) (is : type.identified = true) : ∃ r : ref_, vs = [.ref r] ∧
    (value = .nothing ∧ r = .REF_NULL_ADDR ∨ ∃ (place : Nat) (address : structaddr) (kept : Ty), value = .object place ∧ r = .REF_STRUCT_ADDR address ∧ s.placed[place]? = some (address, kept)) := by
  have there {type : Ty} {vs : List val} (stands : Stands heap s type value vs) (object : type.object = true) : ∃ r : ref_, vs = [.ref r] ∧
      (value = .nothing ∧ r = .REF_NULL_ADDR ∨ ∃ (place : Nat) (address : structaddr) (kept : Ty), value = .object place ∧ r = .REF_STRUCT_ADDR address ∧ s.placed[place]? = some (address, kept)) := by
    obtain ⟨_, rfl⟩ := stands.one_of_object object
    obtain ⟨place, address, kept, rfl, rfl, placed⟩ := stands.placed object
    exact ⟨_, rfl, .inr ⟨_, _, _, rfl, rfl, placed⟩⟩
  cases type with
  | optional item =>
    cases stands with
    | absent => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    | boxed _ _ _ small _ => rcases small with rfl | rfl <;> cases is
    | present _ stands => exact there stands is
  | _ => exact there stands is

/-- A list in the store: the struct it is, its span and its items' array. -/
theorem Held.list_ {objects : List Object} (held : Held heap objects globals world s) (stands : Stands heap s (.list item) value [v]) :
    ∃ (place : Nat) (address : structaddr) (type : deftype) (span : Span) (kept : arrayinst) (items : List Value), value = .object place ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ s.placed[place]? = some (address, .list item) ∧
      objects[place]? = some (.list items) ∧ s.STRUCTS[address]? = some ⟨type, span.fields⟩ ∧ span.array ∈ s.arrays ∧ s.ARRAYS[span.array]? = some kept ∧
      kept.FIELDS.size < 2 ^ 32 ∧ (∀ field ∈ kept.FIELDS, ∃ v, field = .val v) ∧ span.count.toNat = items.length ∧ span.stop ≤ kept.FIELDS.size ∧ span.shares.toNat ≤ kept.FIELDS.size ∧
      (span.start = 0 ∨ span.shares.toNat = kept.FIELDS.size) ∧ ∀ (i : Nat) value, items[i]? = some value → ∃ v, kept.FIELDS[span.start.toNat + i]? = some (.val v) ∧ Stands heap s item value [v] := by
  cases stands with | @list place address _ there =>
  have inside : place < objects.length := held.size ▸ (List.getElem?_eq_some_iff.mp there).1
  have object := List.getElem?_eq_getElem inside
  have shaped := held.shaped _ _ _ object there
  generalize objects[place] = one at object shaped
  cases shaped with | list spans own kept few plain count room shares start holds =>
  obtain ⟨type, at_address⟩ := spans
  exact ⟨_, _, _, _, _, _, rfl, rfl, there, object, at_address, own, kept, few, plain, count, room, shares, start, holds⟩

/-! ### One step -/

/-- An object's struct written with other fields. -/
theorem struct_later {s : Memory} {address : structaddr} {kept : structinst} {object : Ty} (ready : heap.ready s) (member : (address, object) ∈ s.placed) (there : s.STRUCTS[address]? = some kept) (fields : Array fieldval) :
    heap.Later s { s with STRUCTS := s.STRUCTS.set! address ⟨kept.TYPE, fields⟩ } :=
  Own.later ready (.field fields member there) (fun other found is ⟨_, one, two⟩ => by
    simp only [Array.set!_eq_setIfInBounds]
    by_cases same : other = address
    · subst same
      cases is.symm.trans there
      obtain ⟨place, kept', holds, is', typed⟩ := heap.placed ready _ member
      cases is'.symm.trans there
      exact absurd two (heap.separate holds typed one)
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm same)]; exact is) ⟨[], (List.append_nil _).symm⟩
/-- An array of the program's own made. -/
theorem array_later {s : Memory} (ready : heap.ready s) (new : arrayinst) : heap.Later s { s with ARRAYS := s.ARRAYS ++ #[new], arrays := s.arrays ++ [s.ARRAYS.size] } :=
  Own.later ready (.array new) (fun _ _ is _ => is) ⟨[], (List.append_nil _).symm⟩
/-- An array of the program's own written. -/
theorem items_later {s : Memory} {kept : arrayinst} (ready : heap.ready s) (own : array ∈ s.arrays) (there : s.ARRAYS[array]? = some kept) (items : Array fieldval) :
    heap.Later s { s with ARRAYS := s.ARRAYS.set! array ⟨kept.TYPE, items⟩ } :=
  Own.later ready (.item items own there) (fun _ _ is _ => is) ⟨[], (List.append_nil _).symm⟩

/-- Two entries of one struct are one object. -/
theorem one_place {s : Memory} {address : structaddr} {place other : Nat} {a b : Ty} (ready : heap.ready s) (one : s.placed[place]? = some (address, a)) (two : s.placed[other]? = some (address, b)) : place = other := by
  have first : (s.placed.map (·.1))[place]? = some address := by rw [List.getElem?_map, one]; rfl
  have second : (s.placed.map (·.1))[other]? = some address := by rw [List.getElem?_map, two]; rfl
  exact ((heap.placed_apart ready).getElem?_inj (List.getElem?_eq_some_iff.mp first).1).mp (first.trans second.symm)

/-! ### A list changed -/

/-- A list given other items, in its array or in another: every object keeps what it reads. -/
theorem Held.relisted {objects : List Object} {s after : Memory} {address : structaddr} {place : Nat} {item : Ty} {items : List Value} {span : Span}
    (held : Held heap objects globals world s) (ready : heap.ready s) (later : heap.Later s after) (placed : after.placed = s.placed) (globals_same : after.GLOBALS = s.GLOBALS) (still : ∀ world, heap.outside s world → heap.outside after world) (there : s.placed[place]? = some (address, .list item))
    (structs : ∀ other, other ≠ address → after.STRUCTS[other]? = s.STRUCTS[other]?)
    (arrays : ∀ array ∈ s.arrays, array ∈ after.arrays ∧ ∀ kept, s.ARRAYS[array]? = some kept → ∃ now : arrayinst, after.ARRAYS[array]? = some now ∧ now.FIELDS.size = kept.FIELDS.size ∧ ((∀ field ∈ kept.FIELDS, ∃ v, field = .val v) → ∀ field ∈ now.FIELDS, ∃ v, field = .val v) ∧
      ∀ (other : Nat) (b : structaddr) (t : Ty) (second : Span), other ≠ place → s.placed[other]? = some (b, .list t) → s.spans b second → second.array = array → ∀ i, second.start.toNat ≤ i → i < second.stop → now.FIELDS[i]? = kept.FIELDS[i]?)
    (is : after.spans address span) (new : Shaped heap after (.list items) (address, .list item))
    (apart : ∀ (other : Nat) (b : structaddr) (t : Ty) (second : Span), other ≠ place → s.placed[other]? = some (b, .list t) → s.spans b second → second.array = span.array → after.beside second span) :
    Held heap (objects.set place (.list items)) globals world after := by
  have inside : place < objects.length := held.size ▸ (List.getElem?_eq_some_iff.mp there).1
  have others : ∀ {other : Nat} {entry : structaddr × Ty}, other ≠ place → s.placed[other]? = some entry → after.STRUCTS[entry.1]? = s.STRUCTS[entry.1]? := fun {other entry} no at_ =>
    structs _ fun same => no (one_place (a := entry.2) ready (by rw [at_, ← same]) there)
  have back : ∀ {other : Nat} {b : structaddr} {t : Ty} {second : Span}, other ≠ place → s.placed[other]? = some (b, .list t) → after.spans b second → s.spans b second := fun no at_ ⟨type, is⟩ => ⟨type, (others no at_).symm.trans is⟩
  refine ⟨by rw [placed, List.length_set]; exact held.size, fun other object entry one two => ?_, fun one two a b type other first second no at_one at_two is_one is_two same => ?_, held.shared_later later globals_same, still _ held.outside⟩
  · rw [placed] at two
    by_cases here : other = place
    · subst here
      cases there.symm.trans two
      rw [List.getElem?_set_self inside] at one
      cases one; exact new
    · rw [List.getElem?_set_ne (Ne.symm here)] at one
      cases held.shaped _ _ _ one two with
      | record known typed at_ size holds =>
        exact .record known typed ((others here two).trans at_) size fun i name type one two => let ⟨value, v, a, b, c⟩ := holds i name type one two; ⟨value, v, a, b, c.later later⟩
      | list spans own kept few plain count room shares start holds =>
        obtain ⟨own', now⟩ := arrays _ own
        obtain ⟨now, is_now, size, plain', reads⟩ := now _ kept
        exact .list (let ⟨type, is⟩ := spans; ⟨type, (others here two).trans is⟩) own' is_now (size ▸ few) (plain' plain) count (size ▸ room) (size ▸ shares) (size ▸ start) fun i value found => by
          obtain ⟨v, at_v, good⟩ := holds i value found
          have := (List.getElem?_eq_some_iff.mp found).1
          exact ⟨v, (reads _ _ _ _ here two spans rfl _ (by omega) (by simp only [Span.stop]; omega)).trans at_v, good.later later⟩
  · rw [placed] at at_one at_two
    by_cases here : one = place
    · subst here
      cases there.symm.trans at_one
      cases is.one is_one
      have no' := Ne.symm no
      exact (apart _ _ _ _ no' at_two (back no' at_two is_two) same.symm).turned same.symm
    · by_cases here' : two = place
      · subst here'
        cases there.symm.trans at_two
        cases is.one is_two
        exact apart _ _ _ _ no at_one (back no at_one is_one) same
      · have is_one := back here at_one is_one
        have ⟨x, y, z⟩ := held.apart _ _ _ _ _ _ _ _ no at_one at_two is_one (back here' at_two is_two) same
        refine ⟨x, y, fun now is => ?_⟩
        have own := held.own_array at_one is_one
        obtain ⟨kept, at_kept⟩ := heap.arrays_there ready _ own
        obtain ⟨_, is', size, _⟩ := (arrays _ own).2 _ at_kept
        cases is'.symm.trans is
        rw [size]; exact z _ at_kept

theorem set_there {a : Array α} (inside : i < a.size) : (a.set! i x)[i]? = some x := by simp only [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_self_of_lt inside
theorem set_else {a : Array α} (no : i ≠ j) : (a.set! i x)[j]? = a[j]? := by simp only [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_ne no

/-- A list's items moved to a new array, which no other list shares. -/
theorem Held.moved {objects : List Object} {s : Memory} {address : structaddr} {place : Nat} {item : Ty} {items : List Value} {span : Span} {source : arrayinst} {fields : Array fieldval}
    (held : Held heap objects globals world s) (ready : heap.ready s) (there : s.placed[place]? = some (address, .list item)) (object : objects[place]? = some (.list items)) (at_ : s.STRUCTS[address]? = some ⟨type, span.fields⟩)
    (at_source : s.ARRAYS[span.array]? = some source) (few : fields.size < 2 ^ 32) (enough : span.count.toNat ≤ fields.size) (plain : ∀ field ∈ fields, ∃ v, field = .val v)
    (are : ∀ k, k < span.count.toNat → fields[k]? = source.FIELDS[span.start.toNat + k]?) :
    let after : Memory := { s with ARRAYS := s.ARRAYS ++ #[⟨kind, fields⟩], arrays := s.arrays ++ [s.ARRAYS.size], STRUCTS := s.STRUCTS.set! address ⟨type, (Span.mk span.count s.ARRAYS.size 0 0).fields⟩ }
    heap.Later s after ∧ Held heap objects globals world after := by
  intro after
  have first := array_later ready ⟨kind, fields⟩
  have later : heap.Later s after := first.trans (struct_later (kept := ⟨type, span.fields⟩) first.1 (List.mem_of_getElem? there) at_ _)
  have inside := (Array.getElem?_eq_some_iff.mp at_).1
  have new_array : after.ARRAYS[s.ARRAYS.size]? = some ⟨kind, fields⟩ := by simp [after]
  have new : after.spans address ⟨span.count, s.ARRAYS.size, 0, 0⟩ := ⟨type, set_there inside⟩
  refine ⟨later, ?_⟩
  have same : objects.set place (.list items) = objects := by
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp object
    rw [← is]; exact List.set_getElem_self low
  rw [← same]
  refine held.relisted ready later rfl rfl (fun _ is => is.as rfl rfl) there (fun other no => set_else (Ne.symm no)) (fun array own => ⟨List.mem_append_left _ own, fun kept is => ⟨kept, ?_, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩) new ?_ ?_
  · exact (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp is).1).trans is
  · cases held.shaped _ _ _ object there with | list spans own kept few' plain' count room shares start holds =>
    cases Memory.spans.one ⟨type, at_⟩ spans
    cases at_source.symm.trans kept
    refine .list new (List.mem_append_right _ (by simp)) new_array few plain count (by simpa [Span.stop] using enough) (by simp) (.inl rfl) fun i value found => ?_
    obtain ⟨v, at_v, good⟩ := holds i value found
    have := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨v, by simpa using (are i (by omega)).trans at_v, good.later later⟩
  · intro other b t second no at_other is_second same
    have own := held.own_array at_other is_second
    obtain ⟨kept, is⟩ := heap.arrays_there ready _ own
    have := (Array.getElem?_eq_some_iff.mp is).1
    have same : second.array = s.ARRAYS.size := same
    exact absurd this (by rw [same]; exact Nat.lt_irrefl _)

/-- An item written where no other list reads it: at a place of the list, or after its last. -/
theorem Held.stored {objects : List Object} {s : Memory} {address : structaddr} {place : Nat} {item : Ty} {items items' : List Value} {span : Span} {source : arrayinst} {count : u32}
    (held : Held heap objects globals world s) (ready : heap.ready s) (there : s.placed[place]? = some (address, .list item)) (object : objects[place]? = some (.list items)) (at_ : s.STRUCTS[address]? = some ⟨type, span.fields⟩)
    (at_source : s.ARRAYS[span.array]? = some source) (stands : Stands heap s item value [v]) (own_place : span.shares.toNat ≤ k) (inside : k < source.FIELDS.size) (counted : count.toNat = items'.length)
    (room : span.start.toNat + count.toNat ≤ source.FIELDS.size) (wider : count.toNat ≤ span.count.toNat ∨ span.shares.toNat < source.FIELDS.size)
    (are : ∀ (i : Nat) one, items'[i]? = some one → (span.start.toNat + i = k ∧ one = value) ∨ (span.start.toNat + i ≠ k ∧ items[i]? = some one)) :
    let after : Memory := { s with ARRAYS := s.ARRAYS.set! span.array ⟨source.TYPE, source.FIELDS.set! k (.val v)⟩, STRUCTS := s.STRUCTS.set! address ⟨type, { span with count }.fields⟩ }
    heap.Later s after ∧ Held heap (objects.set place (.list items')) globals world after := by
  intro after
  have spans : s.spans address span := ⟨type, at_⟩
  have own := held.own_array there spans
  have first := items_later ready own at_source (source.FIELDS.set! k (.val v))
  have later : heap.Later s after := first.trans (struct_later (kept := ⟨type, span.fields⟩) first.1 (List.mem_of_getElem? there) at_ _)
  have new_array : after.ARRAYS[span.array]? = some ⟨source.TYPE, source.FIELDS.set! k (.val v)⟩ := set_there (Array.getElem?_eq_some_iff.mp at_source).1
  have new : after.spans address { span with count } := ⟨type, set_there (Array.getElem?_eq_some_iff.mp at_).1⟩
  have plain' : (∀ field ∈ source.FIELDS, ∃ v, field = .val v) → ∀ field ∈ source.FIELDS.set! k (.val v), ∃ v, field = .val v := fun plain field member => by
    obtain ⟨i, at_i⟩ := Array.getElem?_of_mem member
    by_cases here : k = i
    · subst here; rw [set_there inside] at at_i; cases at_i; exact ⟨_, rfl⟩
    · rw [set_else here] at at_i; exact plain _ (Array.mem_of_getElem? at_i)
  refine ⟨later, held.relisted ready later rfl rfl (fun _ is => is.as rfl rfl) there (fun other no => set_else (Ne.symm no)) (fun array own' => ⟨own', fun kept is => ?_⟩) new ?_ ?_⟩
  · by_cases here : span.array = array
    · subst here
      cases at_source.symm.trans is
      refine ⟨_, new_array, by simp, plain', fun other b t second no at_other is_second same i low high => set_else ?_⟩
      have := (held.apart _ _ _ _ _ _ _ _ no at_other there is_second spans same).1
      omega
    · exact ⟨kept, (set_else here).trans is, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  · cases held.shaped _ _ _ object there with | list spans' own' kept few plain'' count' room' shares start holds =>
    cases spans.one spans'
    cases at_source.symm.trans kept
    refine .list new own new_array (by simpa using few) (plain' plain'') counted (by simpa [Span.stop] using room) (by simpa using shares) (by simpa using start) fun i one found => ?_
    rcases are i one found with ⟨here, rfl⟩ | ⟨no, old⟩
    · exact ⟨v, by rw [← here] at inside ⊢; exact set_there inside, stands.later later⟩
    · obtain ⟨w, at_w, good⟩ := holds i one old
      exact ⟨w, (set_else (Ne.symm no)).trans at_w, good.later later⟩
  · intro other b t second no at_other is_second same
    have ⟨x, y, z⟩ := held.apart _ _ _ _ _ _ _ _ no at_other there is_second spans same
    have z := z source (same ▸ at_source)
    refine ⟨x, ?_, fun now is => ?_⟩
    · simp only [Span.stop] at y ⊢; omega
    · have same : second.array = span.array := same
      rw [same, new_array] at is
      cases is; simpa using z

/-- The last item of a list taken off: its place in the array stays as it was. -/
theorem Held.popped {objects : List Object} {s : Memory} {address : structaddr} {place : Nat} {item : Ty} {items : List Value} {span : Span} {count : u32}
    (held : Held heap objects globals world s) (ready : heap.ready s) (there : s.placed[place]? = some (address, .list item)) (object : objects[place]? = some (.list items)) (at_ : s.STRUCTS[address]? = some ⟨type, span.fields⟩)
    (counted : count.toNat = items.length - 1) :
    let after : Memory := { s with STRUCTS := s.STRUCTS.set! address ⟨type, { span with count }.fields⟩ }
    heap.Later s after ∧ Held heap (objects.set place (.list items.dropLast)) globals world after := by
  intro after
  have spans : s.spans address span := ⟨type, at_⟩
  have later : heap.Later s after := struct_later (kept := ⟨type, span.fields⟩) ready (List.mem_of_getElem? there) at_ _
  have new : after.spans address { span with count } := ⟨type, set_there (Array.getElem?_eq_some_iff.mp at_).1⟩
  refine ⟨later, held.relisted ready later rfl rfl (fun _ is => is.as rfl rfl) there (fun other no => set_else (Ne.symm no)) (fun array own => ⟨own, fun kept is => ⟨kept, is, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩) new ?_ ?_⟩
  · cases held.shaped _ _ _ object there with | list spans' own kept few plain count' room shares start holds =>
    cases spans.one spans'
    refine .list new own kept few plain (by simpa using counted) (by simp only [Span.stop] at room ⊢; omega) (by simpa using shares) (by simpa using start) fun i one found => ?_
    rw [List.getElem?_dropLast] at found
    split at found <;> try cases found
    obtain ⟨w, at_w, good⟩ := holds i one found
    exact ⟨w, at_w, good.later later⟩
  · intro other b t second no at_other is_second same
    have ⟨x, y, z⟩ := held.apart _ _ _ _ _ _ _ _ no at_other there is_second spans same
    have fewer : count.toNat ≤ span.count.toNat := by
      cases held.shaped _ _ _ object there with | list spans' _ _ _ _ count' =>
      cases spans.one spans'
      omega
    exact ⟨x, by simp only [Span.stop] at y ⊢; omega, z⟩
rests_on Held.popped
rests_on Held.moved
rests_on Held.stored

/-! ### A list made -/

theorem StandAll.items (h : StandAll heap s (List.replicate n item) values vs) (some_item : item ≠ .nothing) : values.length = n ∧ vs.length = n ∧
    ∀ (i : Nat) (value : Value), values[i]? = some value → ∃ v, vs.reverse[i]? = some v ∧ Stands heap s item value [v] := by
  induction n generalizing values vs with
  | zero => cases h; simp
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with | cons one more =>
    obtain ⟨v, rfl⟩ := one.single some_item
    obtain ⟨a, b, c⟩ := ih more
    refine ⟨by simp [a], by simp [b], fun i value is => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at is; subst is; exact ⟨v, by simp, one⟩
    | succ i => simpa using c i value (by simpa using is)

/-- A new list of the values on the stack, in an array of its own that holds just them. -/
theorem listed_ends {objects : List Object} {s : Memory} {m : moduleinst} {stack vs : List val} {made : Listing} {values : List Value} (listed : heap.Listed m) (known : heap.lists.lookup item = some made) (some_item : item ≠ .nothing)
    (ready : heap.ready s) (held : Held heap objects globals world s) (stand : StandAll heap s (List.replicate n.toNat item) values vs)
    (h : Within d (s, ⟨locals, m⟩) (pushed (vs ++ number (.I32 n) :: stack)) (.ARRAY_NEW_FIXED made.items n :: .CONST (.I32 0) :: .CONST (.I32 0) :: .STRUCT_NEW made.place :: rest) after outcome) :
    ∃ s' : Memory, heap.Later s s' ∧ Held heap (objects ++ [.list values]) globals world s' ∧ s'.placed[objects.length]? = some (s.STRUCTS.size, .list item) ∧
      Within d (s', ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR s.STRUCTS.size) :: stack)) rest after outcome := by
  obtain ⟨count, count', items⟩ := stand.items some_item
  obtain ⟨⟨type, fields, at_type, in_module, expands, four, plain⟩, array, blank, holds⟩ := listed _ _ known
  have h := fixed_ends (s := s.tostore) holds count' h
  let s1 : Memory := { s with ARRAYS := s.ARRAYS ++ #[⟨array, (vs.reverse.map .val).toArray⟩], arrays := s.arrays ++ [s.ARRAYS.size] }
  have h : Within d (s1, ⟨locals, m⟩) (pushed (.ref (.REF_ARRAY_ADDR s.ARRAYS.size) :: number (.I32 n) :: stack)) _ after outcome := h
  have h := straight_ends (code := [.CONST (.I32 0), .CONST (.I32 0)]) rfl h
  have h := struct_ends (vs := [number (.I32 0), number (.I32 0), .ref (.REF_ARRAY_ADDR s.ARRAYS.size), number (.I32 n)]) in_module expands plain four.symm h
  have first := array_later ready ⟨array, (vs.reverse.map .val).toArray⟩
  let span : Span := ⟨n, s.ARRAYS.size, 0, 0⟩
  have later := object_later (new := ⟨type, span.fields⟩) (type := .list item) first.1 (by simp [Heap.holder, holder, known]) at_type
  have fresh : ∀ array ∈ s.arrays, array < s.ARRAYS.size := fun array member => let ⟨_, is⟩ := heap.arrays_there ready array member; (Array.getElem?_eq_some_iff.mp is).1
  have at_new : (s1.STRUCTS ++ #[⟨type, span.fields⟩])[s1.STRUCTS.size]? = some ⟨type, span.fields⟩ := by simp
  refine ⟨_, first.trans later, held.made (entry := (s.STRUCTS.size, .list item)) (first.trans later) rfl rfl (fun entry member => let ⟨_, _, _, there, _⟩ := heap.placed ready entry member; kept_grown there)
    (fun array member => ⟨by simp [s1, member], Array.getElem?_append_left (fresh _ member)⟩)
    (.list (span := span) (held := ⟨array, (vs.reverse.map .val).toArray⟩) ⟨type, at_new⟩ (by simp [span, s1]) (by simp [span, s1]) ?_ (by simp) (by simp [span, count]) (by simp [span, Span.stop, count']) (by simp [span]) (.inl rfl) fun i value is => ?_)
    (fun _ is => is.as rfl rfl) (fun {_ span'} _ is address other second member spans same => ?_), by rw [← held.size]; simp [s1], h⟩
  · simp only [List.size_toArray, List.length_map, List.length_reverse, count']; exact n.toNat_lt
  · obtain ⟨v, at_, stands⟩ := items i value is
    have there : (vs.reverse.map fieldval.val).toArray[i]? = some (.val v) := by rw [List.getElem?_toArray, List.getElem?_map, at_]; rfl
    exact ⟨v, by simpa only [span, UInt32.toNat_zero, Nat.zero_add] using there, (stands.later first).later later⟩
  · obtain rfl : span' = span := is.one ⟨type, at_new⟩
    obtain ⟨place, there⟩ := List.getElem?_of_mem member
    have := fresh _ (held.own_array there spans)
    rw [same] at this
    exact absurd this (Nat.lt_irrefl _)
rests_on listed_ends
end Language.Wasm
