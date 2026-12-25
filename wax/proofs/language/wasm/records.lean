/- Structs that are made and written: a case's value, which stands beside all there was, and an instance of a class, which is
   one more object, its fields written in their places. -/
import patterns
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Value State Object)

variable {functions : Array funcinst} {heap : Heap functions}

/-- Values that are not packed stand in a struct as they are. -/
theorem packs {fields : List fieldtype} : ∀ {values : List val} {packed}, (∀ field ∈ fields, ∃ held, field.zt = storagetype.valtype held) → values.length = fields.length →
    (fields.zip values).mapM (fun (field, value) => packfield_ field.zt value) = some packed → packed = values.map .val := by
  induction fields with
  | nil => intro values packed _ size h; cases values <;> simp_all
  | cons field fields ih =>
    intro values packed plain size h
    cases values with
    | nil => simp at size
    | cons value values =>
      obtain ⟨held, is⟩ := plain field (by simp)
      simp only [List.zip_cons_cons, List.mapM_cons, is, packfield_, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨more, rest, rfl⟩ := h
      rw [ih (fun field member => plain field (by simp [member])) (by simpa using size) rest]; rfl

/-- A new struct moves nothing that was there. -/
theorem grown_later {new : structinst} (ready : heap.ready s) (known : heap.makes word made) (at_type : heap.types made.place = some new.TYPE) : heap.Later s { s with STRUCTS := s.STRUCTS ++ #[new] } := by
  have grown := heap.grown ready new word made known at_type
  refine ⟨grown.1, grown.2.1, grown.2.2, fun address kept there _ => (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1).trans there, fun place address there => ?_⟩
  obtain ⟨kept, at_address, _⟩ := heap.objects_kept (List.mem_of_getElem? there)
  refine ⟨?_, by simp only [kind]; rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_address).1]⟩
  by_cases changing : heap.changing new.TYPE
  · rw [(heap.objects_grown new).1 changing, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there
  · rw [(heap.objects_grown new).2 changing]; exact there
/-- One that is no object leaves the objects as they are. -/
theorem grown_quiet {new : structinst} (ready : heap.ready s) (known : heap.makes word made) (at_type : heap.types made.place = some new.TYPE) (no_object : ¬ heap.changing new.TYPE) :
    heap.Quiet s { s with STRUCTS := s.STRUCTS ++ #[new] } where
  later := grown_later ready known at_type
  objects := (heap.objects_grown new).2 no_object
  kept address member := by
    obtain ⟨kept, at_address, _⟩ := heap.objects_kept member
    exact Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_address).1

/-- The struct a tag and its parts on the stack are made into. -/
theorem made_ends {made : Shape} {s : store} {m : moduleinst} {stack vs : List val} (typed : heap.Typed m) (known : heap.makes word made) (count : vs.length = made.parts.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed (vs ++ number (.I32 made.tag) :: stack)) (.STRUCT_NEW made.place :: rest) after outcome) :
    ∃ new : structinst, heap.types made.place = some new.TYPE ∧ new.FIELDS = (.val (number (.I32 made.tag)) :: vs.reverse.map .val).toArray ∧
      Within d ({ s with STRUCTS := s.STRUCTS ++ #[new] }, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR s.STRUCTS.size) :: stack)) rest after outcome := by
  obtain ⟨type, at_type, in_module, _, few, fields, expands, size, held⟩ := typed _ _ known
  obtain ⟨under, taken, next, given, shape, ⟨news, type', fields', packed, type_is, expands', news_size, pack, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans in_module
  cases expands.symm.trans expands'
  have split : under = pushed stack ∧ news = number (.I32 made.tag) :: vs.reverse := by
    have same := List.append_inj' (s₁ := pushed stack) (t₁ := vals_to_instrs (number (.I32 made.tag) :: vs.reverse)) (by rw [← shape]; simp [pushed, vals_to_instrs]) (by simp [vals_to_instrs, news_size, size, count])
    exact ⟨same.1.symm, ((List.map_inj_right fun _ _ => one_value).mp same.2).symm⟩
  obtain ⟨rfl, rfl⟩ := split
  have packed_is : packed = (number (.I32 made.tag) :: vs.reverse).map .val := packs held news_size pack
  subst packed_is
  exact ⟨⟨type, ((number (.I32 made.tag) :: vs.reverse).map .val).toArray⟩, at_type, by simp, by rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h⟩

/-- A struct's places fit a word. -/
theorem few_parts {made : Shape} {m : moduleinst} {i : Nat} (typed : heap.Typed m) (known : heap.makes word made) (is : made.parts[i]? = some type) : i + 1 < 2 ^ 32 := by
  obtain ⟨_, _, _, _, few, _⟩ := typed _ _ known
  have := (List.getElem?_eq_some_iff.mp is).1
  omega

/-- A field of a struct is written in its place. -/
theorem put_ends {made : Shape} {s : store} {m : moduleinst} {stack : List val} (typed : heap.Typed m) (known : heap.makes word made) (type_is : heap.types made.place = some type) (there : s.STRUCTS[address]? = some ⟨type, held⟩)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: .ref (.REF_STRUCT_ADDR address) :: stack)) (.STRUCT_SET made.place at_ :: rest) after outcome) :
    Within d ({ s with STRUCTS := s.STRUCTS.set! address ⟨type, held.set! at_.toNat (.val v)⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨_, at_type, in_module, _, few, fields, expands, size, plain⟩ := typed _ _ known
  cases type_is.symm.trans at_type
  obtain ⟨under, taken, next, given, shape, ⟨w, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [show v :: .ref (.REF_STRUCT_ADDR address) :: stack = [v, .ref (.REF_STRUCT_ADDR address)] ++ stack from rfl, pushed_append] at shape
  rcases rule with ⟨rfl, _⟩ | ⟨address', type', fields', field, packed, rfl, type_is', expands', field_is, pack, wrote, rfl⟩
  · have := (List.append_inj' shape rfl).2; exact absurd this (by simp [pushed, vals_to_instrs, val_to_instr, ref_to_instr])
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  simp only [pushed, vals_to_instrs, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at same
  obtain ⟨one, two⟩ := same
  cases one
  cases one_value two
  cases type_is'.symm.trans in_module
  cases expands.symm.trans expands'
  obtain ⟨held_type, is⟩ := plain _ (List.mem_of_getElem? field_is)
  rw [is] at pack; cases pack
  simp only [with_struct, there, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, guard] at wrote
  obtain ⟨_, _, same⟩ := wrote
  cases same
  exact h

/-! ### The objects -/

/-- No two classes have one tag. -/
def Heap.Named (heap : Heap functions) : Prop := ∀ (one other : String) (made made' : Class), heap.classes.lookup one = some made → heap.classes.lookup other = some made' → made.tag = made'.tag → one = other

theorem Heap.objects_apart (heap : Heap functions) (s : store) : (heap.objects s).Nodup := List.nodup_range.filter _

/-- An instance's object, its class and its struct. -/
theorem Held.instance_ {objects : List Object} (held : Held heap objects s) (named : heap.Named) (stands : Stands heap s (.record word) value [v]) (known : heap.classes.lookup word = some made) :
    ∃ (place : Nat) (address : structaddr) (type : deftype) (vs : List val) (fields : List (String × Value)), value = .object place ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ heap.types made.place = some type ∧ (heap.objects s)[place]? = some address ∧
      objects[place]? = some (.record word fields) ∧ s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ ∧ vs.length = made.parts.length ∧
      ∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v] := by
  cases stands with | @record _ type place address made' known' typed there is =>
  cases known.symm.trans known'
  have inside : place < objects.length := held.size ▸ (List.getElem?_eq_some_iff.mp there).1
  have object := List.getElem?_eq_getElem inside
  have shaped := held.shaped _ _ _ object there
  generalize objects[place] = one at object shaped
  cases shaped with | @record word' type' _ made' vs fields there_known typed' at_address size holds =>
  rw [kind, at_address] at is
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at is
  obtain ⟨rfl, tag⟩ := is
  simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq, fieldval.val.injEq] at tag
  obtain rfl : word' = word := named _ _ _ _ there_known known (by simpa [number] using tag)
  obtain rfl : made = made' := Option.some.inj (known.symm.trans there_known)
  exact ⟨_, _, _, _, _, rfl, rfl, typed, there, object, at_address, size, holds⟩

theorem changed_is {state : State} {field : String} {value : Value} (there : state.objects[place]? = some (.record word fields)) :
    state.changed field [.object place, value] = ({ state with objects := state.objects.set place (.record word (Language.Forms.replaced field value fields)) }, .value value) := by
  simp only [State.changed, there]

/-- Names put beside values find them. -/
theorem zip_finds {name : String} {value : Value} {names : List String} : ∀ {values : List Value} {i : Nat}, names.Nodup → names[i]? = some name → values[i]? = some value → (names.zip values).lookup name = some value := by
  induction names with
  | nil => intro _ _ _ h; simp at h
  | cons first names ih =>
    intro values i apart one two
    obtain ⟨other, apart⟩ := List.nodup_cons.mp apart
    cases values with
    | nil => simp at two
    | cons value values =>
    rw [List.zip_cons_cons, List.lookup_cons]
    cases i with
    | zero => simp_all
    | succ i =>
      simp only [List.getElem?_cons_succ] at one two
      have : (name == first) = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; exact other (List.mem_of_getElem? one)
      rw [this]; exact ih apart one two

/-- A new instance is the last object. -/
theorem Held.made {objects : List Object} {new : structinst} (held : Held heap objects s) (later : heap.Later s { s with STRUCTS := s.STRUCTS ++ #[new] }) (changing : heap.changing new.TYPE)
    (shaped : Shaped heap { s with STRUCTS := s.STRUCTS ++ #[new] } object s.STRUCTS.size) : Held heap (objects ++ [object]) { s with STRUCTS := s.STRUCTS ++ #[new] } where
  size := by rw [(heap.objects_grown new).1 changing]; simp [held.size]
  shaped place one address is there := by
    rw [(heap.objects_grown new).1 changing] at there
    by_cases old : place < objects.length
    · rw [List.getElem?_append_left old] at is
      rw [List.getElem?_append_left (held.size ▸ old)] at there
      obtain ⟨kept, at_address, _⟩ := heap.objects_kept (List.mem_of_getElem? there)
      exact (held.shaped _ _ _ is there).later later (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_address).1)
    · have last : place = objects.length := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
      subst last
      rw [List.getElem?_append_right (Nat.le_refl _)] at is
      rw [← held.size, List.getElem?_append_right (Nat.le_refl _)] at there
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at is there
      subst is there; exact shaped

/-- A field written: the object with its new value, every other thing as it was. -/
theorem Held.written {objects : List Object} {made : Class} {vs : List val} {fields : List (String × Value)} (held : Held heap objects s) (ready : heap.ready s) (known : heap.classes.lookup word = some made) (typed : heap.types made.place = some type)
    (there : (heap.objects s)[place]? = some address) (at_address : s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩) (size : vs.length = made.parts.length)
    (holds : ∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v])
    (apart : made.fields.Nodup) (field_is : made.fields[i]? = some field) (type_is : made.parts[i]? = some one) (stands : Stands heap s one value [v]) (few : i + 1 < 2 ^ 32) :
    let after := { s with STRUCTS := s.STRUCTS.set! address ⟨type, (Array.set! (.val (number (.I32 made.tag)) :: vs.map .val).toArray (UInt32.ofNat (i + 1)).toNat (.val v))⟩ }
    heap.Later s after ∧ Held heap (objects.set place (.record word (Language.Forms.replaced field value fields))) after := by
  intro after
  have at_i : (UInt32.ofNat (i + 1)).toNat = i + 1 := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]
  have inside := (Array.getElem?_eq_some_iff.mp at_address).1
  have new : after.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: (vs.set i v).map .val).toArray⟩ := by
    simp only [after, at_i, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]
    simp
  have other : ∀ place, place ≠ address → after.STRUCTS[place]? = s.STRUCTS[place]? := fun place no => by
    simp only [after, Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_ne (Ne.symm no)
  have kinds : ∀ place, kind after place = kind s place := fun place => by
    by_cases same : place = address
    · subst same; simp [kind, new, at_address]
    · simp only [kind, other _ same]
  have objects_same : heap.objects after = heap.objects s := heap.objects_same (by simp [after]) kinds
  have wrote := heap.written ready at_address known typed (Array.set! (.val (number (.I32 made.tag)) :: vs.map .val).toArray (UInt32.ofNat (i + 1)).toNat (.val v))
  have later : heap.Later s after := ⟨wrote.1, wrote.2.1, wrote.2.2, fun place kept is ⟨_, _, one, two⟩ => (other _ fun same => by
      subst same; cases is.symm.trans at_address; exact heap.separate known typed one two).trans is, fun place address there => ⟨objects_same ▸ there, kinds _⟩⟩
  refine ⟨later, by rw [objects_same, List.length_set]; exact held.size, fun place' object address' is there' => ?_⟩
  rw [objects_same] at there'
  by_cases same : place' = place
  · subst same
    cases there.symm.trans there'
    rw [List.getElem?_set_self (held.size ▸ (List.getElem?_eq_some_iff.mp there).1)] at is
    cases is
    refine .record known typed new (by simp [size]) fun j name type name_is type_is' => ?_
    by_cases here : j = i
    · subst here
      cases field_is.symm.trans name_is
      cases type_is.symm.trans type_is'
      exact ⟨value, v, by simp [Language.Forms.replaced], List.getElem?_set_self (size ▸ (List.getElem?_eq_some_iff.mp type_is).1), stands.later later⟩
    · obtain ⟨old, w, found, at_j, good⟩ := holds j name type name_is type_is'
      have apart_names : (name == field) = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl
        exact here ((apart.getElem?_inj (List.getElem?_eq_some_iff.mp name_is).1).mp (name_is.trans field_is.symm))
      exact ⟨old, w, by rw [Language.Forms.replaced, List.lookup_cons, apart_names]; exact lookup_filtered apart_names found, by rw [List.getElem?_set_ne (Ne.symm here)]; exact at_j, good.later later⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at is
    refine (held.shaped _ _ _ is there').later later (other _ ?_)
    rintro rfl
    exact same (((heap.objects_apart s).getElem?_inj (List.getElem?_eq_some_iff.mp there').1).mp (there'.trans there.symm))
rests_on Held.written
end Language.Wasm
