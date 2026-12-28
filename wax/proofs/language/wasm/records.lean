/- Structs that are made and written: a case's value, which stands beside all there was, and an instance of a class, which is
   one more object, its fields written in their places. -/
import patterns
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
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

/-- A step of the program's own leaves what a store holds where a new struct, a new array or a written field cannot reach it. -/
theorem Own.later {s s' : Memory} (ready : heap.ready s) (own : Own heap.frozen heap.holder heap.types heap.constants heap.shared heap.holds heap.text s s')
    (fixed : ∀ (address : structaddr) (kept : structinst), s.STRUCTS[address]? = some kept → heap.fixed kept.TYPE → s'.STRUCTS[address]? = some kept)
    (placed : ∃ more, s'.placed = s.placed ++ more) : heap.Later s s' :=
  let after := heap.own ready own
  let ⟨more, is⟩ := placed
  ⟨after.1, after.2.1, after.2.2, fixed, fun place entry there => by rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there⟩
theorem kept_grown {s : Memory} {address : structaddr} {new kept : structinst} (there : s.STRUCTS[address]? = some kept) : (s.STRUCTS ++ #[new])[address]? = s.STRUCTS[address]? :=
  Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1
/-- A new object moves nothing that was there. -/
theorem object_later {new : structinst} (ready : heap.ready s) (known : heap.holder type = some place) (at_type : heap.types place = some new.TYPE) :
    heap.Later s { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [(s.STRUCTS.size, type)] } :=
  Own.later ready (.object known at_type) (fun _ _ there _ => (kept_grown there).trans there) ⟨_, rfl⟩
/-- What nobody writes, a case's value or a function's, is no object. -/
theorem grown_quiet {new : structinst} (ready : heap.ready s) (known : place ∈ heap.frozen) (at_type : heap.types place = some new.TYPE) :
    heap.Quiet s { s with STRUCTS := s.STRUCTS ++ #[new] } where
  later := Own.later ready (.frozen known at_type) (fun _ _ there _ => (kept_grown there).trans there) ⟨[], (List.append_nil _).symm⟩
  objects := rfl
  arrays := rfl
  kept entry member := let ⟨_, _, _, there, _⟩ := heap.placed ready entry member; kept_grown there
  items _ _ := rfl
  globals _ _ _ _ := rfl
  still _ is := is.as rfl rfl

/-- A struct of the values on the stack. -/
theorem struct_ends {s : store} {m : moduleinst} {stack vs : List val} (in_module : m.TYPES[x.toNat]? = some type) (expands : expanddt type = some (.STRUCT fields)) (plain : ∀ field ∈ fields, ∃ held, field.zt = .valtype held)
    (count : vs.length = fields.length) (h : Within d (s, ⟨locals, m⟩) (pushed (vs ++ stack)) (.STRUCT_NEW x :: rest) after outcome) :
    Within d ({ s with STRUCTS := s.STRUCTS ++ #[⟨type, (vs.reverse.map .val).toArray⟩] }, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR s.STRUCTS.size) :: stack)) rest after outcome := by
  obtain ⟨under, taken, next, given, shape, ⟨news, type', fields', packed, type_is, expands', news_size, pack, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  cases type_is.symm.trans in_module
  cases expands.symm.trans expands'
  rw [pushed_append] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape (by simp [pushed, vals_to_instrs, news_size, count])
  obtain rfl : vs.reverse = news := (List.map_inj_right fun _ _ => one_value).mp same
  obtain rfl := packs plain news_size pack
  exact one_more (v := .ref (.REF_STRUCT_ADDR _)) h
/-- One value at most stands before the parts. -/
theorem front_one (known : heap.makes word made front) : front.reverse = front := by
  rcases known with ⟨_, rfl⟩ | ⟨one, _, _, rfl⟩
  · rfl
  · unfold Class.front; split <;> rfl
/-- The struct that parts on the stack, and what is before them, are made into. -/
theorem made_ends {made : Shape} {s : Memory} {m : moduleinst} {stack vs : List val} (typed : heap.Typed m) (known : heap.makes word made front) (count : vs.length = made.parts.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed (vs ++ (front ++ stack))) (.STRUCT_NEW made.place :: rest) after outcome) :
    ∃ new : structinst, heap.types made.place = some new.TYPE ∧ new.FIELDS = ((front ++ vs.reverse).map .val).toArray ∧
      Within d ({ s with STRUCTS := s.STRUCTS ++ #[new] }, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR s.STRUCTS.size) :: stack)) rest after outcome := by
  obtain ⟨type, at_type, in_module, _, few, fields, expands, size, held⟩ := typed _ _ _ known
  exact ⟨⟨type, _⟩, at_type, by simp [front_one known], struct_ends (vs := vs ++ front) in_module expands held (by simp [size, count]) (by simpa using h)⟩

/-- A struct's places fit a word. -/
theorem few_parts {made : Shape} {m : moduleinst} {i : Nat} (typed : heap.Typed m) (known : heap.makes word made front) (is : made.parts[i]? = some type) : i + front.length < 2 ^ 32 := by
  obtain ⟨_, _, _, _, few, _⟩ := typed _ _ _ known
  have := (List.getElem?_eq_some_iff.mp is).1
  omega

/-- A field of a struct is written in its place. -/
theorem field_ends {s : store} {m : moduleinst} {stack : List val} {held : Array fieldval} (in_module : m.TYPES[x.toNat]? = some type) (expands : expanddt type = some (.STRUCT fields)) (plain : ∀ field ∈ fields, ∃ held, field.zt = .valtype held)
    (there : s.STRUCTS[address]? = some ⟨type, held⟩) (h : Within d (s, ⟨locals, m⟩) (pushed (v :: .ref (.REF_STRUCT_ADDR address) :: stack)) (.STRUCT_SET x at_ :: rest) after outcome) :
    Within d ({ s with STRUCTS := s.STRUCTS.set! address ⟨type, held.set! at_.toNat (.val v)⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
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
theorem put_ends {made : Shape} {s : Memory} {m : moduleinst} {stack : List val} (typed : heap.Typed m) (known : heap.makes word made front) (type_is : heap.types made.place = some type) (there : s.STRUCTS[address]? = some ⟨type, held⟩)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: .ref (.REF_STRUCT_ADDR address) :: stack)) (.STRUCT_SET made.place at_ :: rest) after outcome) :
    Within d ({ s with STRUCTS := s.STRUCTS.set! address ⟨type, held.set! at_.toNat (.val v)⟩ }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨_, at_type, in_module, _, few, fields, expands, size, plain⟩ := typed _ _ _ known
  cases type_is.symm.trans at_type
  exact field_ends in_module expands plain there h

/-! ### The objects -/

/-- An instance's object, its class and its struct. -/
theorem Held.instance_ {objects : List Object} (held : Held heap objects globals world s) (stands : Stands heap s (.record word) value [v]) (known : heap.classes.lookup word = some made) :
    ∃ (place : Nat) (address : structaddr) (type : deftype) (vs : List val) (fields : List (String × Value)), value = .object place ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ heap.types made.place = some type ∧ s.placed[place]? = some (address, .record word) ∧
      objects[place]? = some (.record word fields) ∧ s.STRUCTS[address]? = some ⟨type, ((made.front ++ vs).map .val).toArray⟩ ∧ vs.length = made.parts.length ∧
      ∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v] := by
  cases stands with | @record place address _ there =>
  have inside : place < objects.length := held.size ▸ (List.getElem?_eq_some_iff.mp there).1
  have object := List.getElem?_eq_getElem inside
  have shaped := held.shaped _ _ _ object there
  generalize objects[place] = one at object shaped
  cases shaped with | record there_known typed at_address size holds =>
  cases known.symm.trans there_known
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

/-- A new object is the last one; where it is a list that shares its array, it and the others know how far each reads. -/
theorem Held.made {objects : List Object} {s s' : Memory} (held : Held heap objects globals world s) (later : heap.Later s s') (placed : s'.placed = s.placed ++ [entry]) (globals_same : s'.GLOBALS = s.GLOBALS)
    (kept : ∀ entry ∈ s.placed, s'.STRUCTS[entry.1]? = s.STRUCTS[entry.1]?) (items : ∀ array ∈ s.arrays, array ∈ s'.arrays ∧ s'.ARRAYS[array]? = s.ARRAYS[array]?)
    (shaped : Shaped heap s' object entry) (still : ∀ world, heap.outside s world → heap.outside s' world)
    (apart : ∀ {item span}, entry.2 = .list item → s'.spans entry.1 span → ∀ (address : structaddr) (other : Ty) (second : Span), (address, .list other) ∈ s.placed → s.spans address second → second.array = span.array → s'.beside second span) :
    Held heap (objects ++ [object]) globals world s' := by
  have places : ∀ {place : Nat} {one}, s'.placed[place]? = some one → place < s.placed.length ∧ s.placed[place]? = some one ∨ place = s.placed.length ∧ one = entry := fun {place one} there => by
    rw [placed] at there
    by_cases old : place < s.placed.length
    · rw [List.getElem?_append_left old] at there; exact .inl ⟨old, there⟩
    · have last : place = s.placed.length := by have := (List.getElem?_eq_some_iff.mp there).1; simp at this; omega
      subst last; simp at there; exact .inr ⟨rfl, there.symm⟩
  refine ⟨by simp [placed, held.size], fun place one here is there => ?_, fun one two a b type other first second no at_one at_two is_one is_two same => ?_, held.shared_later later globals_same, still _ held.outside⟩
  · rcases places there with ⟨old, there⟩ | ⟨rfl, rfl⟩
    · rw [List.getElem?_append_left (held.size ▸ old)] at is
      exact (held.shaped _ _ _ is there).later later (kept _ (List.mem_of_getElem? there)) items
    · rw [held.size, List.getElem?_append_right (Nat.le_refl _)] at is
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at is
      subst is; exact shaped
  · have old_spans : ∀ {address item span}, (address, Ty.list item) ∈ s.placed → s'.spans address span → s.spans address span := fun member ⟨type, is⟩ => ⟨type, (kept _ member).symm.trans is⟩
    rcases places at_one with ⟨_, old_one⟩ | ⟨here_one, new_one⟩ <;> rcases places at_two with ⟨_, old_two⟩ | ⟨here_two, new_two⟩
    · have is_one := old_spans (List.mem_of_getElem? old_one) is_one
      have ⟨a, b, c⟩ := held.apart one two a b type other first second no old_one old_two is_one (old_spans (List.mem_of_getElem? old_two) is_two) same
      exact ⟨a, b, fun kept is => c kept ((items _ (held.own_array old_one is_one)).2.symm.trans is)⟩
    · subst new_two; exact (apart rfl is_two a type first (List.mem_of_getElem? old_one) (old_spans (List.mem_of_getElem? old_one) is_one) same)
    · subst new_one; exact (apart rfl is_one b other second (List.mem_of_getElem? old_two) (old_spans (List.mem_of_getElem? old_two) is_two) same.symm).turned same.symm
    · exact absurd (here_one.trans here_two.symm) no

/-- A field written: the object with its new value, every other thing as it was. -/
theorem Held.written {objects : List Object} {made : Class} {vs : List val} {fields : List (String × Value)} (held : Held heap objects globals world s) (ready : heap.ready s) (known : heap.classes.lookup word = some made) (typed : heap.types made.place = some type)
    (there : s.placed[place]? = some (address, .record word)) (at_address : s.STRUCTS[address]? = some ⟨type, ((made.front ++ vs).map .val).toArray⟩) (size : vs.length = made.parts.length)
    (holds : ∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v])
    (apart : made.fields.Nodup) (field_is : made.fields[i]? = some field) (type_is : made.parts[i]? = some one) (stands : Stands heap s one value [v]) (few : i + made.front.length < 2 ^ 32) :
    let after := { s with STRUCTS := s.STRUCTS.set! address ⟨type, (Array.set! ((made.front ++ vs).map .val).toArray (UInt32.ofNat (i + made.front.length)).toNat (.val v))⟩ }
    heap.Later s after ∧ Held heap (objects.set place (.record word (Language.Forms.replaced field value fields))) globals world after := by
  intro after
  have at_i : (UInt32.ofNat (i + made.front.length)).toNat = i + made.front.length := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]
  have inside := (Array.getElem?_eq_some_iff.mp at_address).1
  have new : after.STRUCTS[address]? = some ⟨type, ((made.front ++ vs.set i v).map .val).toArray⟩ := by
    simp only [after, at_i, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]
    simp [List.set_append_right]
  have other : ∀ place, place ≠ address → after.STRUCTS[place]? = s.STRUCTS[place]? := fun place no => by
    simp only [after, Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_ne (Ne.symm no)
  have others : ∀ {place' entry}, place' ≠ place → s.placed[place']? = some entry → entry.1 ≠ address := fun {place' entry} no there' same => by
    have one : (s.placed.map (·.1))[place']? = some address := by rw [List.getElem?_map, there', Option.map_some, same]
    have two : (s.placed.map (·.1))[place]? = some address := by rw [List.getElem?_map, there]; rfl
    exact no (((heap.placed_apart ready).getElem?_inj (List.getElem?_eq_some_iff.mp one).1).mp (one.trans two.symm))
  have later : heap.Later s after := Own.later ready (.field _ (List.mem_of_getElem? there) at_address) (fun place' kept is ⟨_, one, two⟩ => (other _ fun same => by
      subst same; cases is.symm.trans at_address
      exact heap.separate (object := .record word) (by simp [holder, known]) typed one two).trans is) ⟨[], (List.append_nil _).symm⟩
  refine ⟨later, by rw [List.length_set]; exact held.size, fun place' object entry is there' => ?_, fun one two a b type other' first second no at_one at_two is_one is_two => ?_, held.shared_later later rfl, held.outside.as rfl rfl⟩
  rotate_left
  · have spans : ∀ {place' address' item span}, s.placed[place']? = some (address', Ty.list item) → after.spans address' span → s.spans address' span := fun {place' _ _ _} at_ ⟨type, is⟩ =>
      ⟨type, (other _ (others (by rintro rfl; cases there.symm.trans at_) at_)).symm.trans is⟩
    exact held.apart one two a b type other' first second no at_one at_two (spans at_one is_one) (spans at_two is_two)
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
    refine (held.shaped _ _ _ is there').later later (other _ (others same there')) fun _ member => ⟨member, rfl⟩
rests_on Held.written

/-- A global that holds something shared is written: a variable's new value, a constant's first. -/
theorem global_later {entry : String × Shared} {v : val} (ready : heap.ready s) (member : entry ∈ heap.shared) (place : address ∈ entry.2.places) (there : s.GLOBALS[address]? = some kept) :
    heap.Later s { s with GLOBALS := s.GLOBALS.set! address { kept with VALUE := v } } :=
  Own.later ready (.global member place there) (fun _ _ there _ => there) ⟨[], (List.append_nil _).symm⟩
theorem global_there {s : Memory} {address : globaladdr} (there : s.GLOBALS[address]? = some kept) : (s.GLOBALS.set! address new)[address]? = some new := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, (Array.getElem?_eq_some_iff.mp there).1]
theorem global_else {s : Memory} {address other : globaladdr} (no : other ≠ address) : (s.GLOBALS.set! address new)[other]? = s.GLOBALS[other]? := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm no]
/-- What is shared takes a new value, every other thing stays: nothing but its own globals changed. -/
theorem Held.shares {objects : List Object} {s s' : Memory} (held : Held heap objects globals world s) (later : heap.Later s s') (known : heap.shared.lookup key = some sharing)
    (placed : s'.placed = s.placed) (arrays : s'.arrays = s.arrays) (structs : s'.STRUCTS = s.STRUCTS) (items : s'.ARRAYS = s.ARRAYS) (still : ∀ world, heap.outside s world → heap.outside s' world)
    (others : ∀ address ∉ sharing.places, s'.GLOBALS[address]? = s.GLOBALS[address]?) (holds : sharing.Holds heap s' (some value)) :
    Held heap objects (Language.Forms.replaced key value globals) world s' where
  size := by rw [placed]; exact held.size
  outside := still _ held.outside
  shaped place object entry one two := (held.shaped place object entry one (placed ▸ two)).later later (by rw [structs]) fun array member => ⟨arrays ▸ member, by rw [items]⟩
  apart one two a b type other first second no at_one at_two is_one is_two same := by
    rw [placed] at at_one at_two
    simp only [Memory.spans, structs] at is_one is_two
    have ⟨a, b, c⟩ := held.apart one two a b type other first second no at_one at_two is_one is_two same
    exact ⟨a, b, fun kept is => c kept (by rw [← items]; exact is)⟩
  shared name other is := by
    by_cases same : name = key
    · subst same; cases known.symm.trans is
      simpa [Language.Forms.replaced] using holds
    · have apart := heap.shared_apart _ (lookup_mem is) _ (lookup_mem known) same
      rw [lookup_replaced (beq_eq_false_iff_ne.mpr same)]
      exact (held.shared name other is).later later fun address member => others address (apart address member)
rests_on Held.shares
end Language.Wasm
