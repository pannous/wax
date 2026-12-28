exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
cut('records.lean',"/-- A new struct moves nothing that was there. -/","/-- The struct a tag and its parts on the stack are made into. -/","""/-- A step of the program's own leaves what a store holds where a new struct, a new array or a written field cannot reach it. -/
theorem Own.later {s s' : Memory} (ready : heap.ready s) (own : Own heap.cases heap.holder heap.types s s')
    (fixed : ∀ (address : structaddr) (kept : structinst), s.STRUCTS[address]? = some kept → heap.fixed kept.TYPE → s'.STRUCTS[address]? = some kept)
    (placed : ∃ more, s'.placed = s.placed ++ more) : heap.Later s s' :=
  let after := heap.own ready own
  let ⟨more, is⟩ := placed
  ⟨after.1, after.2.1, after.2.2, fixed, fun place entry there => by rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there⟩
theorem kept_grown {s : Memory} {new : structinst} (there : s.STRUCTS[address]? = some kept) : (s.STRUCTS ++ #[new])[address]? = s.STRUCTS[address]? :=
  Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1
/-- A new object moves nothing that was there. -/
theorem object_later {new : structinst} (ready : heap.ready s) (known : heap.holder type = some place) (at_type : heap.types place = some new.TYPE) :
    heap.Later s { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [(s.STRUCTS.size, type)] } :=
  Own.later ready (.object known at_type) (fun _ _ there _ => (kept_grown there).trans there) ⟨_, rfl⟩
/-- A case's value is no object. -/
theorem grown_quiet {new : structinst} (ready : heap.ready s) (known : heap.cases.lookup word = some made) (at_type : heap.types made.place = some new.TYPE) :
    heap.Quiet s { s with STRUCTS := s.STRUCTS ++ #[new] } where
  later := Own.later ready (.case known at_type) (fun _ _ there _ => (kept_grown there).trans there) ⟨[], (List.append_nil _).symm⟩
  objects := rfl
  arrays := rfl
  kept entry member := let ⟨_, _, _, there, _⟩ := heap.placed ready entry member; kept_grown there
  items _ _ := rfl

""")
cut('records.lean',"/-- No two classes have one tag. -/","theorem changed_is","""/-- An instance's object, its class and its struct. -/
theorem Held.instance_ {objects : List Object} (held : Held heap objects s) (stands : Stands heap s (.record word) value [v]) (known : heap.classes.lookup word = some made) :
    ∃ (place : Nat) (address : structaddr) (type : deftype) (vs : List val) (fields : List (String × Value)), value = .object place ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ heap.types made.place = some type ∧ s.placed[place]? = some (address, .record word) ∧
      objects[place]? = some (.record word fields) ∧ s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ ∧ vs.length = made.parts.length ∧
      ∀ (i : Nat) name type, made.fields[i]? = some name → made.parts[i]? = some type → ∃ value v, fields.lookup name = some value ∧ vs[i]? = some v ∧ Stands heap s type value [v] := by
  cases stands with | @record place address _ there =>
  have inside : place < objects.length := held.size ▸ (List.getElem?_eq_some_iff.mp there).1
  have object := List.getElem?_eq_getElem inside
  have shaped := held.shaped _ _ _ object there
  generalize objects[place] = one at object shaped
  cases shaped with | record there_known typed at_address size holds =>
  cases known.symm.trans there_known
  exact ⟨_, _, _, _, _, rfl, rfl, typed, there, object, at_address, size, holds⟩

""")
cut('records.lean',"/-- A new instance is the last object. -/","/-- A field written:","""/-- A new object is the last one; where it is a list that shares its array, it and the others know how far each reads. -/
theorem Held.made {objects : List Object} {s s' : Memory} (held : Held heap objects s) (later : heap.Later s s') (placed : s'.placed = s.placed ++ [entry])
    (kept : ∀ entry ∈ s.placed, s'.STRUCTS[entry.1]? = s.STRUCTS[entry.1]?) (items : ∀ array ∈ s.arrays, array ∈ s'.arrays ∧ s'.ARRAYS[array]? = s.ARRAYS[array]?)
    (shaped : Shaped heap s' object entry)
    (apart : ∀ {item span}, entry.2 = .list item → s'.spans entry.1 span → ∀ (address : structaddr) (other : Ty) (second : Span), (address, .list other) ∈ s.placed → s.spans address second → second.array = span.array →
      second.stop ≤ span.shares.toNat ∧ span.stop ≤ second.shares.toNat) :
    Held heap (objects ++ [object]) s' := by
  have places : ∀ {place : Nat} {one}, s'.placed[place]? = some one → place < s.placed.length ∧ s.placed[place]? = some one ∨ place = s.placed.length ∧ one = entry := fun {place one} there => by
    rw [placed] at there
    by_cases old : place < s.placed.length
    · rw [List.getElem?_append_left old] at there; exact .inl ⟨old, there⟩
    · have last : place = s.placed.length := by have := (List.getElem?_eq_some_iff.mp there).1; simp at this; omega
      subst last; simp at there; exact .inr ⟨rfl, there.symm⟩
  refine ⟨by simp [placed, held.size], fun place one here is there => ?_, fun one two a b type other first second no at_one at_two is_one is_two same => ?_⟩
  · rcases places there with ⟨old, there⟩ | ⟨rfl, rfl⟩
    · rw [List.getElem?_append_left (held.size ▸ old)] at is
      exact (held.shaped _ _ _ is there).later later (kept _ (List.mem_of_getElem? there)) items
    · rw [held.size, List.getElem?_append_right (Nat.le_refl _)] at is
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at is
      subst is; exact shaped
  · have old_spans : ∀ {address item span}, (address, Ty.list item) ∈ s.placed → s'.spans address span → s.spans address span := fun member ⟨type, is⟩ => ⟨type, (kept _ member).symm.trans is⟩
    rcases places at_one with ⟨_, old_one⟩ | ⟨here_one, new_one⟩ <;> rcases places at_two with ⟨_, old_two⟩ | ⟨here_two, new_two⟩
    · exact held.apart one two a b type other first second no old_one old_two (old_spans (List.mem_of_getElem? old_one) is_one) (old_spans (List.mem_of_getElem? old_two) is_two) same
    · subst new_two; exact (apart rfl is_two a type first (List.mem_of_getElem? old_one) (old_spans (List.mem_of_getElem? old_one) is_one) same).1
    · subst new_one; exact (apart rfl is_one b other second (List.mem_of_getElem? old_two) (old_spans (List.mem_of_getElem? old_two) is_two) same.symm).2
    · exact absurd (here_one.trans here_two.symm) no

""")
edit('records.lean',[
("(there : s.placed[place]? = some address) (at_address","(there : s.placed[place]? = some (address, .record word)) (at_address"),
])
cut('records.lean',"  have kinds : ∀ place, kind","  · subst same\n    cases there.symm","""  have others : ∀ {place' entry}, place' ≠ place → s.placed[place']? = some entry → entry.1 ≠ address := fun {place' entry} no there' same => by
    have one : (s.placed.map (·.1))[place']? = some address := by rw [List.getElem?_map, there', Option.map_some, same]
    have two : (s.placed.map (·.1))[place]? = some address := by rw [List.getElem?_map, there]; rfl
    exact no (((heap.placed_apart ready).getElem?_inj (List.getElem?_eq_some_iff.mp one).1).mp (one.trans two.symm))
  have later : heap.Later s after := Own.later ready (.field _ (List.mem_of_getElem? there) at_address) (fun place' kept is ⟨_, _, one, two⟩ => (other _ fun same => by
      subst same; cases is.symm.trans at_address
      exact heap.separate (object := .record word) (by simp [holder, known]) typed one two).trans is) ⟨[], (List.append_nil _).symm⟩
  refine ⟨later, by rw [List.length_set]; exact held.size, fun place' object entry is there' => ?_, fun one two a b type other' first second no at_one at_two is_one is_two => ?_⟩
  rotate_left
  · have spans : ∀ {place' address' item span}, s.placed[place']? = some (address', Ty.list item) → after.spans address' span → s.spans address' span := fun {place' _ _ _} at_ ⟨type, is⟩ =>
      ⟨type, (other _ (others (by rintro rfl; cases there.symm.trans at_) at_)).symm.trans is⟩
    exact held.apart one two a b type other' first second no at_one at_two (spans at_one is_one) (spans at_two is_two)
  by_cases same : place' = place
""")
edit('records.lean',[("""later later (other _ ?_)
    rintro rfl
    exact same (((heap.placed_apart ready).getElem?_inj (List.getElem?_eq_some_iff.mp there').1).mp (there'.trans there.symm))
""","later later (other _ (others same there')) fun _ member => ⟨member, rfl⟩\n")])
