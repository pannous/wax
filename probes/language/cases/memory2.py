exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
cut('records.lean',"/-- A new struct moves nothing that was there. -/","/-- The struct a tag and its parts","""/-- A new struct moves nothing that was there. -/
theorem grown_later {new : structinst} {places : List structaddr} (ready : heap.ready s) (at_type : heap.types made.place = some new.TYPE)
    (known : heap.cases.lookup word = some made ∧ places = [] ∨ (∃ fields, heap.classes.lookup word = some ⟨made, fields⟩) ∧ places = [s.STRUCTS.size]) :
    heap.Later s { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ places } := by
  have grown := heap.grown ready new word made places known at_type
  refine ⟨grown.1, grown.2.1, grown.2.2, fun address kept there _ => (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp there).1).trans there, fun place address there => ?_⟩
  obtain ⟨kept, at_address, _⟩ := heap.placed ready _ (List.mem_of_getElem? there)
  exact ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there, by simp only [kind]; rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_address).1]⟩
/-- A case's value is no object. -/
theorem grown_quiet {new : structinst} (ready : heap.ready s) (known : heap.cases.lookup word = some made) (at_type : heap.types made.place = some new.TYPE) :
    heap.Quiet s { s with STRUCTS := s.STRUCTS ++ #[new] } where
  later := by simpa using grown_later (places := []) ready at_type (.inl ⟨known, rfl⟩)
  objects := rfl
  kept address member := by
    obtain ⟨kept, at_address, _⟩ := heap.placed ready _ member
    exact Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_address).1

""")
cut('records.lean',"theorem Heap.objects_apart","/-- An instance's object","")
cut('records.lean',"/-- A new instance is the last object. -/","/-- A field written:","""/-- A new instance is the last object. -/
theorem Held.made {objects : List Object} {new : structinst} (held : Held heap objects s) (ready : heap.ready s)
    (later : heap.Later s { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [s.STRUCTS.size] })
    (shaped : Shaped heap { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [s.STRUCTS.size] } object s.STRUCTS.size) :
    Held heap (objects ++ [object]) { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [s.STRUCTS.size] } where
  size := by simp [held.size]
  shaped place one address is there := by
    by_cases old : place < objects.length
    · rw [List.getElem?_append_left old] at is
      rw [List.getElem?_append_left (held.size ▸ old)] at there
      obtain ⟨kept, at_address, _⟩ := heap.placed ready _ (List.mem_of_getElem? there)
      exact (held.shaped _ _ _ is there).later later (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp at_address).1)
    · have last : place = objects.length := by have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
      subst last
      rw [List.getElem?_append_right (Nat.le_refl _)] at is
      rw [← held.size, List.getElem?_append_right (Nat.le_refl _)] at there
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at is there
      subst is there; exact shaped

""")
edit('records.lean',[
("  have objects_same : heap.objects after = heap.objects s := heap.objects_same (by simp [after]) kinds\n",""),
("heap.written ready at_address known","heap.written ready (List.mem_of_getElem? there) at_address known"),
("⟨objects_same ▸ there, kinds _⟩","⟨there, kinds _⟩"),
("by rw [objects_same, List.length_set]; exact held.size","by rw [List.length_set]; exact held.size"),
("  rw [objects_same] at there'\n",""),
("(heap.objects_apart s).getElem?","(heap.placed_apart ready).getElem?"),
])
edit('sound.lean',[
("    have quiet := grown_quiet (new := new) later1.1 (.inl known) at_type fun ⟨_, _, one, two⟩ => heap.separate one two known at_type\n","    have quiet := grown_quiet (new := new) later1.1 known at_type\n"),
("    have changing : heap.changing new.TYPE := ⟨_, _, known, at_type⟩\n    have later := grown_later (new := new) later1.1 makes at_type\n    have at_new : ({ s1 with STRUCTS := s1.STRUCTS ++ #[new] } : Memory).STRUCTS[s1.STRUCTS.size]? = some new := by simp\n",
"    have later := grown_later (new := new) later1.1 at_type (.inr ⟨⟨_, known⟩, rfl⟩)\n    have at_new : (s1.STRUCTS ++ #[new])[s1.STRUCTS.size]? = some new := by simp\n"),
("(shaped.fields.zip values)) later changing (","(shaped.fields.zip values)) later1.1 later ("),
("(by rw [(heap.objects_grown new).1 changing, ← good1.objects.size]; simp)","(by rw [← good1.objects.size]; simp)"),
])
s=open('sound.lean').read()
s=s.replace("∃ state' s' locals' ending, Stops","∃ (state' : State) (s' : Memory) (locals' : Locals) (ending : Language.Forms.Outcome), Stops").replace("∃ state' s' locals' values vs, Give","∃ (state' : State) (s' : Memory) (locals' : Locals) (values : List Value) (vs : List val), Give").replace("∃ s' ending, program.function","∃ (s' : Memory) (ending : Language.Forms.Outcome), program.function").replace("∃ state' s' locals', Language","∃ (state' : State) (s' : Memory) (locals' : Locals), Language").replace("∃ yes state' s' locals', Language","∃ (yes : Bool) (state' : State) (s' : Memory) (locals' : Locals), Language")
open('sound.lean','w').write(s)
