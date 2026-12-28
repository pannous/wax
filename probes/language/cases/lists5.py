exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('sound.lean',[("  named : heap.Named\n",""),(".instance_ carries.named value",".instance_ value"),(".instance_ carries.named subject",".instance_ subject"),
("    have later := grown_later (new := new) later1.1 at_type (.inr ⟨⟨_, known⟩, rfl⟩)\n","    have later := object_later (new := new) (type := .record word) later1.1 (by simp [Heap.holder, holder, known]) at_type\n"),
("good1.objects.made (object := .record word (shaped.fields.zip values)) later1.1 later (.record","good1.objects.made (object := .record word (shaped.fields.zip values)) later rfl (fun entry member => let ⟨_, _, _, there, _⟩ := heap.placed later1.1 entry member; kept_grown there) (fun _ member => ⟨member, rfl⟩) (.record"),
("(stand1.part some_values i type _ _ two value v).later later⟩)\n","(stand1.part some_values i type _ _ two value v).later later⟩) nofun\n"),
("""Stands.all (.record known at_type
      (by rw [← good1.objects.size]; simp) (by rw [kind, at_new, shape]; rfl))""","""Stands.all (.record (by rw [← good1.objects.size]; simp))"""),
])

edit('checks.lean',[("(apart (·.tag) places.classes && entries.all (Entry.right program (moduleOf program places entries)))","entries.all (Entry.right program (moduleOf program places entries))"),
("""  named _ _ _ _ one other same := by
    simp only [compiles, Bool.and_eq_true] at check
    rw [← serves.classes] at one other
    exact apart_tags check.2.1 one other same
""",""),("List.all_eq_true.mp check.2.2 _ member","List.all_eq_true.mp check.2 _ member")])
