from edit import edits
edits("wasm/patterns.lean",
('''/-- A cast to the type a struct has gives the struct. -/
theorem cast_ends {s : Memory} {m : moduleinst} {stack : List val} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (there : s.STRUCTS[address]? = some ⟨type, fields⟩)
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX place)), rfl⟩ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome := by
''','''/-- A cast to the type a reference has gives the reference. -/
theorem cast_keeps {r : ref_} {s : Memory} {m : moduleinst} {stack : List val} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (plain : instr_is_ref (val_to_instr (.ref r)) = some r)
    (has : Ref_ok s r (.REF none (.typeuse (.deftype type)))) (h : Within d (s, ⟨locals, m⟩) (pushed (.ref r :: stack)) (.REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX place)), rfl⟩ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (.ref r :: stack)) rest after outcome := by
'''),
('''  cases same
  cases is
  rcases more with rfl | ⟨no, _⟩
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h
  · refine absurd (Ref_ok.sub (.struct_ (s := s) (a := address) (dt := type) (by rw [there]; rfl)) (.null .refl) (.mk (.typeuse (.deftype valid)))) ?_
''','''  cases same
  cases plain.symm.trans is
  rcases more with rfl | ⟨no, _⟩
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h
  · refine absurd (Ref_ok.sub has (.null .refl) (.mk (.typeuse (.deftype valid)))) ?_
'''),
('''    rw [← found]; exact no
''','''    rw [← found]; exact no
theorem cast_ends {s : Memory} {m : moduleinst} {stack : List val} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (there : s.STRUCTS[address]? = some ⟨type, fields⟩)
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX place)), rfl⟩ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome :=
  cast_keeps typed valid rfl (.struct_ (by rw [there]; rfl)) h
'''))
edits("wasm/compiled.lean",
("      Compiled m size gives false labels ((.asked depth, place, .function word) :: between) arguments kind.takes rest after →","      Compiled m size gives false [] ((.asked depth, place, .function word) :: between) arguments kind.takes rest after →"),
("  /-- a call of a function's value, which waits in a local while the arguments are computed -/","  /-- a call of a function's value, which waits in a local while the arguments are computed; none of these leaves a loop around the call -/"))
edits("wasm/sound.lean",("refine (low ready good h)","refine (low ready good h)",0))
