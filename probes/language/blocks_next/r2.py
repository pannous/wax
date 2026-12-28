from apart_change import change
change("declaring",
 ("∧ ∀ address, own address = true → address ∈ s.outside.map (·.1)) := by", "∧ ∀ address object, own address = true → state.objects[address]? = some object → (address, object) ∈ s.outside) := by"),
 ("sees, fun address is => ?_⟩\n  rw [← site_is]\n  exact List.mem_map_of_mem (f := (·.1)) (rolled_has is (List.getElem?_eq_getElem (grown.old address is)))\n", "sees, fun address object is there => ?_⟩\n  rw [← site_is]\n  exact rolled_has is (kept more there)\n"),
)
change("inducting",
 ("{w e levels : Value}\n", "{w e levels : Value} {own : Nat → Bool}\n"),
 ("(ready : Ready world e state.globals state.objects) (levelled : Levelled state.objects levels w) (named : Items state.objects (names.map .text) levels)\n    (goes : ∀ (s : Site) objects', Sees state.objects ((s.by []).seen objects') → Beside world [] s [] objects' → state.globals = s.shared →",
  "(ready : Ready world own e state.globals state.objects) (levelled : Levelled (hide own state.objects) levels w) (named : Items (hide own state.objects) (names.map .text) levels)\n    (goes : ∀ (s : Site) objects', Sees (hide own state.objects) ((s.by []).seen objects') → Beside world [] s [] objects' → state.globals = s.shared → (∀ address object, own address = true → state.objects[address]? = some object → (address, object) ∈ s.outside) →"),
 ("  turning [e_is, w_is, part_is there, levels_is]\n", "  turning [e_is, w_is, part_is (hide_sees there (by nofun)), levels_is]\n"),
 ("rintro _ _ ⟨s, more, rfl, -, shares, rfl, stands, sees⟩", "rintro _ _ ⟨s, more, rfl, -, shares, rfl, stands, sees, outside⟩"),
 ("(Stands.with_fewer (places := s.beside) stands (by simp) (by simp))) shares.symm\n", "(Stands.with_fewer (places := s.beside) stands (by simp) (by simp))) shares.symm outside\n"),
 ("{k : Value} (ready : Ready world e state.globals state.objects) (writes : Writes state.objects written w) (levelled : Levelled state.objects levels w) (named : Items state.objects (names.map .text) levels)\n    (constants_ : AllHeld state.objects constants k)",
  "{k : Value} (ready : Ready world own e state.globals state.objects) (writes : Writes (hide own state.objects) written w) (levelled : Levelled (hide own state.objects) levels w) (named : Items (hide own state.objects) (names.map .text) levels)\n    (constants_ : AllHeld (hide own state.objects) constants k)"),
 ("Sees state.objects objects' ∧\n      ∃ types nesting", "Sees state.objects objects' ∧ Sees (hide own state.objects) (hide own objects') ∧\n      ∃ types nesting"),
 ("(∃ ids, Inducts objects' levels", "(∃ ids, Inducts (hide own objects') levels"),
 ("value = .object address → state.objects[address]? = some object → object = .hidden) := by", "value = .object address → (hide own state.objects)[address]? = some object → object = .hidden) := by"),
 ("(by exact levelled) (by exact named) fun more1 _ apart => ?_)\n  have more1_ : Sees objects (objects ++ more1) := Sees.more more1\n", "(by exact levelled.seen hide_sees) (by exact named.seen hide_sees) fun more1 _ apart => ?_)\n  have more1_ : Sees (hide own objects) (hide own (objects ++ more1)) := hide_grows ready.old more1\n"),
 ("(by exact ready.seen more1_)", "(by exact ready.more more1)"),
 ("fun s objects1 sees1 h1 shares => ?_)\n  replace sees1 : Sees objects ((s.by []).seen objects1)", "fun s objects1 sees1 h1 shares outside => ?_)\n  replace outside : ∀ address object, own address = true → objects[address]? = some object → (address, object) ∈ s.outside := fun address object is there => outside address object is (kept more1 there)\n  have owns : ∀ address, own address = true → (s.by []).own address = true := fun address is => let ⟨object, there, _⟩ := ready.stand address is\n    Site.own_is.mpr ((s.by []).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) (outside address object is there)))))\n  replace sees1 : Sees (hide own objects) ((s.by []).seen objects1)"),
 ("have all_sees : Sees objects ((s.by", "have all_sees : Sees (hide own objects) ((s.by"),
 ("""  have last (one two : Object) : Sees ((s.by []).seen objects15) (objects15 ++ [one] ++ [two]) := by rw [List.append_assoc]; exact Sees.then hide_sees (Sees.more _)
  have beside (one two : Object) : Sees ((s.by []).seen objects15) (hide (· == (objects15 ++ [one]).length) (objects15 ++ [one] ++ [two])) := fun there shown => by
    have there := hide_sees there shown
    have low := (List.getElem?_eq_some_iff.mp there).1
    exact shown_at (by rw [List.append_assoc, List.getElem?_append_left low]; exact there) (by simp; omega)
""", """  have last (one two : Object) : Sees ((s.by []).seen objects15) (hide own (objects15 ++ [one] ++ [two])) := fun {address _} there shown => by
    obtain ⟨free, there⟩ := hidden_at there shown
    refine shown_at (by rw [List.append_assoc]; exact kept _ there) ?_
    cases is : own address
    · rfl
    · rw [owns _ is] at free; cases free
  have beside (one two : Object) : Sees ((s.by []).seen objects15) (hide (· == (objects15 ++ [one]).length) (hide own (objects15 ++ [one] ++ [two]))) := fun there shown => by
    have low := (List.getElem?_eq_some_iff.mp (hide_sees there shown)).1
    exact shown_at (last one two there shown) (by simp; omega)
  have fresh (one : Object) : own (objects15 ++ [one]).length = false := by
    cases is : own (objects15 ++ [one]).length
    · rfl
    · have := h15.stands.checking.inside _ (Site.own_is.mp (owns _ is)); simp at this; omega
  have raw (one two : Object) : Sees objects (objects15 ++ [one] ++ [two]) := fun {address object} there shown => by
    cases is : own address
    · exact hide_sees (last one two (Sees.then all_sees upto15.sees (shown_at there is) shown) shown) shown
    · rw [List.append_assoc]; exact kept _ (h15.stands.checking.naming.2 _ (outside address object is there))
"""),
 ("refine ⟨_, rfl, Sees.then (Sees.then all_sees upto15.sees) (last _ _), types10,", "refine ⟨_, rfl, raw _ _, Sees.then (Sees.then all_sees upto15.sees) (last _ _), types10,"),
 ("rfl, List.getElem?_concat_length, by simp only", "rfl, shown_at List.getElem?_concat_length (fresh _), by simp only"),
)
change("declared_block",
 ("/-- `block_declarations`. -/\n", """/-- What is hidden in two turns is hidden at once. -/
theorem hide_out {own : Nat → Bool} {out : Nat} {objects : List Object} : hide (withOut own out) objects = hide (· == out) (hide own objects) := by
  refine List.ext_getElem? fun place => ?_
  simp only [hide, withOut, List.getElem?_mapIdx, Option.map_map]
  congr 1; funext object
  by_cases a : own place <;> by_cases b : place == out <;> simp [a, b]
/-- `block_declarations`. -/
"""),
 ("(ready : Ready world e state.globals state.objects) (writes : Writes state.objects written w) (levelled : Levelled state.objects levels w) (named : Items state.objects (names.map .text) levels)\n    (ids_ : Items state.objects",
  "(ready : Ready world own e state.globals state.objects) (writes : Writes (hide own state.objects) written w) (levelled : Levelled (hide own state.objects) levels w) (named : Items (hide own state.objects) (names.map .text) levels)\n    (ids_ : Items (hide own state.objects)"),
 ("Sees state.objects objects' ∧\n      ∃ types", "Sees state.objects objects' ∧ Sees (hide own state.objects) (hide own objects') ∧\n      ∃ types"),
 ("∧ Inducts objects' levels k written (written.constants names ids) nesting made plain frame found taken cases_ facts ∧\n        Blocks objects' (written.block names ids frame.indices found taken.plain) facts ∧ Items objects' groups.flatten value ∧ Paired (Declares objects') (written.declarations names ids frame.indices found).flatten groups.flatten ∧ ∀ group ∈ groups, Heads objects' facts group)",
  "∧ Inducts (hide own objects') levels k written (written.constants names ids) nesting made plain frame found taken cases_ facts ∧\n        Blocks (hide own objects') (written.block names ids frame.indices found taken.plain) facts ∧ Items (hide own objects') groups.flatten value ∧ Paired (Declares (hide own objects')) (written.declarations names ids frame.indices found).flatten groups.flatten ∧ ∀ group ∈ groups, Heads (hide own objects') facts group)"),
 ("""  have none_ {objects : List Object} : hide (fun _ => false) objects = objects := by
    refine List.ext_getElem? fun place => ?_
    simp only [hide, List.getElem?_mapIdx]; cases objects[place]? <;> rfl
  have old {objects : List Object} : Old (fun _ => false) objects := fun _ is => by cases is
""", ""),
 ("  straight [part_is there, List.lookup]\n  refine (family_list_count _ (by exact listed) _).mpr ?_\n", "  straight [part_is (hide_sees there (by nofun)), List.lookup]\n  refine (family_list_count _ (by exact hide_sees listed (by nofun)) _).mpr ?_\n"),
 ("= objects1 at places_there ⊢\n  have sees1 : Sees objects objects1 := by rw [← objects1_is, List.append_assoc]; exact Sees.more _\n", "= objects1 at places_there ⊢\n  have ready1 : Ready world own e globals objects1 := by rw [← objects1_is]; exact (ready.more _).more _\n  have raw1 : Sees objects objects1 := by rw [← objects1_is, List.append_assoc]; exact Sees.more _\n  have sees1 : Sees (hide own objects) (hide own objects1) := by rw [← objects1_is, List.append_assoc]; exact hide_grows ready.old _\n"),
 ("  onward made_ints (own := fun _ => false) (state := State.mk _ _ _ _) old (fun", "  onward made_ints (own := own) (state := State.mk _ _ _ _) (by exact ready1.old) (fun"),
 ("    intro place item is now own _ _ old' sees\n", "    intro place item is now own' _ _ old' sees\n", 4),
 ("    simp only [none_] at sees\n", "", 3),
 ("  rw [ints_long, none_] at firsts_\n  have firsts_ : Items (objects1 ++ more2)", "  rw [ints_long] at firsts_\n  have firsts_ : Items (hide own (objects1 ++ more2))"),
 ("  have sees2 : Sees objects (objects1 ++ more2) := Sees.then sees1 (Sees.more _)\n", "  have ready2 := ready1.more more2\n  have raw2 : Sees objects (objects1 ++ more2) := Sees.then raw1 (Sees.more _)\n  have sees2 : Sees (hide own objects) (hide own (objects1 ++ more2)) := Sees.then sees1 (hide_grows ready1.old _)\n"),
 ("generalize objects1 ++ more2 = objects2 at firsts_ sees2 places_there ⊢", "generalize objects1 ++ more2 = objects2 at firsts_ ready2 raw2 sees2 places_there ⊢"),
 ("  onward made_terms (own := fun _ => false) (state := State.mk _ _ _ _) old (fun", "  onward made_terms (own := own) (state := State.mk _ _ _ _) (by exact ready2.old) (fun"),
 ("  rw [ints_long, none_] at constants_\n  have constants_ : AllHeld (objects2 ++ more3)", "  rw [ints_long] at constants_\n  have constants_ : AllHeld (hide own (objects2 ++ more3))"),
 ("  have sees3 : Sees objects (objects2 ++ more3) := Sees.then sees2 (Sees.more _)\n  have firsts_ := shift (Sees.more more3) firsts_\n", "  have ready3 := ready2.more more3\n  have raw3 : Sees objects (objects2 ++ more3) := Sees.then raw2 (Sees.more _)\n  have sees3 : Sees (hide own objects) (hide own (objects2 ++ more3)) := Sees.then sees2 (hide_grows ready2.old _)\n  have firsts_ := shift (hide_grows ready2.old more3) firsts_\n"),
 ("generalize objects2 ++ more3 = objects3 at firsts_ constants_ sees3 places_there ⊢", "generalize objects2 ++ more3 = objects3 at firsts_ constants_ ready3 raw3 sees3 places_there ⊢"),
 ("(ready.seen sees3) (writes.seen sees3)", "ready3 (writes.seen sees3)"),
 ("⟨objects4, rfl, sees4, types,", "⟨objects4, rfl, raw4, sees4, types,"),
 ("  have onto4 : Sees objects (hide (· == facts) objects4) := fun", "  have open_ := (hidden_at facts_there (by nofun)).1\n  have onto4 : Sees (hide own objects) (hide (· == facts) (hide own objects4)) := fun"),
 ("  have keep4 : Sees objects3 (hide (· == facts) objects4) := fun {place object} at_ shown => shown_at (sees4 at_ shown) (by\n    simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact shown (new_ _ _ rfl at_))\n  have places_there := sees4 places_there (by nofun)\n",
  "  have keep4 : Sees (hide own objects3) (hide (· == facts) (hide own objects4)) := fun {place object} at_ shown => shown_at (sees4 at_ shown) (by\n    simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact shown (new_ _ _ rfl at_))\n  have apart4 : ∀ {place object}, objects3[place]? = some object → object ≠ .hidden → place ≠ facts := fun {place object} at_ shown is => by subst is; exact shown (new_ _ _ rfl (shown_at at_ open_))\n  have places_there := raw4 places_there (by nofun)\n"),
 ("  have old4 : Old (· == facts) objects4 := fun place is => by simp at is; subst is; exact (List.getElem?_eq_some_iff.mp facts_there).1\n",
  "  have facts_raw := hide_sees facts_there (by nofun)\n  have old_with {objects : List Object} (raw : Sees objects3 objects) : Old own objects := fun place is => let ⟨_, there, shown⟩ := ready3.stand place is; (List.getElem?_eq_some_iff.mp (raw there shown)).1\n  have old4 : Old (withOut own facts) objects4 := fun place is => by\n    simp only [withOut, Bool.or_eq_true, beq_iff_eq] at is\n    rcases is with is | rfl\n    · exact old_with raw4 place is\n    · exact (List.getElem?_eq_some_iff.mp facts_raw).1\n"),
 ("onward made_places (own := (· == facts))", "onward made_places (own := withOut own facts)"),
 ("    obtain ⟨low, rfl⟩ := ints_place is\n    refine Calls.rightly (ids_told", "    obtain ⟨low, rfl⟩ := ints_place is\n    rw [hide_out] at sees\n    refine Calls.rightly (ids_told"),
 ("straight [State.changed, kept more5 facts_there]", "straight [State.changed, kept more5 facts_raw]"),
 ("have := old4 facts (by simp); simp; omega", "have := old4 facts (by simp [withOut]); simp; omega"),
 ("  have hidden : hide (· == facts) ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields))) = hide (· == facts) (objects4 ++ more5) := by\n    have := State.hiding_set (places := (· == facts))", "  have hidden : hide (withOut own facts) ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields))) = hide (withOut own facts) (objects4 ++ more5) := by\n    have := State.hiding_set (places := withOut own facts)"),
 ("(object := .record \"InductiveFacts\" (replaced \"cases\" I fields)) (by simp)\n", "(object := .record \"InductiveFacts\" (replaced \"cases\" I fields)) (by simp [withOut])\n"),
 ("  have facts_there' : ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields)))[facts]? = some (.record \"InductiveFacts\" (replaced \"cases\" I fields)) := List.getElem?_set_self low\n",
  "  have facts_there' : (hide own ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields))))[facts]? = some (.record \"InductiveFacts\" (replaced \"cases\" I fields)) := shown_at (List.getElem?_set_self low) open_\n  have raw5 : Sees objects3 ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields))) := fun at_ shown => by\n    rw [List.getElem?_set_ne (Ne.symm (apart4 at_ shown))]; exact kept _ (raw4 at_ shown)\n"),
 ("  have onto5 : Sees (hide (· == facts) objects4) (hide (· == facts) ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields)))) := by rw [hidden]; exact hide_grows old4 _\n  rw [← hidden] at ids_held\n",
  "  have onto5 : Sees (hide (· == facts) (hide own objects4)) (hide (· == facts) (hide own ((objects4 ++ more5).set facts (.record \"InductiveFacts\" (replaced \"cases\" I fields))))) := by rw [← hide_out, ← hide_out, hidden]; exact hide_grows old4 _\n  rw [← hidden, hide_out] at ids_held\n"),
 ("= objects5 at onto5 inducts ids_held ⊢\n  have sees5 : Sees objects objects5 := Sees.then", "= objects5 at onto5 raw5 inducts ids_held ⊢\n  have old5 := old_with raw5\n  have sees5 : Sees (hide own objects) (hide own objects5) := Sees.then"),
 ("  have keep5 : Sees objects3 objects5 :=", "  have keep5 : Sees (hide own objects3) (hide own objects5) :="),
 ("(written.case_ids ids) objects5 I :=", "(written.case_ids ids) (hide own objects5) I :="),
 ("(hide_sees (objects := objects5))", "(hide_sees (objects := hide own objects5))", 3),
 ("  straight [part_is facts_there5, block_is, part_is block_there, List.lookup]\n  refine (family_list_count _ (by exact listed') _).mpr ?_\n", "  straight [part_is (hide_sees facts_there5 (by nofun)), block_is, part_is (hide_sees block_there (by nofun)), List.lookup]\n  refine (family_list_count _ (by exact hide_sees listed' (by nofun)) _).mpr ?_\n"),
 ("  have sees6 : Sees objects5 objects6 := by rw [← objects6_is, List.append_assoc]; exact Sees.more _\n", "  have raw6 : Sees objects5 objects6 := by rw [← objects6_is, List.append_assoc]; exact Sees.more _\n  have old6 := old_with (Sees.then raw5 raw6)\n  have sees6 : Sees (hide own objects5) (hide own objects6) := by rw [← objects6_is, List.append_assoc]; exact hide_grows old5 _\n"),
 ("  onward block_declared (own := fun _ => false) (state := State.mk _ _ _ _) old (fun", "  onward block_declared (own := own) (state := State.mk _ _ _ _) (by exact old6) (fun"),
 ("    have sees : Sees objects5 _ := Sees.then sees6 sees\n", "    have sees : Sees (hide own objects5) _ := Sees.then sees6 sees\n"),
 ("  rw [none_] at listed told\n  have sees7 : Sees objects5 (objects6 ++ more7) := Sees.then sees6 (Sees.more _)\n  refine ⟨_, rfl, Sees.then sees5 sees7,", "  have sees7 : Sees (hide own objects5) (hide own (objects6 ++ more7)) := Sees.then sees6 (hide_grows old6 _)\n  refine ⟨_, rfl, Sees.then (Sees.then raw3 raw5) (Sees.then raw6 (Sees.more _)), Sees.then sees5 sees7,"),
 ("    rw [← objects6_is, List.append_assoc, List.append_assoc]; exact hide_grows (fun place is => by simp at is; subst is; exact (List.getElem?_eq_some_iff.mp facts_there5).1) _\n",
  "    rw [← hide_out, ← hide_out, ← objects6_is, List.append_assoc, List.append_assoc]\n    refine hide_grows (fun place is => ?_) _\n    simp only [withOut, Bool.or_eq_true, beq_iff_eq] at is\n    rcases is with is | rfl\n    · exact old5 place is\n    · exact (List.getElem?_eq_some_iff.mp (hide_sees facts_there5 (by nofun))).1\n"),
)
