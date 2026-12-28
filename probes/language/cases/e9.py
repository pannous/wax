from edit import edits
edits('sound.lean',
("∃ value v, (names.zip values).lookup key = some value ∧ At locals place v ∧ Stands heap s type value [v] := by","∃ name value v, key = .own name ∧ (names.zip values).lookup name = some value ∧ At locals place v ∧ Stands heap s type value [v] := by"),
("""      rw [List.zip_cons_cons, List.lookup_cons]
      split at found
      · next is =>
        cases found
        refine ⟨_, v, rfl, ?_, one⟩""","""      split at found
      · next is =>
        cases found
        refine ⟨name, _, v, by simpa using is, by simp, ?_, one⟩"""),
("""      · next is =>
        exact ih (fun type member => known type (by simp [member])) (by omega) (by omega)
          (fun i v h => by have := there (i + 1) v (by simpa using h); rw [← this]; congr 1; omega) key place type found
""","""      · next is =>
        obtain ⟨other, value, w, same, read, more⟩ := ih (fun type member => known type (by simp [member])) (by omega) (by omega)
          (fun i v h => by have := there (i + 1) v (by simpa using h); rw [← this]; congr 1; omega) key place type found
        subst same
        have apart : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => is (by simp [same])
        exact ⟨other, value, w, rfl, by rw [List.zip_cons_cons, List.lookup_cons, apart]; exact read, more⟩
"""),
("    show Left _ _ _ _ _ _ _ _ (.ret","    show Left _ _ _ _ _ _ _ _ _ (.ret"),
("Own heap.cases ","Own heap.frozen "),
("(by simp [State.read, read])","(show state.locals.lookup _ = _ from read)"),
("place whole).lookup key = some (place, whole)","place whole).lookup (.own key) = some (place, whole)"),
("place whole).lookup (limitOf key) = some","place whole).lookup (.own (limitOf key)) = some"),
("place whole).lookup name = some (at_, whole)","place whole).lookup (.own name) = some (at_, whole)"),
("      simp [counting, List.lookup_cons, beq_eq_false_iff_ne.mpr limitOf_other]","      simp [counting, List.lookup_cons, limitOf_other]"),
("⟨good1.size_is, held2, ?_⟩, h⟩\n      rw [Language.Forms.State.operate_keeps]; exact good1.holds_later later2","⟨good1.size_is, held2, ?_⟩, h⟩\n      intro name place type known\n      obtain ⟨value, v, read, more⟩ := good1.holds_later later2 name place type known\n      exact ⟨value, v, by cases name with | own => simpa only [Pins.known, Language.Forms.State.operate_keeps] using read | asked => exact read, more⟩"),
("grown_quiet (new := new) later1.1 known at_type","grown_quiet (new := new) later1.1 (Heap.case_frozen known) at_type"),
)
