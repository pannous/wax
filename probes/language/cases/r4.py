t=open('wasm/layout.lean').read()
def r(a,b):
    global t
    assert a in t,a[:90]; t=t.replace(a,b)
r('.refl _, rfl','List.prefix_refl _, rfl')
i=t.index('  rw [and_comm]\n'); j=t.index("/-- A global of one half's own is written")
b=t[i:j]
b=b.replace('''  rw [and_comm]
  refine (fun spares => ⟨spares, ?_⟩ : ∀ spares : layout.Spares mine s _, _) ?_
  · refine ⟨h.functions''','''  intro s'
  suffices spares : layout.Spares mine s s' by
    refine ⟨?_, spares⟩
    refine ⟨h.functions''')
b=b.replace("  · refine ⟨rfl, rfl, List.prefix_append","  · refine ⟨rfl, rfl, List.prefix_append")
t=t[:i]+b+t[j:]
r('''    refine (fun spares => ⟨⟨h.functions, h.since.step spares, h.there, ?_, h.apart, h.arrays, h.arrays_apart⟩, spares⟩ : ∀ spares : layout.Spares mine s _, _)
      ⟨''','''    suffices spares : layout.Spares mine s { s with STRUCTS := s.STRUCTS.set! address ⟨kept.TYPE, fields⟩ } by
      refine ⟨⟨h.functions, h.since.step spares, h.there, ?_, h.apart, h.arrays, h.arrays_apart⟩, spares⟩
      intro entry member
      obtain ⟨place, kept', a, b, c⟩ := h.placed entry member
      by_cases same : address = entry.1
      · subst same; cases there.symm.trans b; exact ⟨place, ⟨kept.TYPE, fields⟩, a, by simp [inside], c⟩
      · exact ⟨place, kept', a, (apart _ same).trans b, c⟩
    refine ⟨''')
r('''    · intro entry member
      obtain ⟨place, kept', a, b, c⟩ := h.placed entry member
      by_cases same : address = entry.1
      · subst same; cases there.symm.trans b; exact ⟨place, ⟨kept.TYPE, fields⟩, a, by simp [inside], c⟩
      · exact ⟨place, kept', a, (apart _ same).trans b, c⟩
    · intro place kept' is still''','''    · intro place kept' is still''')
r('''    refine (fun spares => ⟨⟨h.functions, h.since.step spares, h.there, h.placed, h.apart, ?_, h.arrays_apart⟩, spares⟩ : ∀ spares : layout.Spares mine s _, _)
      ⟨''','''    suffices spares : layout.Spares mine s { s with ARRAYS := s.ARRAYS.set! array ⟨kept.TYPE, items⟩ } by
      refine ⟨⟨h.functions, h.since.step spares, h.there, h.placed, h.apart, ?_, h.arrays_apart⟩, spares⟩
      intro one member
      obtain ⟨kept', a⟩ := h.arrays one member
      by_cases same : array = one
      · subst same; exact ⟨⟨kept.TYPE, items⟩, by simp [inside]⟩
      · exact ⟨kept', (apart _ same).trans a⟩
    refine ⟨''')
r('''    · intro one member
      obtain ⟨kept', a⟩ := h.arrays one member
      by_cases same : array = one
      · subst same; exact ⟨⟨kept.TYPE, items⟩, by simp [inside]⟩
      · exact ⟨kept', (apart _ same).trans a⟩
    · rintro v t''','''    · rintro v t''')
open('wasm/layout.lean','w').write(t)
