t=open('wasm/runtime.lean').read()
def r(a,b):
    global t
    assert a in t,a[:80]; t=t.replace(a,b)
r('(held_alike rfl held)','(held_alike (one := runtime) rfl held)')
r('''  · rw [is] at same_out; cases same_out
    sorry
''','''  · rw [is] at same_out; cases same_out
    obtain ⟨torder, tkept, spares⟩ := later.1
    have objects : state'.objects = last.objects := (congrArg State.objects same).symm
    have globals : state'.globals = last.globals := (congrArg State.globals same).symm
    have numbering' : Kernel.Numbering state' (s.ints ++ more) := numbering'.grown ⟨[], by simp [objects]⟩ (by exact globals)
    let t' : Memory := { t with ints := s.ints ++ more }
    have order' : layout.InOrder other mine functions first t' := let ⟨a, b, c, d, e, f, g, h, i⟩ := torder; ⟨a, b, c, d, e, f, g, h, i⟩
    have ready'' : (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))).ready t' :=
      ⟨order', tkept.later (fun _ _ => rfl) (fun _ _ holds => holds) fun _ _ is => is, trivial⟩
    have quiet : (layout.heap (runtime (mine := mine) (other := other) (functions := functions) (first := first))).Quiet t t' :=
      ⟨⟨ready'', fun _ _ h => h, fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => h⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    have numbers : ∀ word n, (machine (layout := layout) (functions := functions) (first := first) kept apart).holds s word n → (machine (layout := layout) (functions := functions) (first := first) kept apart).holds t'.turned word n :=
      fun word n holds => holds.imp id fun ⟨place, at_, there⟩ => ⟨place, at_, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1).trans there⟩
    have texts : ∀ v x, s.spells v x → t'.turned.spells v x := fun v x is => (spares.texts v x is.turned).turned
    have globals' : ∀ address, mine.has address → t'.turned.GLOBALS[address]? = s.GLOBALS[address]? := fun address own => spares.globals address (apart address own)
    have all : ∀ n ∈ s.ints ++ more, n ∈ kept := fun n member => by
      rcases List.mem_append.mp member with old | added
      · exact inside n old
      · obtain ⟨_, _, _, _, _, keeping, _⟩ := numbering'
        obtain ⟨place, there⟩ := List.getElem?_of_mem member
        obtain ⟨_, _, past, _⟩ := keeping.each _ _ there
        exact (new n added).resolve_left (by rw [past]; simp)
    refine ⟨t'.turned, vs, _, ⟨⟨⟨order'.turned, keeps.later globals' numbers texts, state', ready'', (held_alike (two := runtime) rfl held').quiet quiet, numbering', all⟩, numbers, texts,
      fun address kept there ⟨place, is, typed⟩ => spares.frozen address kept there (frozen_kept is typed), fun place entry there => (congrArg (·[place]?) spares.others).trans there⟩,
      spares.others, spares.otherArrays, spares.objects, spares.items, fun entry member address there => globals' address (.inr ⟨entry, member, there⟩)⟩, right, (stands_alike (two := runtime) rfl stands).later quiet.later, h⟩
''')
open('wasm/runtime.lean','w').write(t)
