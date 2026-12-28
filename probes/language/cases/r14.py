import re
p='wasm/loaded.lean'; t=open(p).read()
i=t.index('    constant_two := by'); b=t[i:]
b=b.replace("⟨one, member, rfl⟩","⟨one, inside, rfl⟩").replace("⟨two, member', rfl⟩","⟨two, inside', rfl⟩")
b=b.replace('parts.1 one member two member\'','parts.1 one inside two inside\'').replace('parts.2.1 one member two member\'','parts.2.1 one inside two inside\'').replace('parts.1 one member','parts.1 one inside').replace('parts.2.1 one member','parts.2.1 one inside')
b=b.replace('⟨one, member, here⟩','⟨one, inside, here⟩').replace("⟨two, member', by simp⟩","⟨two, inside', by simp⟩")
b=b.replace('''end Layout
end Language.Wasm
''','''
/-- Its places are the ones its heap has. -/
theorem named (layout : Layout) {m : moduleinst} {half : Places} {known apart} {other : layout.Side} {functions : Array funcinst} {first : Memory} (numbers : layout.Numbers (Side.of layout m half known apart) other functions first)
    (there : ∀ x ∈ half.globals, x.toNat < m.GLOBALS.size) (same : half.spelling = layout.spelling ∧ half.cases = layout.cases ∧ half.classes = layout.classes ∧ half.lists = layout.lists ∧ half.closing = layout.closing ∧ half.boxes = layout.boxes) :
    (layout.heap numbers).Named m half := by
  have at_ {x : globalidx} (member : x ∈ half.globals) : m.GLOBALS[x.toNat]? = some (address m x) := by simp [address, there x member]
  have shared {key sharing} (is : half.shared.lookup key = some sharing) : (Side.of layout m half known apart).shared.lookup key = some ⟨address m sharing.held, sharing.filled.map (address m), sharing.type⟩ := by
    show (half.shared.map _).lookup key = _
    rw [lookup_mapped (f := fun one => (⟨address m one.held, one.filled.map (address m), one.type⟩ : Shared)), is]; rfl
  have inside {key sharing} (is : half.shared.lookup key = some sharing) : ∀ x ∈ sharing.held :: sharing.filled.toList, x ∈ half.globals := fun x here =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(key, sharing), lookup_mem is, here⟩)
  exact {
    kept := fun keep member => ⟨_, List.mem_map.mpr ⟨keep, member, rfl⟩, rfl, at_ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨keep, member, by simp⟩)), at_ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨keep, member, by simp⟩))⟩
    shared := fun key sharing is => ⟨_, shared is, rfl, at_ (inside is _ (by simp)), fun x filled => ⟨address m x, by simp [filled], at_ (inside is x (by simp [filled]))⟩⟩
    unfilled := fun key sharing one is there none => by cases (shared is).symm.trans there; simp [none]
    spelling := same.1
    cases := same.2.1
    classes := same.2.2.1
    lists := same.2.2.2.1
    closures := rfl
    closing := same.2.2.2.2.1
    boxes := same.2.2.2.2.2 }

/-- A global of one half's own is at one of its places. -/
theorem Side.of_has {layout : Layout} {m : moduleinst} {half : Places} {known apart} (is : (Side.of layout m half known apart).has a) : a ∈ half.globals.map (address m) := by
  simp only [Places.globals, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
  rcases is with ⟨c, member, is⟩ | ⟨entry, member, is⟩
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
    exact .inl ⟨one, inside, by simpa using is⟩
  · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp member
    exact .inr ⟨one, inside, by simpa [Shared.places, Option.toList_map] using is⟩
rests_on named
end Layout
end Language.Wasm
''')
open(p,'w').write(t[:i]+b)
