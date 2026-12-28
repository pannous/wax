p='wasm/loaded.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:80],t.count(a)); t=t.replace(a,b)
r('obtain ⟨_, h⟩ := call_reference (under := pushed [_]) at_address h','obtain ⟨_, h⟩ := call_reference at_address h')
r('    simp only [List.map_cons, List.lookup_cons]\n    split <;> simp_all\n','''    obtain ⟨k, one⟩ := first
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact ih
''')
r('''    rcases List.mem_cons.mp one with rfl | one <;> rcases List.mem_cons.mp two with rfl | two
''','''    rcases List.mem_cons.mp one with rfl | inside <;> rcases List.mem_cons.mp two with rfl | inside'
''')
r('⟨b, two, there⟩ rfl','⟨b, inside\', there⟩ rfl'); r('⟨a, one, here⟩ rfl','⟨a, inside, here⟩ rfl'); r('ih rest a one b two','ih rest a inside b inside\'')
r('half.shared.flatMap fun (_, one) => address m one.held :: (one.filled.map (address m)).toList).Nodup','half.shared.flatMap fun one => address m one.2.held :: (one.2.filled.map (address m)).toList).Nodup')
r('''    simp only [Places.globals, List.map_append, List.map_flatMap] at apart
    convert apart using 4 <;> first | rfl | (rename_i one; rcases one with ⟨_, _, _ | _, _⟩ <;> rfl)
''','''    simpa [Places.globals, List.map_append, List.map_flatMap, Option.toList_map] using apart
''')
open(p,'w').write(t)
