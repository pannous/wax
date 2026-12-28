p='knot/container_turned.lean'
s=open(p).read()
body=open('knot/projecting.lean').read().split('theorem block_case_at',1)[1].split('rests_on',1)[0]
b=body[body.index('  refine Calls.plainly'):].rstrip()+'\n'
b=b.replace('''  onward own _
  rintro _ _ ⟨rfl, rfl⟩
''','''  onward own _
  rintro _ _ ⟨rfl, own_place, rfl, placed⟩
  obtain ⟨place, family, rfl, at_, is, first⟩ : ∃ (place : Nat) (family : Family), own_place = place + 1 ∧ block.families[place]? = some family ∧ family.id = id ∧ ∀ before < place, ∀ other, block.families[before]? = some other → other.id ≠ id := by
    rcases placed with ⟨rfl, none_of⟩ | ⟨place, family, rfl, -, at_, is, first⟩
    · obtain ⟨family, inside, is⟩ := among_
      obtain ⟨index, at_⟩ := List.getElem?_of_mem inside
      exact absurd is (none_of real index family at_)
    · exact ⟨place, family, rfl, at_, is, first⟩
''')
b=b.replace('''  obtain ⟨other, at', rfl⟩ := each4 _ _ (item_at (by omega))
''','''  obtain ⟨case, case_at, rfl⟩ := each4 _ _ (item_at (by omega))
''')
b=b.replace("omega] at at'\n  cases case_at.symm.trans at'\n  straight [part_is (hide_sees there","omega] at case_at\n  straight [part_is (hide_sees there",1)
i=s.index('  sorry'); s=s[:i]+b+s[i+8:]
s=s.replace('(id := id) (x := x)','(id := id) (x := x)').replace(':= id says\n',':= _root_.id says\n').replace('.int (place + 1)] state (Comes','.int (at_case + 1)] state (Comes').replace('{place : Nat} {levels','{at_case : Nat} {levels').replace('family.cases[place]? = some case ∧ Held objects','family.cases[at_case]? = some case ∧ Held objects')
open(p,'w').write(s)
