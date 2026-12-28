def edit(f,l):
    s=open(f).read()
    for a,b in l:
        assert s.count(a)==1,(a[:80],s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
edit('rows.lean',[("  simp [is]\n\n/-- The machine's result","  rw [← decide_not]; exact decide_eq_decide.mpr is\n\n/-- The machine's result")])
edit('sound.lean',[
("| unsaid is => exact .inl ⟨_, called.stops (by simp), rfl, .unsaid is⟩\n\n","| unsaid there => exact .inl ⟨_, called.stops (by simp), rfl, .unsaid there⟩\n\n"),
])
