p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("shares.symm h7' knows7","shares h7' knows7")
r("  replace outside : ∀ address object, own address = true → (objects ++ more1)[address]? = some object → (address, object) ∈ s.outside := outside\n","  replace outside : ∀ address object, own address = true → objects[address]? = some object → (address, object) ∈ s.outside := fun address object mine at_ => outside address object mine (kept more1 at_)\n")
i=t.index("  trace_state\n  sorry\nend")
t=t[:i]+'''  have to8 : Sees (hide own objects) ((s.closes R T p).seen objects8) := Sees.then to_end since8.sees
  have to8' : Sees ((s.fills C R T p).seen objects7) ((s.closes R T p).seen objects8) := Sees.then to_closes since8.sees
  have levels_there : Items ((s.closes R T p).seen objects8) ((recursor_levels anywhere names).map .text) lv := by
    obtain ⟨list, rfl, listed⟩ := levelled
    exact ⟨list, rfl, Sees.then (Sees.then (Sees.then (Sees.then sees2 since3.sees) from3) since7.sees) to8' listed (by nofun)⟩
  exact ⟨types8, s, { sharing_from block levels anywhere news adds with parameters, motives }, news, adds, made, R, T, p, fields8, keys7, values7, slots7, objects8, rfl, rfl,
    { shared := shares, outside := outside, stands := h8, sees := to8, count := ⟨by omega, adds_long⟩,
      bound := ⟨types3, types6, types7, types7, by simpa [families_long] using supposed, fun is => later6 (since4.extends is), by simpa [families_long] using stood, fun is => is, bound⟩
      is := rfl, shares := shares8, shares_cases := cases8, cases := ⟨D8, D_is8, made_held⟩, names := ⟨lv, by rw [others8 _ (by simp), fields_same]; rfl, levels_there⟩
      containers := ⟨by rw [others8 _ (by simp), fields_same]; rfl, map7.beside (held := [(R, .record "Making" fields7)]) (held' := [(R, .record "Making" fields8)]) h7' h8, turnings7.seen to8'⟩
      ids := ⟨I, by rw [others8 _ (by simp), fields_same]; rfl⟩ }⟩
rests_on making_goes
end Language.Kernel
'''
open(p,'w').write(t)
