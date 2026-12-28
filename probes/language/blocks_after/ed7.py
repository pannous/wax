p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("obtain ⟨other, inside, rfl⟩ := List.mem_map.mp inside\n    exact Fit.placed","obtain ⟨other, from_', rfl⟩ := List.mem_map.mp inside\n    exact Fit.placed")
r("written from_ other inside","written from_ other from_'")
r("""    have := h7.stands.checking.apart
    sorry)""","""    have := h7.stands.checking.apart
    rw [Site.with_owned, List.nodup_append] at this
    exact (List.nodup_cons.mp this.2.1).2)""")
i=t.index("  trace_state\n  sorry\nend")
t=t[:i]+'''  have cases_known : ∀ one ∈ adds, ∀ id ∈ one.cases, ∃ type, typedBy types7 id = some type := fun one among id inside => by
    obtain ⟨place, at_⟩ := List.mem_iff_getElem?.mp among
    obtain ⟨_, _, -, ⟨-, -, _, -, -, chain⟩, later⟩ := (stood.each StoodIn.grows).2 place one at_
    obtain ⟨place', at_'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨-, type, -, known⟩ := (Supposes.known chain).2 place' id at_'
    exact ⟨type, later known⟩
  have gathered : Gathered world types7 s (sharing_from block levels anywhere news adds) (plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)) counts anywhere found ((s.closes R T p).seen objects7) fields7 := by
    refine ⟨⟨f, facts, i, g, h, by rw [fields_same]; rfl, to_end f_there (by nofun), i_is, counted.seen to_end, any_is, g_is, h_is, fielded.seen to_end fun _ _ is => is.seen to_end, recursed.seen to_end fun _ _ is => is.seen to_end fun _ _ is => is.seen to_end⟩, by rw [fields_same]; rfl,
      ⟨b, by rw [fields_same]; rfl, writes4.seen (Sees.then (Sees.then from4 since7.sees) to_closes)⟩, ⟨.object t, by rw [fields_same]; rfl, standing3.seen (Sees.then (Sees.then from3 since7.sees) to_closes)⟩, ⟨.object C, by rw [fields_same]; rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · sorry
    · sorry
    · exact fun type among => since7.fits (given_fits6 type among)
    · intro type among
      obtain ⟨written, from_, rfl⟩ := List.mem_map.mp among
      exact (headers_fit written from_).anywhere _
    · intro cases among case inside
      rcases List.mem_append.mp among with among | among
      · obtain ⟨family, from_, rfl⟩ := List.mem_map.mp among
        obtain ⟨other, from_', rfl⟩ := List.mem_map.mp inside
        exact (standing_fit family from_ other from_').anywhere _
      · obtain ⟨one, from_, rfl⟩ := List.mem_map.mp among
        obtain ⟨id, from_', rfl⟩ := List.mem_map.mp inside
        exact cases_known one from_ id from_'
    · exact fun type among case inside => since7.fits (stood_fits type among case inside)
  refine making_closes less (by easily) (first := first.turned (plain.given · ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free))) shares.symm h7' knows7 (by simp [WrittenBlock.stood, WrittenBlock.turned, first_is]) (by rw [fields_same]; rfl) gathered
    fun locals8 types8 objects8 fields8 parameters motives made D8 since8 h8 others8 bound shares8 cases8 D_is8 made_held _ _ _ => ?_
  trace_state
  sorry
end Language.Kernel
'''
open(p,'w').write(t)
