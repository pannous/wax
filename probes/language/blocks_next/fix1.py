p='knot/grounds.lean'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
r("""    refine .checker (sees there (by nofun)) (by rw [environment, same]) levels ?_ hypotheses among'
    obtain ⟨list, is, there⟩ := names; exact ⟨list, is, sees there (by nofun)⟩""","""    obtain ⟨list, is, listed⟩ := names
    exact .checker (sees there (by nofun)) (by rw [environment, same]) levels ⟨list, is, sees listed (by nofun)⟩ hypotheses among'""")
r("absurd (h.enrolled.inside p _ (Roll.with_places other _ ▸ is)) (by simp)","absurd (h.enrolled.inside p objects.length (by rw [Roll.with_places other]; exact is)) (by simp)")
r("fun is => h.apart _ (.head _) p other (is ▸ among))","fun is => h.apart (address, object) (.head _) p other (by show address ∈ _; rw [is]; exact among))")
open(p,'w').write(s)
