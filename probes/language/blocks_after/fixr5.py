p='knot/replacing.lean'
t=open(p).read()
def r(a,b):
    global t
    assert t.count(a)==1,a
    t=t.replace(a,b)
r('.map .free ++ rest) := by simp','.map .free ++ rest) := by rw [List.map_map]; rfl')
r('exact ⟨_, _, _, _, _, _, rfl, now1, .same _,','exact ⟨_, _, _, ⟨_, now1⟩, _, .same _,')
i=t.index("    · rintro value _ ⟨types'",t.index('ending now7.makes')); j=t.index('    · refine Fit.applied',i); k=t.index('rests_on replaced_goes')
t=t[:i]+t[j:k]+t[i:j]+t[k:]
r('Fit.applied (fun value among => ?_) (by exact now7.undone.stood.typed_added among_)','Fit.applied (by exact now7.undone.stood.typed_added among_) (fun value among => ?_)')
open(p,'w').write(t)
