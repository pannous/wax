import re
p='knot/replacing.lean'
t=open(p).read()
n=t.count('rintro variable _ ⟨types1, objects1, rfl, since1, h1, id, new, varies, known⟩'); assert n==1
t=t.replace('rintro variable _ ⟨types1, objects1','rintro bound _ ⟨types1, objects1')
assert t.count('rintro variable _ ⟨types3')==1
t=t.replace('rintro variable _ ⟨types3','rintro named _ ⟨types3')
a=t.count('(reads _ (by omega)).next'); b=t.count('(bodies _ (by omega)).next'); print(a,b)
t=t.replace('(reads _ (by omega)).next','Replaces.next (reads depth (by omega))').replace('(bodies _ (by omega)).next','Bodies.next (bodies depth (by omega))')
t=t.replace('refine (reads _ (by omega) (state :=','refine (reads depth (by omega) (state :=')
open(p,'w').write(t)
