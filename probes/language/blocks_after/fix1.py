p='knot/enclosing.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
sub('exact ⟨types1, _, rfl, since2, h2, told.next','exact ⟨types1, since2, h2, told.next')
sub('  exact fun _ _ is => is\nrests_on closed_over','  rintro value _ ⟨types2, objects2, rfl, since2, h2, made⟩\n  exact ⟨types2, objects2, rfl, since2, h2, made⟩\nrests_on closed_over')
open(p,'w').write(t)
