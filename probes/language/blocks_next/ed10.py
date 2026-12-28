p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("  refine making_closes less (by easily)","  refine making_closes less (post := Ending _ _) (by easily)")
open(p,'w').write(t)
