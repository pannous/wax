p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
W="((s.with [R, T, p.1, p.2.1, p.2.2]).seen (objects4 ++ more5))"
r("have to2 :=","have to2 : Sees (hide own objects) ((s.by []).seen objects2) :=")
r("have to3 :=","have to3 : Sees (hide own objects) ((s.by []).seen objects3) :=")
r("have to4 :=","have to4 : Sees (hide own objects) ((s.by []).seen objects4) :=")
r("have to5 :=","have to5 : Sees (hide own objects) "+W+" :=")
r("have to6 :=","have to6 : Sees (hide own objects) ((s.fills C R T p).seen objects6) :=")
r("have from3 := Sees.then (Sees.then since4.sees sees5) sees6","have from4 : Sees ((s.by []).seen objects4) ((s.fills C R T p).seen objects6) := Sees.then sees5 sees6\n  have from3 : Sees ((s.by []).seen objects3) ((s.fills C R T p).seen objects6) := Sees.then since4.sees from4")
r("(writes4.seen (Sees.then sees5 sees6))","(writes4.seen from4)")
r("have to7 :=","have to7 : Sees (hide own objects) ((s.fills C R T p).seen objects7) :=")
open(p,'w').write(t)
