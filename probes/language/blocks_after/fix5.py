p='knot/enlarged.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
sub("(by nofun)) (by rfl)]","(by nofun)) (by simp [replaced])]")
sub("hide_sees (sees3 (since0.sees listed (by nofun)) (by nofun)) (by nofun)","hide_sees ((since1.then (since2.then since3)).sees listed (by nofun)) (by nofun)")
open(p,'w').write(t)
