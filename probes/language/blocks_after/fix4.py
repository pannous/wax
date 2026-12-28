p='knot/enlarged.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
sub("    trace_state\n    onward head_is","    onward head_is")
i=t.index("    generalize _ ++ digits = name"); k=t.rindex("turning [",0,i)
t=t[:k]+"turning [↓(texts_joined _ _).calls, "+t[k+9:]
sub("generalize _ ++ digits = name","generalize first_name ++ \"#\" ++ digits = name")
sub("    sorry\nend Language","    trace_state\n    sorry\nend Language")
open(p,'w').write(t)
