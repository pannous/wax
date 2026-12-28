p='knot/enlarged.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
sub("item_at (by simp; omega)","item_at (by omega)")
sub("((block.types.length : Int) + ((boxes ++ [x]).length : Int) - 1).toNat = variables.length by simp; omega","((block.types.length : Int) + ((boxes.length : Int) + 1) - 1).toNat = variables.length by omega")
open(p,'w').write(t)
