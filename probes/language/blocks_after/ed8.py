p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("  have to2 : Sees","  replace sees2 : Sees (hide own (objects ++ more1)) ((s.by []).seen objects2) := sees2\n  replace shares : globals = s.shared := shares\n  replace outside : ∀ address object, own address = true → (objects ++ more1)[address]? = some object → (address, object) ∈ s.outside := outside\n  have to2 : Sees")
r("standing7 keys7 values7 slots7 since7 fields_same h7 knows7 stood adds_long map7 turnings7 rows7 => ?_)\n","standing7 keys7 values7 slots7 since7 fields_same h7 knows7 stood adds_long map7 turnings7 rows7 => ?_)\n  replace since7 : Since world types6 (s.fills C R T p) objects6 types7 objects7 := since7\n  replace knows7 : Knows (.object R) (.object f) (.object s.checker) b (.object t) families_.length ⟨locals7, globals, objects7, world'⟩ := knows7\n")
open(p,'w').write(t)
