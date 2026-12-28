import re
p='knot/derived.lean'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r('''if ints.contains name then return''','''do
    if ints.contains name then return''')
r('''    else if tests.contains name then return mkApp2''','''    if tests.contains name then return mkApp2''')
r('''    else return mkApp3 (mkConst ``Prim.stuck)''','''    return mkApp3 (mkConst ``Prim.stuck)''')
r('''if n < 0 then throwError "{n} is below nothing"
''','''
    if n < 0 then throwError "{n} is below nothing"
''')
r("realizeGlobalConstNoOverload door)" if "(realizeGlobalConstNoOverload door)" in s else "fun door => realizeGlobalConstNoOverload door","fun door => realizeGlobalConstNoOverload door.raw")
r("realizeGlobalConstNoOverload ground)","realizeGlobalConstNoOverload ground.raw)")
open(p,'w').write(s)
for p in ['knot/doors.lean','knot/environment_doors.lean','knot/checker_doors.lean','trial.py']:
    s=open(p).read(); s,n=re.subn(r'(?<![.\w])Kind\b(?=\)|\})','Typing.Kind',s); print(p,n); open(p,'w').write(s)
