p='wasm/layout.lean'; t=open(p).read()
a='''        exact Nat.not_le.mpr (within_ array (by simp [old])) (new_lists array new).1'''
assert a in t
t=t.replace(a,'''        exact Nat.not_le.mpr (within_ array (List.mem_append_right _ old)) (new_lists array new).1''')
open(p,'w').write(t)
p='wasm/runtime.lean'; t=open(p).read()
def r(a,b):
    global t
    assert a in t,a[:80]; t=t.replace(a,b)
r('{first : store}','{first : Memory}'); r('(first : store)','(first : Memory)')
r('layout.Numbers other mine functions first','layout.Numbers other mine functions first.turned')
r('InOrder other mine functions first t\' := let ⟨a, b, c, d, e, f, g, h, i⟩ := torder; ⟨a, b, c, d, e, f, g, h, i⟩',
  'InOrder other mine functions first.turned t\' :=\n      { torder with since := { torder.since with ints := order.since.ints.trans (List.prefix_append ..) } }')
open(p,'w').write(t)
