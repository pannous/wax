import re
p='wasm/layout.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)>=1 and (n is None or t.count(a)==n),(a[:80],t.count(a)); t=t.replace(a,b)
r('  closures : List (String × Closure)\n','')
r('  separate {object','  /-- The types whose structs nobody writes: those of cases, functions as values and boxes. -/\n  frozen : List typeidx\n  separate {object')
r('other ∈ frozenOf cases closing closures boxes','other ∈ frozen')
r('def frozen : List typeidx := frozenOf layout.cases layout.closing layout.closures layout.boxes\n','')
r('/-- The globals that are one half\'s own. -/\nstructure Side where\n','''/-- What is one half's own: its globals, and which functions it has as values. -/
structure Layout.Side (layout : Layout) where
  closures : List (String × Closure)
  known : ∀ place ∈ frozenOf layout.cases layout.closing closures layout.boxes, place ∈ layout.frozen
''')
r('def Side.has (side : Side)','def Layout.Side.has {layout : Layout} (side : layout.Side)')
r('def Side.Kept (mine : Side)','def Layout.Side.Kept {layout : Layout} (mine : layout.Side)')
t=t.replace('_root_.Language.Wasm.Side.Kept','Side.Kept')
r('{mine other : Side}','{mine other : layout.Side}')
t=t.replace('(mine other : Side)','(mine other : layout.Side)').replace('(mine : Side)','(mine : layout.Side)')
r(':= Own layout.frozen',':= Own (frozenOf layout.cases layout.closing mine.closures layout.boxes)')
r('closures := layout.closures','closures := mine.closures')
r('separate := layout.separate','separate held typed member := layout.separate held typed (mine.known _ member)')
r('(frozen_kept is typed)','(frozen_kept (Side.known _ _ is) typed)',None)
r('(layout : Layout) (mine other : layout.Side)','(layout : Layout) (mine other : layout.Side)',None) if '(layout : Layout) (mine other' in t else None
open(p,'w').write(t)
p='wasm/runtime.lean'; t=open(p).read()
r('{mine other : Side}','{mine other : layout.Side}'); r('(layout : Layout) (mine other : Side)','(layout : Layout) (mine other : layout.Side)')
r('(frozen_kept is typed)','(frozen_kept (mine.known _ is) typed)')
open(p,'w').write(t)
