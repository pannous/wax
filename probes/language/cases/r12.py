import re
p='wasm/patterns.lean'; t=open(p).read()
i=t.index('/-- What stands at these places does what is asked of it. -/'); j=t.index('/-- A global gives what it holds'); b=t[i:j].split('\n')
named=('kept','shared','unfilled','spelling','cases','classes','lists','closures','closing','boxes')
shaped=('spelled','typed','listed','closed','keeps','kinds','boxed')
parts={'n':[],'s':[],'r':[]};cur='r'
for l in b[2:]:
    if not l.strip(): continue
    m=re.match(r'  (\w+) :',l)
    if m: cur='n' if m[1] in named else 's' if m[1] in shaped else 'r'
    parts[cur].append(l)
new='''/-- The heap is of these places: its constants and variables are the globals there, its types the ones there. -/
structure Heap.Named (heap : Heap functions) (m : moduleinst) (places : Places) : Prop where
%s

/-- The types there are what values of the program stand in. -/
structure Heap.Shaped (heap : Heap functions) (m : moduleinst) (places : Places) : Prop where
%s

/-- What stands at these places does what is asked of it. -/
structure Heap.Serves (heap : Heap functions) (m : moduleinst) (places : Places) (room : Language.Forms.Room) : Prop extends heap.Finds m places, heap.Named m places, heap.Shaped m places where
%s

'''%tuple('\n'.join(parts[k]) for k in 'nsr')
open(p,'w').write(t[:i]+new+t[j:])
p='wasm/layout.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:80],t.count(a)); t=t.replace(a,b)
r("  data : s'.DATAS = s.DATAS\n","  data : s'.DATAS = s.DATAS\n  tags : s'.TAGS = s.TAGS\n")
r("  data : s.DATAS = first.DATAS\n","  data : s.DATAS = first.DATAS\n  tags : s.TAGS = first.TAGS\n")
r("  data := two.data.trans one.data\n","  data := two.data.trans one.data\n  tags := two.tags.trans one.tags\n")
r("  data := spares.data.trans h.data\n","  data := spares.data.trans h.data\n  tags := spares.tags.trans h.tags\n")
r("  data := h.data\n","  data := h.data\n  tags := h.tags\n")
t=t.replace('⟨rfl, rfl, List.prefix','⟨rfl, rfl, rfl, List.prefix')
t=t.replace('the tables, the data,','the tables, the data, the tags,')
open(p,'w').write(t)
