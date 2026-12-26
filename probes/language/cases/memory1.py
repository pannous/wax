import re
def edit(f,l):
    s=open(f).read()
    for a,b in l:
        assert s.count(a)==1,(f,a[:90],s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
def cut(f,a,b,new):
    s=open(f).read(); assert s.count(a)==1,a; i=s.index(a); j=s.index(b,i); open(f,'w').write(s[:i]+new+s[j:])
edit('calls.lean',[
("  ready : store → Prop\n  holds : store → u64","  ready : Memory → Prop\n  holds : Memory → u64"),
("  text : store → val","  text : Memory → val"),
("  /-- A new case's value or a new instance disturbs nothing. -/\n","""  /-- The program's objects are instances of its classes, each at a place of its own. -/
  placed : ready s → ∀ address ∈ s.placed, ∃ kept, s.STRUCTS[address]? = some kept ∧ ∃ word instance_, classes.lookup word = some instance_ ∧ types instance_.place = some kept.TYPE
  placed_apart : ready s → s.placed.Nodup
  /-- A new case's value or a new instance disturbs nothing; the instance is one more object. -/
"""),
("ready s → ∀ added word shape, (cases.lookup word = some shape ∨ ∃ fields, classes.lookup word = some ⟨shape, fields⟩) →","ready s → ∀ added word shape places, (cases.lookup word = some shape ∧ places = [] ∨ (∃ fields, classes.lookup word = some ⟨shape, fields⟩) ∧ places = [s.STRUCTS.size]) →"),
("let grown := { s with STRUCTS := s.STRUCTS ++ #[added] }","let grown := { s with STRUCTS := s.STRUCTS ++ #[added], placed := s.placed ++ places }"),
("ready s → s.STRUCTS[address]? = some kept → classes","ready s → address ∈ s.placed → s.STRUCTS[address]? = some kept → classes"),
("def Heap.raised (s : store)","def Heap.raised (s : Memory)"),
("def Heap.Later (before after : store)","def Heap.Later (before after : Memory)"),
("(heap.objects before)[place]? = some address → (heap.objects after)[place]?","before.placed[place]? = some address → after.placed[place]?"),
("structure Heap.Quiet (before after : store)","structure Heap.Quiet (before after : Memory)"),
("  objects : heap.objects after = heap.objects before","  objects : after.placed = before.placed"),
("address ∈ heap.objects before → after","address ∈ before.placed → after"),
("abbrev Right := store →","abbrev Right := Memory →"),
("theorem guarded {heap : Heap functions} {s : store}","theorem guarded {heap : Heap functions} {s : Memory}"),
])
s=open('calls.lean').read()
i=s.index("structure Heap ("); k=s.rindex("\n\n",0,i)
s=s[:k]+"""

/-- A store and where in it the program's objects are, in the order they were made; the runtime may have made structs of
    the same types for itself. -/
structure Memory extends store where
  placed : List structaddr
instance : Coe Memory store := ⟨Memory.tostore⟩
"""+s[k:]
i=s.index("open Classical in\nnoncomputable def Heap.counts"); j=s.index("/-- An exception of this store carries")
s=s[:i]+s[j:]
s=s.replace("∀ {d s own","∀ {d} {s : Memory} {own").replace("∃ s' v, heap.Quiet","∃ (s' : Memory) (v : val), heap.Quiet").replace("∃ s' exception, heap","∃ (s' : Memory) (exception : exnaddr), heap").replace("∃ s', heap","∃ s' : Memory, heap").replace("(tagged : ∀ s locals","(tagged : ∀ (s : Memory) locals")
open('calls.lean','w').write(s)
for f in ('patterns','standing','compiled','sound','records'):
    s=open(f+'.lean').read()
    s=re.sub(r"(\{|\()s : store(\}|\))",r"\1s : Memory\2",s).replace("(s1 : store)","(s1 : Memory)").replace("∃ s', heap","∃ s' : Memory, heap")
    s=s.replace("(heap.objects s)","s.placed").replace("(objects : List Language.Forms.Object) (s : store)","(objects : List Language.Forms.Object) (s : Memory)")
    s=s.replace("] } : store).STRUCTS","] } : Memory).STRUCTS")
    open(f+'.lean','w').write(s)
