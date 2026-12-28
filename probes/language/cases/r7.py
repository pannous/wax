import re
def edit(p,pairs):
    t=open(p).read()
    for a,b in pairs:
        assert a in t,(p,a[:70]); t=t.replace(a,b)
    open(p,'w').write(t)
edit('wasm/forms.lean',[('''/-- Whether a machine that keeps these ints past a word has a place for what an operation gives. -/
def keeps (kept : List Int) : Outcome → Bool
  | .value (.int n) => inWord n || kept.contains n
  | _ => true
''','''/-- The operations bit by bit: of them nothing is said past the machine's own instruction. -/
def bitwise : List String := ["int.and", "int.or", "int.xor", "int.shl", "int.shr"]
/-- Whether a machine that keeps these ints past a word does an operation by its own code and has a place for what it gives. -/
def keeps (kept : List Int) (name : String) (outcome : Outcome) : Bool := !bitwise.contains name && match outcome with
  | .value (.int n) => inWord n || kept.contains n
  | _ => true
'''),('keeps kept (state.operate name values).2)','keeps kept name (state.operate name values).2)'),
('simp [inside, keeps, State.outgrown, row]','simp [inside, keeps, bitwise, State.outgrown, row]')])
edit('wasm/named.lean',[('keeps kept (state.operate name values).2)','keeps kept name (state.operate name values).2)')])
edit('wasm/patterns.lean',[('''/-- What stands at these places does what is asked of it. -/
structure Heap.Serves (heap : Heap functions) (m : moduleinst) (places : Places) (room : Language.Forms.Room) : Prop where
  slow : ∀ ints, room = .machine ints → ∀ row, heap.Slow''','''/-- What the module's start puts at its places is there from then on: its texts, its cases of written parts, the bytes of its texts, and
    where its functions are kept. -/
structure Heap.Finds (heap : Heap functions) (m : moduleinst) (places : Places) : Prop where
@FINDS@
/-- What stands at these places does what is asked of it. -/
structure Heap.Serves (heap : Heap functions) (m : moduleinst) (places : Places) (room : Language.Forms.Room) : Prop extends heap.Finds m places where
  slow : ∀ ints, room = .machine ints → ∀ row : Row, row.bitwise = false → heap.Slow''')])
t=open('wasm/patterns.lean').read()
i=t.index('structure Heap.Serves'); j=t.index('/-- A global gives what it holds'); b=t[i:j].split('\n')
moved=[];rest=[];on=False
for l in b:
    if re.match(r'  \w+ :',l): on=l.split()[0] in('texts','built','literals','base','tabled')
    (moved if on and l.strip() else rest).append(l)
t=t[:i]+'\n'.join(rest)+t[j:]
t=t.replace('@FINDS@','\n'.join(moved)+'\n')
open('wasm/patterns.lean','w').write(t)
edit('wasm/rows.lean',[('def test (row : Row)','''/-- A row bit by bit. -/
def bitwise (row : Row) : Bool := Language.Forms.bitwise.contains row.name
def test (row : Row)''')])
edit('wasm/sound.lean',[('''    refine fits.2.imp id fun kept => ⟨ints, carries.serves.slow ints is row, fun n gives => ?_⟩
    simpa [gives, Language.Forms.keeps] using kept''','''    refine fits.2.imp id fun kept => ?_
    simp only [Language.Forms.keeps, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at kept
    exact ⟨ints, carries.serves.slow ints is row kept.1, fun n gives => by simpa [gives] using kept.2⟩''')])
