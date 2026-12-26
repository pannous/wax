import re
from edit import edits
edits('standing.lean',("simpa using fun same => is (by rw [same])","by_contra_free"),) if False else None
s=open('standing.lean').read()
s=s.replace("have other : (name == key) = false := by simpa using fun same => is (by rw [same])","have other : (name == key) = false := beq_eq_false_iff_ne.mpr fun same => by simp [same] at is")
open('standing.lean','w').write(s)
edits('patterns.lean',
("  root : typeidx\n","""  /-- The program's functions as values, by their keys: the struct such a value is, the global that says where the table starts, what stands in
      the table from there on, and what each kind of function takes and gives with the type it is called by. -/
  closures : List (String × Closure)
  closing : Option typeidx
  base : Option globalidx
  table : List funcidx
  kinds : List (String × Kind)
  root : typeidx
"""),
("structure Places where","/-- What functions of one kind take and give, and the type of those the table holds. -/\nstructure Kind where\n  takes : List Ty\n  gives : Ty\n  place : typeidx\nderiving DecidableEq, Repr\n\nstructure Places where"),
("/-- What stands at these places does what is asked of it. -/","""/-- The same for a function's value and for what it keeps. -/
def Heap.Closed (heap : Heap functions) (m : moduleinst) (place : typeidx) (size : Nat) : Prop :=
  ∃ type fields, heap.types place = some type ∧ m.TYPES[place.toNat]? = some type ∧ Deftype_ok {} type ∧ expanddt type = some (.STRUCT fields) ∧ fields.length = size ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held

/-- What stands at these places does what is asked of it. -/"""),
("  refuses : ∀ code, places.refusal","""  closures : places.closures = heap.closures
  closing : places.closing = heap.closing
  closed : ∀ place, heap.closing = some place → heap.Closed m place 2
  keeps : ∀ key made place, heap.closures.lookup key = some made → made.kept = some place → heap.Closed m place made.captured.length
  base : ∀ x, places.base = some x → ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ kept.VALUE = number (.I32 heap.base)
  tabled : ∀ (place : Nat) (x : funcidx), places.table[place]? = some x → ∀ s : Memory, heap.ready s → ∃ at_table table address, m.TABLES[0]? = some at_table ∧ s.TABLES[at_table]? = some table ∧
    m.FUNCS[x.toNat]? = some address ∧ table.REFS[(heap.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
  kinds : ∀ name kind, places.kinds.lookup name = some kind → ∃ type, m.TYPES[kind.place.toNat]? = some type ∧ Deftype_ok {} type
  refuses : ∀ code, places.refusal"""),
)
s=open('patterns.lean').read()
s=s.replace("Good heap size","Good heap pins size").replace("Opened heap size","Opened heap pins size").replace("def Opened (heap : Heap functions) (size","def Opened (heap : Heap functions) (pins : Pins) (size")
open('patterns.lean','w').write(s)
edits('patterns.lean',("/-- What functions of one kind take and give","@@",1),) if False else None
