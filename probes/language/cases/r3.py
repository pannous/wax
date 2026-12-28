t=open('wasm/layout.lean').read()
def r(a,b,c=None):
    global t
    assert a in t,a[:90]; t=t.replace(a,b) if c is None else t.replace(a,b,c)
r('{first : store}','{first : Memory}')
i=t.index('/-- A store since the module'); j=t.index('/-- What the one half did left')
k=t.index('variable {layout : Layout} {mine other')
spares='''/-- What the one half did only added to its own objects and left everything of the other's as it was. -/
structure Spares (mine : Side) (s s' : Memory) : Prop where
  tables : s'.TABLES = s.TABLES
  data : s'.DATAS = s.DATAS
  placed : s.placed <+: s'.placed
  others : s'.others = s.others
  otherArrays : s'.otherArrays = s.otherArrays
  ints : s'.ints = s.ints
  objects : ∀ entry ∈ s.others, s'.STRUCTS[entry.1]? = s.STRUCTS[entry.1]?
  items : ∀ array ∈ s.otherArrays, s'.ARRAYS[array]? = s.ARRAYS[array]?
  globals : ∀ address, ¬ mine.has address → s'.GLOBALS[address]? = s.GLOBALS[address]?
  frozen : ∀ (address : structaddr) (kept : structinst), s.STRUCTS[address]? = some kept → ¬ layout.Written kept.TYPE → s'.STRUCTS[address]? = some kept
  texts : ∀ v t, s.spells v t → s'.spells v t

'''
order='''/-- What stays from the module's start on, whichever half runs: the tables, the data, the globals of neither half, each text, each struct nobody
    writes, and the place of each object and of each int kept. -/
structure Since (mine other : Side) (first s : Memory) : Prop where
  tables : s.TABLES = first.TABLES
  data : s.DATAS = first.DATAS
  globals : ∀ address, ¬ mine.has address → ¬ other.has address → s.GLOBALS[address]? = first.GLOBALS[address]?
  texts : ∀ v t, first.spells v t → s.spells v t
  frozen : ∀ (address : structaddr) (kept : structinst), first.STRUCTS[address]? = some kept → ¬ layout.Written kept.TYPE → s.STRUCTS[address]? = some kept
  placed : first.placed <+: s.placed
  others : first.others <+: s.others
  ints : first.ints <+: s.ints

/-- A store in order: each object is a struct of its type and each list's array is there, all of them apart, and since the start nothing of
    the module's own has changed. -/
structure InOrder (mine other : Side) (functions : Array funcinst) (first s : Memory) : Prop where
  functions : s.FUNCS = functions
  since : layout.Since mine other first s
  there : ∀ address, mine.has address ∨ other.has address → ∃ kept, s.GLOBALS[address]? = some kept
  placed : ∀ entry ∈ s.placed ++ s.others, ∃ place kept, layout.holder entry.2 = some place ∧ s.STRUCTS[entry.1]? = some kept ∧ layout.types place = some kept.TYPE
  apart : ((s.placed ++ s.others).map (·.1)).Nodup
  arrays : ∀ array ∈ s.arrays ++ s.otherArrays, ∃ kept, s.ARRAYS[array]? = some kept
  arrays_apart : ∀ array ∈ s.arrays, array ∉ s.otherArrays

'''
t=t[:i]+spares+order+t[k:]
r('''theorem Spares.same : layout.Spares mine s s := ⟨rfl, rfl, rfl,''','''theorem Spares.same : layout.Spares mine s s := ⟨rfl, rfl, .refl _, rfl, rfl, rfl,''')
r('''  others := two.others.trans one.others
''','''  tables := two.tables.trans one.tables
  data := two.data.trans one.data
  placed := one.placed.trans two.placed
  others := two.others.trans one.others
''')
r('''theorem InOrder.turned (h''','''theorem Since.step (h : layout.Since mine other first s) (spares : layout.Spares mine s s') : layout.Since mine other first s' where
  tables := spares.tables.trans h.tables
  data := spares.data.trans h.data
  globals address one two := (spares.globals address one).trans (h.globals address one two)
  texts v t is := spares.texts v t (h.texts v t is)
  frozen address kept there still := spares.frozen address kept (h.frozen address kept there still) still
  placed := h.placed.trans spares.placed
  others := spares.others ▸ h.others
  ints := spares.ints ▸ h.ints
theorem Since.turned (h : layout.Since mine other first s) : layout.Since other mine first.turned s.turned where
  tables := h.tables
  data := h.data
  globals address one two := h.globals address two one
  texts v t is := (h.texts v t is.turned).turned
  frozen := h.frozen
  placed := h.others
  others := h.placed
  ints := h.ints
theorem InOrder.turned (h''')
r('layout.InOrder other mine functions first s.turned where\n  functions := h.functions\n  tables := h.tables\n  data := h.data\n  globals address one two := h.globals address two one\n','layout.InOrder other mine functions first.turned s.turned where\n  functions := h.functions\n  since := h.since.turned\n')
# grows: spares first
r('''  constructor
  · refine ⟨h.functions, h.tables, h.data, h.globals, h.there, ?_, ?_, ?_, ?_⟩
''','''  rw [and_comm]
  refine (fun spares => ⟨spares, ?_⟩ : ∀ spares : layout.Spares mine s _, _) ?_
  · refine ⟨h.functions, h.since.step spares, h.there, ?_, ?_, ?_, ?_⟩
''')
r('  · refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ _ => rfl, fun _ _ there _ => grown there, ?_⟩','  · refine ⟨rfl, rfl, List.prefix_append .., rfl, rfl, rfl, ?_, ?_, fun _ _ => rfl, fun _ _ there _ => grown there, ?_⟩')
r('''  refine ⟨⟨h.functions, h.tables, h.data, fun place one two => (apart place one).trans (h.globals place one two), ?_, h.placed, h.apart, h.arrays, h.arrays_apart⟩, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, apart, fun _ _ h _ => h, fun _ _ h => h⟩
''','''  have spares : layout.Spares mine s { s with GLOBALS := s.GLOBALS.set! address new } := ⟨rfl, rfl, .refl _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, apart, fun _ _ h _ => h, fun _ _ h => h⟩
  refine ⟨⟨h.functions, h.since.step spares, ?_, h.placed, h.apart, h.arrays, h.arrays_apart⟩, spares⟩
''')
r('''    refine ⟨⟨h.functions, h.tables, h.data, h.globals, h.there, ?_, h.apart, h.arrays, h.arrays_apart⟩, rfl, rfl, rfl, fun entry member => apart _ (h.apart_at own entry member).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
''','''    refine (fun spares => ⟨⟨h.functions, h.since.step spares, h.there, ?_, h.apart, h.arrays, h.arrays_apart⟩, spares⟩ : ∀ spares : layout.Spares mine s _, _)
      ⟨rfl, rfl, .refl _, rfl, rfl, rfl, fun entry member => apart _ (h.apart_at own entry member).symm, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
''')
r('''    refine ⟨⟨h.functions, h.tables, h.data, h.globals, h.there, h.placed, h.apart, ?_, h.arrays_apart⟩, rfl, rfl, rfl, fun _ _ => rfl,''','''    refine (fun spares => ⟨⟨h.functions, h.since.step spares, h.there, h.placed, h.apart, ?_, h.arrays_apart⟩, spares⟩ : ∀ spares : layout.Spares mine s _, _)
      ⟨rfl, rfl, .refl _, rfl, rfl, rfl, fun _ _ => rfl,''')
r('(first : store) where','(first : Memory) where')
open('wasm/layout.lean','w').write(t)
