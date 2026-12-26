from edit import edits
edits('instructions.lean',("    case struct_get_struct =>","    case ref_null => exact ⟨rfl, rfl, rfl⟩\n    case struct_get_struct =>"))
edits('calls.lean',
("record (name : String) | list (item : Ty) | nothing","record (name : String) | list (item : Ty) | function (kind : String) | nothing"),
("""/-- The struct an object of this type is. -/
def holder (""","""/-- How a module holds a function used as a value: a struct of its place in the table and, where it keeps some of the variables around it,
    a struct of them; `kind` names what it takes and gives. -/
structure Closure where
  kind : String
  slot : Nat
  captured : List (String × Ty)
  kept : Option typeidx
deriving DecidableEq, Repr

/-- The types whose structs nobody writes: those of the cases, of the functions as values and of what these keep. -/
def frozenOf (cases : List (String × Shape)) (closing : Option typeidx) (closures : List (String × Closure)) : List typeidx :=
  cases.map (·.2.place) ++ (closing.toList ++ closures.filterMap (·.2.kept))

/-- The struct an object of this type is. -/
def holder ("""),
("inductive Own (cases : List (String × Shape)) (holder","inductive Own (frozen : List typeidx) (holder"),
("  | case : cases.lookup word = some made → types made.place = some new.TYPE → Own cases","  | frozen : place ∈ frozen → types place = some new.TYPE → Own cases"),
)
s=open('calls.lean').read()
s=s.replace("Own cases holder types constants holds","Own frozen holder types constants holds")
open('calls.lean','w').write(s)
edits('calls.lean',
("""  constants : List Constant
  functions_kept""","""  constants : List Constant
  /-- the functions used as values, by their keys, the struct each such value is, and where the table starts -/
  closures : List (String × Closure)
  closing : Option typeidx
  base : u32
  functions_kept"""),
("  /-- An object is no case's value. -/\n","  /-- An object is no struct that nobody writes. -/\n"),
("{place : typeidx} {word : String} {made : Shape} {type : deftype} : holder classes lists object = some place → types place = some type → cases.lookup word = some made → types made.place ≠ some type",
 "{place other : typeidx} {type : deftype} : holder classes lists object = some place → types place = some type → other ∈ frozenOf cases closing closures → types other ≠ some type"),
("Own cases (holder classes lists)","Own (frozenOf cases closing closures) (holder classes lists)"),
("""/-- A struct of this type is a case's value, which nothing changes. -/
def Heap.fixed (type : deftype) : Prop := ∃ word shape, heap.cases.lookup word = some shape ∧ heap.types shape.place = some type
""","""/-- The types whose structs nobody writes. -/
def Heap.frozen : List typeidx := frozenOf heap.cases heap.closing heap.closures
/-- Nothing changes a struct of this type. -/
def Heap.fixed (type : deftype) : Prop := ∃ place ∈ heap.frozen, heap.types place = some type
theorem looked_up {table : List (String × α)} (h : table.lookup key = some entry) : (key, entry) ∈ table := by
  induction table with
  | nil => simp at h
  | cons first table ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)
theorem Heap.case_frozen {heap : Heap functions} (known : heap.cases.lookup word = some made) : made.place ∈ heap.frozen :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, looked_up known, rfl⟩)
theorem Heap.closing_frozen {heap : Heap functions} (known : heap.closing = some place) : place ∈ heap.frozen :=
  List.mem_append_right _ (List.mem_append_left _ (by simp [known]))
theorem Heap.kept_frozen {heap : Heap functions} (known : heap.closures.lookup key = some made) (kept : made.kept = some place) : place ∈ heap.frozen :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, looked_up known, kept⟩))
"""),
)
edits('standing.lean',
("""theorem lookup_mem {slots : List (String × α)} (h : slots.lookup key = some entry) : (key, entry) ∈ slots := by
  induction slots with
  | nil => simp at h
  | cons first slots ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)
""",""),
("(later.2.2.2.1 _ _ there ⟨_, _, known, typed⟩)","(later.2.2.2.1 _ _ there ⟨_, Heap.case_frozen known, typed⟩)"),
)
