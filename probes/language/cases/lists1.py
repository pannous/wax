exec(open('../memory1.py').read().split("edit('calls.lean'")[0])
edit('calls.lean',[
("| enum (name : String) | record (name : String) |","| enum (name : String) | record (name : String) | list (item : Ty) |"),
("""  placed : List structaddr
instance : Coe Memory store := ⟨Memory.tostore⟩
""","""  /-- each object's struct and type -/
  placed : List (structaddr × Ty)
  /-- the arrays its lists keep their items in -/
  arrays : List arrayaddr
instance : Coe Memory store := ⟨Memory.tostore⟩

/-- How a module holds the lists of one type: a struct of the count, the items' array, where the items start in it and how
    far other lists share it; and the array's type. -/
structure Listing where
  place : typeidx
  items : typeidx
deriving DecidableEq, Repr
/-- The struct an object of this type is. -/
def holder (classes : List (String × Class)) (lists : List (Ty × Listing)) : Ty → Option typeidx
  | .record word => (classes.lookup word).map (·.place)
  | .list item => (lists.lookup item).map (·.place)
  | _ => none

/-- A step the program's own code takes in its memory: it adds something of its own or writes in what is its own. -/
inductive Own (cases : List (String × Shape)) (holds : Ty → Option typeidx) (types : typeidx → Option deftype) (s : Memory) : Memory → Prop where
  | thrown added : Own cases holds types s { s with EXNS := s.EXNS ++ added }
  | case : cases.lookup word = some made → types made.place = some new.TYPE → Own cases holds types s { s with STRUCTS := s.STRUCTS ++ #[new] }
  | object : holds type = some place → types place = some new.TYPE →
      Own cases holds types s { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [(s.STRUCTS.size, type)] }
  | array new : Own cases holds types s { s with ARRAYS := s.ARRAYS ++ #[new], arrays := s.arrays ++ [s.ARRAYS.size] }
  | field fields : (address, type) ∈ s.placed → s.STRUCTS[address]? = some kept → Own cases holds types s { s with STRUCTS := s.STRUCTS.set! address ⟨kept.TYPE, fields⟩ }
  | item items : array ∈ s.arrays → s.ARRAYS[array]? = some kept → Own cases holds types s { s with ARRAYS := s.ARRAYS.set! array ⟨kept.TYPE, items⟩ }
"""),
("  classes : List (String × Class)\n  types :","  classes : List (String × Class)\n  lists : List (Ty × Listing)\n  types :"),
])
cut('calls.lean',"  /-- An instance of a class is no case's value. -/","variable {functions : Array funcinst} (heap","""  /-- An object is no case's value. -/
  separate {object : Ty} {place : typeidx} {word : String} {made : Shape} {type : deftype} : holder classes lists object = some place → types place = some type → cases.lookup word = some made → types made.place ≠ some type
  /-- The program's objects are where it knows them, each at a place of its own, and so are its arrays. -/
  placed : ready s → ∀ entry ∈ s.placed, ∃ place kept, holder classes lists entry.2 = some place ∧ s.STRUCTS[entry.1]? = some kept ∧ types place = some kept.TYPE
  placed_apart : ready s → (s.placed.map (·.1)).Nodup
  arrays_there : ready s → ∀ array ∈ s.arrays, ∃ kept, s.ARRAYS[array]? = some kept
  /-- What the program does with its own disturbs nothing else. -/
  own : ready s → Own cases (holder classes lists) types s s' → ready s' ∧ (∀ word n, holds s word n → holds s' word n) ∧ ∀ v t, text s v t → text s' v t

""")
cut('calls.lean',"/-- A struct of this type is an instance of a class. -/","/-- An exception of this store carries","")
edit('calls.lean',[
("before.placed[place]? = some address → after.placed[place]? = some address ∧ kind after address = kind before address","before.placed[place]? = some entry → after.placed[place]? = some entry"),
("∀ (place : Nat) (address : structaddr), before","∀ (place : Nat) (entry : structaddr × Ty), before"),
("  kept : ∀ address : structaddr, address ∈ before.placed → after.STRUCTS[address]? = before.STRUCTS[address]?","  arrays : after.arrays = before.arrays\n  kept : ∀ entry ∈ before.placed, after.STRUCTS[entry.1]? = before.STRUCTS[entry.1]?\n  items : ∀ array ∈ before.arrays, after.ARRAYS[array]? = before.ARRAYS[array]?"),
("    fun place address there => let one := first.2.2.2.2 place address there; let two := next.2.2.2.2 place address one.1; ⟨two.1, two.2.trans one.2⟩⟩","    fun place entry there => next.2.2.2.2 place entry (first.2.2.2.2 place entry there)⟩"),
("fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => ⟨h, rfl⟩⟩\n","fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => h⟩\n"),
("next.objects.trans first.objects, fun address member => (next.kept address (first.objects ▸ member)).trans (first.kept address member)⟩","next.objects.trans first.objects, next.arrays.trans first.arrays,\n    fun entry member => (next.kept entry (first.objects ▸ member)).trans (first.kept entry member), fun array member => (next.items array (first.arrays ▸ member)).trans (first.items array member)⟩"),
("⟨.same ready, rfl, fun _ _ => rfl⟩","⟨.same ready, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩"),
("heap.apart ready #[","heap.own ready (.thrown #["),("⟨tag_place, #[v, v]⟩]\n","⟨tag_place, #[v, v]⟩])\n"),
("fun _ _ h _ => h, fun _ _ h => ⟨h, rfl⟩⟩, rfl, fun _ _ => rfl⟩","fun _ _ h _ => h, fun _ _ h => h⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩"),
])
