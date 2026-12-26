import re,glob
from edit import edits
s=open('calls.lean').read()
s=s.replace("theorem looked_up {table : List (String × α)}","theorem lookup_mem {κ : Type} [BEq κ] [LawfulBEq κ] {key : κ} {table : List (κ × α)}").replace("looked_up","lookup_mem")
open('calls.lean','w').write(s)
edits('standing.lean',
("abbrev Slots := List (String × localidx × Ty)","""abbrev Slots := List (Key × localidx × Ty)"""),
("(place : localidx) (key : String) : Prop := ∀ entry","(place : localidx) (key : Key) : Prop := ∀ entry"),
("def Slots.takes (slots : Slots) (key : String)","def Slots.takes (slots : Slots) (key : Key)"),
("structure Good (heap : Heap functions) (size","structure Good (heap : Heap functions) (pins : Pins) (size"),
("→ ∃ value v, state.locals.lookup key = some value ∧","→ ∃ value v, pins.known state key = some value ∧",2),
("""  | list : s.placed[place]? = some (address, .list item) → Stands heap s (.list item) (.object place) [.ref (.REF_STRUCT_ADDR address)]
""","""  | list : s.placed[place]? = some (address, .list item) → Stands heap s (.list item) (.object place) [.ref (.REF_STRUCT_ADDR address)]
  /-- a function that keeps nothing: its place in the table; what stands beside it nobody reads -/
  | plain {made : Closure} : heap.closures.lookup key = some made → made.kept = none → heap.closing = some place → heap.types place = some type →
      s.STRUCTS[address]? = some ⟨type, #[.val (number (.I32 (heap.base + UInt32.ofNat made.slot))), beside]⟩ → Stands heap s (.function made.kind) (.function key []) [.ref (.REF_STRUCT_ADDR address)]
  /-- a function and the struct of the variables it keeps -/
  | closure {made : Closure} {held : List (String × Value)} {vs : List val} : heap.closures.lookup key = some made → made.kept = some inner_place → heap.closing = some place → heap.types place = some type →
      heap.types inner_place = some inner_type → s.STRUCTS[address]? = some ⟨type, #[.val (number (.I32 (heap.base + UInt32.ofNat made.slot))), .val (.ref (.REF_STRUCT_ADDR inner))]⟩ →
      s.STRUCTS[inner]? = some ⟨inner_type, (vs.map .val).toArray⟩ → held.map (·.1) = made.captured.map (·.1) → vs.length = made.captured.length →
      (∀ (i : Nat) name type entry v, made.captured[i]? = some (name, type) → held[i]? = some entry → vs[i]? = some v → Stands heap s type entry.2 [v]) →
      Stands heap s (.function made.kind) (.function key held) [.ref (.REF_STRUCT_ADDR address)]
"""),
("""  | truth => exact .truth
  | nothing => exact .nothing
theorem StandAll.one""","""  | truth => exact .truth
  | nothing => exact .nothing
  | plain known none closing typed there => exact .plain known none closing typed (later.2.2.2.1 _ _ there ⟨_, Heap.closing_frozen closing, typed⟩)
  | closure known kept closing typed inner_typed there inside names size _ ih =>
    exact .closure known kept closing typed inner_typed (later.2.2.2.1 _ _ there ⟨_, Heap.closing_frozen closing, typed⟩) (later.2.2.2.1 _ _ inside ⟨_, Heap.kept_frozen known kept, inner_typed⟩) names size ih
theorem StandAll.one"""),
)
s=open('standing.lean').read()
s=s.replace("Good heap size","Good heap pins size")
s=re.sub(r"(/--[^\n]*\n)?abbrev Slots :=", lambda m: """/-- What a local is kept for: a name of the program's own, or a function whose arguments are still computed. -/
inductive Key where | own (name : String) | asked (depth : Nat) deriving DecidableEq, Repr
instance : Coe String Key := ⟨.own⟩
/-- The functions whose arguments are being computed. -/
abbrev Pins := Nat → Option Value
def Pins.known (pins : Pins) (state : State) : Key → Option Value | .own name => state.locals.lookup name | .asked depth => pins depth
"""+m.group(0),s,1)
open('standing.lean','w').write(s)
