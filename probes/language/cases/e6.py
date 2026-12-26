import re
from edit import edits
edits('records.lean',("⟨_, _, one, two⟩ => (other","⟨_, one, two⟩ => (other"),
("theorem grown_quiet {new : structinst} (ready : heap.ready s) (known : heap.cases.lookup word = some made) (at_type : heap.types made.place = some new.TYPE)","theorem grown_quiet {new : structinst} (ready : heap.ready s) (known : place ∈ heap.frozen) (at_type : heap.types place = some new.TYPE)"),
("/-- A case's value is no object. -/","/-- What nobody writes, a case's value or a function's, is no object. -/"),
("Own.later ready (.case known at_type)","Own.later ready (.frozen known at_type)"))
edits('spans.lean',("⟨_, _, one, two⟩ => by","⟨_, one, two⟩ => by"))
edits('compiled.lean',
("""/-- This code runs these forms in turn""","""/-- The locals of the variables a function's value keeps, read in turn. -/
def gathered (slots : Slots) : List (String × Ty) → Option (List instr)
  | [] => some []
  | (name, type) :: captured => match slots.lookup (.own name), gathered slots captured with
    | some (place, held), some code => if held.fits type ∧ type ≠ .nothing then some (.LOCAL_GET place :: code) else none
    | _, _ => none
/-- A function's place in the table. -/
def table_place (start : globalidx) (made : Closure) : List instr := [.GLOBAL_GET start, .CONST (.I32 (UInt32.ofNat made.slot)), .BINOP (.inn .I32) (.int .ADD)]

/-- This code runs these forms in turn"""),
("  | set : Compiled m size gives false labels slots [value] [type] code after","""  /-- a function as a value: one that keeps nothing, and one with the variables it keeps -/
  | plain : m.closures.lookup key = some made → made.kept = none → m.closing = some place → m.base = some start →
      Compiled m size gives last labels slots [.function key []] [.function made.kind] (table_place start made ++ [.REF_NULL none_type, .STRUCT_NEW place]) slots
  | closure : m.closures.lookup key = some made → made.kept = some inner → m.closing = some place → m.base = some start → gathered slots made.captured = some code →
      Compiled m size gives last labels slots [.function key (made.captured.map (·.1))] [.function made.kind] (table_place start made ++ (code ++ [.STRUCT_NEW inner, .STRUCT_NEW place])) slots
  /-- a call of a function's value, which waits in a local while the arguments are computed -/
  | apply : Compiled m size gives false labels slots [function] [.function name] code between → m.kinds.lookup name = some kind → m.closing = some struct →
      between.unused place → place.toNat < size → between.lookup (.asked depth) = none →
      Compiled m size gives false labels ((.asked depth, place, .function name) :: between) arguments kind.takes rest after →
      Compiled m size gives last labels slots [.apply function arguments] [kind.gives]
        (code ++ .LOCAL_SET place :: .LOCAL_GET place :: .STRUCT_GET none struct 1 :: (rest ++ [.LOCAL_GET place, .STRUCT_GET none struct 0, .CALL_INDIRECT 0 (.ofIdx kind.place)])) between
  | set : Compiled m size gives false labels slots [value] [type] code after"""),
("(after.lookup key = none ∨ after.lookup key = some (place, type)) →","(after.lookup (.own key) = none ∨ after.lookup (.own key) = some (place, type)) →"),
("  | name : slots.lookup key =","  | name : slots.lookup (.own key) ="),
("  | choose _ _ _ _ _ _ ih _ _ => exact ih\n","  | choose _ _ _ _ _ _ ih _ _ => exact ih\n  | apply _ _ _ _ _ _ _ ih _ => exact ih\n"),
)
