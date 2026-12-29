/- A module's code with other numbers: what it becomes where the module's types, functions, globals and all else it names stand at other places. -/
import WasmPi.Execution.Instructions
open Wasm

namespace Language.Wasm
/-- What a module's numbers become beside another's. -/
structure Renumbering where
  type : typeidx → typeidx := id
  func : funcidx → funcidx := id
  global : globalidx → globalidx := id
  table : tableidx → tableidx := id
  mem : memidx → memidx := id
  tag : tagidx → tagidx := id
  data : dataidx → dataidx := id
  elem : elemidx → elemidx := id

/-- Where the code of a module's instance is read instead: in this instance, with these numbers. -/
structure Way where
  numbers : Renumbering := {}
  home : moduleinst

namespace Renumbering
def use (r : Renumbering) : typeuse → typeuse | ._IDX x => ._IDX (r.type x) | whole => whole
def reference (r : Renumbering) : reftype → reftype | .REF null (.typeuse use) => .REF null (.typeuse (r.use use)) | abstract => abstract
def value (r : Renumbering) : valtype → valtype | .reftype type => .reftype (r.reference type) | plain => plain
theorem use_written (r : Renumbering) {use : typeuse} (h : use.isSyntactic = true) : (r.use use).isSyntactic = true := by cases use <;> first | rfl | cases h
theorem reference_written (r : Renumbering) : ∀ {type : reftype}, type.isSyntactic = true → (r.reference type).isSyntactic = true
  | .REF _ (.typeuse _), h => r.use_written h
  | .REF _ (.abs _), h => h
def written (r : Renumbering) (one : synreftype) : synreftype := ⟨r.reference one.val, r.reference_written one.property⟩
def writtenUse (r : Renumbering) (one : syntypeuse) : syntypeuse := ⟨r.use one.val, r.use_written one.property⟩
def block (r : Renumbering) : blocktype → blocktype
  | ._RESULT type => ._RESULT (type.map r.value)
  | ._IDX x => ._IDX (r.type x)
def catching (r : Renumbering) : catch_ → catch_
  | .CATCH x l => .CATCH (r.tag x) l
  | .CATCH_REF x l => .CATCH_REF (r.tag x) l
  | all => all

mutual
/-- Code with the new numbers. A call that runs within it has those of the instance it runs in. -/
def code (ways : moduleinst → Way) (r : Renumbering) : List instr → List instr
  | [] => []
  | one :: rest => step ways r one :: code ways r rest
def step (ways : moduleinst → Way) (r : Renumbering) : instr → instr
  | .FRAME_ n own inner => .FRAME_ n { own with MODULE := (ways own.MODULE).home } (code ways (ways own.MODULE).numbers inner)
  | .LABEL_ n again inner => .LABEL_ n (code ways r again) (code ways r inner)
  | .HANDLER_ n catches inner => .HANDLER_ n (catches.map r.catching) (code ways r inner)
  | .SELECT types => .SELECT (types.map (·.map r.value))
  | .BLOCK type inner => .BLOCK (r.block type) (code ways r inner)
  | .LOOP type inner => .LOOP (r.block type) (code ways r inner)
  | .IF type yes no => .IF (r.block type) (code ways r yes) (code ways r no)
  | .TRY_TABLE type catches inner => .TRY_TABLE (r.block type) (catches.map r.catching) (code ways r inner)
  | .BR_ON_CAST l one other => .BR_ON_CAST l (r.written one) (r.written other)
  | .BR_ON_CAST_FAIL l one other => .BR_ON_CAST_FAIL l (r.written one) (r.written other)
  | .CALL x => .CALL (r.func x)
  | .RETURN_CALL x => .RETURN_CALL (r.func x)
  | .REF_FUNC x => .REF_FUNC (r.func x)
  | .CALL_REF type => .CALL_REF (r.use type)
  | .RETURN_CALL_REF type => .RETURN_CALL_REF (r.use type)
  | .CALL_INDIRECT x type => .CALL_INDIRECT (r.table x) (r.writtenUse type)
  | .RETURN_CALL_INDIRECT x type => .RETURN_CALL_INDIRECT (r.table x) (r.writtenUse type)
  | .THROW x => .THROW (r.tag x)
  | .GLOBAL_GET x => .GLOBAL_GET (r.global x)
  | .GLOBAL_SET x => .GLOBAL_SET (r.global x)
  | .TABLE_GET x => .TABLE_GET (r.table x)
  | .TABLE_SET x => .TABLE_SET (r.table x)
  | .TABLE_SIZE x => .TABLE_SIZE (r.table x)
  | .TABLE_GROW x => .TABLE_GROW (r.table x)
  | .TABLE_FILL x => .TABLE_FILL (r.table x)
  | .TABLE_COPY x y => .TABLE_COPY (r.table x) (r.table y)
  | .TABLE_INIT x y => .TABLE_INIT (r.table x) (r.elem y)
  | .ELEM_DROP x => .ELEM_DROP (r.elem x)
  | .LOAD type how x where_ => .LOAD type how (r.mem x) where_
  | .STORE type how x where_ => .STORE type how (r.mem x) where_
  | .VLOAD type how x where_ => .VLOAD type how (r.mem x) where_
  | .VLOAD_LANE type size x where_ lane => .VLOAD_LANE type size (r.mem x) where_ lane
  | .VSTORE type x where_ => .VSTORE type (r.mem x) where_
  | .VSTORE_LANE type size x where_ lane => .VSTORE_LANE type size (r.mem x) where_ lane
  | .MEMORY_SIZE x => .MEMORY_SIZE (r.mem x)
  | .MEMORY_GROW x => .MEMORY_GROW (r.mem x)
  | .MEMORY_FILL x => .MEMORY_FILL (r.mem x)
  | .MEMORY_COPY x y => .MEMORY_COPY (r.mem x) (r.mem y)
  | .MEMORY_INIT x y => .MEMORY_INIT (r.mem x) (r.data y)
  | .DATA_DROP x => .DATA_DROP (r.data x)
  | .REF_NULL (.typeuse type) => .REF_NULL (.typeuse (r.use type))
  | .REF_TEST type => .REF_TEST (r.written type)
  | .REF_CAST type => .REF_CAST (r.written type)
  | .STRUCT_NEW x => .STRUCT_NEW (r.type x)
  | .STRUCT_NEW_DEFAULT x => .STRUCT_NEW_DEFAULT (r.type x)
  | .STRUCT_GET signed x field => .STRUCT_GET signed (r.type x) field
  | .STRUCT_SET x field => .STRUCT_SET (r.type x) field
  | .ARRAY_NEW x => .ARRAY_NEW (r.type x)
  | .ARRAY_NEW_DEFAULT x => .ARRAY_NEW_DEFAULT (r.type x)
  | .ARRAY_NEW_FIXED x count => .ARRAY_NEW_FIXED (r.type x) count
  | .ARRAY_NEW_DATA x y => .ARRAY_NEW_DATA (r.type x) (r.data y)
  | .ARRAY_NEW_ELEM x y => .ARRAY_NEW_ELEM (r.type x) (r.elem y)
  | .ARRAY_GET signed x => .ARRAY_GET signed (r.type x)
  | .ARRAY_SET x => .ARRAY_SET (r.type x)
  | .ARRAY_FILL x => .ARRAY_FILL (r.type x)
  | .ARRAY_COPY x y => .ARRAY_COPY (r.type x) (r.type y)
  | .ARRAY_INIT_DATA x y => .ARRAY_INIT_DATA (r.type x) (r.data y)
  | .ARRAY_INIT_ELEM x y => .ARRAY_INIT_ELEM (r.type x) (r.elem y)
  | plain => plain
end
end Renumbering
end Language.Wasm
