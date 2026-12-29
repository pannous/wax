/- Two modules as one: a program and the library it imports, each as its file holds it. Nothing is written anew but the numbers: those of types,
   functions, globals, tables, memories, tags, data and elements, and the places in the one table both fill, the library's first. -/
import WasmPi.Execution.Modules
open Wasm

namespace Language.Wasm
variable {M : Type → Type}

/-- What a module's numbers become beside another's. -/
structure Renumbering where
  type : typeidx → typeidx
  func : funcidx → funcidx := id
  global : globalidx → globalidx := id
  table : tableidx → tableidx := id
  mem : memidx → memidx := id
  tag : tagidx → tagidx := id
  data : dataidx → dataidx := id
  elem : elemidx → elemidx := id
  /-- The global that says where the module's part of the table begins, and that part's distance from the library's. -/
  base : Option globalidx := none
  slots : Nat := 0

mutual
/-- A use of a type with its number given by an effect: a new number, or a note of it. -/
partial def ofUse [Monad M] (f : typeidx → M typeuse) : typeuse → M typeuse
  | ._IDX x => f x
  | .deftype (._DEF group n) => return .deftype (._DEF (← ofGroup f group) n)
  | .REC n => return .REC n
/-- A group of types likewise, and all a type is made of. -/
partial def ofGroup [Monad M] (f : typeidx → M typeuse) : rectype → M rectype
  | .REC members => return .REC (← members.mapM fun | .SUB final supers shape => return .SUB final (← supers.mapM (ofUse f)) (← ofShape f shape))
partial def ofShape [Monad M] (f : typeidx → M typeuse) : comptype → M comptype
  | .STRUCT fields => return .STRUCT (← fields.mapM (ofField f))
  | .ARRAY field => return .ARRAY (← ofField f field)
  | .FUNC takes gives => return .FUNC (← takes.mapM (ofValue f)) (← gives.mapM (ofValue f))
partial def ofField [Monad M] (f : typeidx → M typeuse) : fieldtype → M fieldtype
  | .mk changes (.valtype type) => return .mk changes (.valtype (← ofValue f type))
  | packed => return packed
partial def ofValue [Monad M] (f : typeidx → M typeuse) : valtype → M valtype
  | .reftype type => return .reftype (← ofReference f type)
  | plain => return plain
partial def ofReference [Monad M] (f : typeidx → M typeuse) : reftype → M reftype
  | .REF null (.typeuse use) => return .REF null (.typeuse (← ofUse f use))
  | abstract => return abstract
end

namespace Renumbering
def use (r : Renumbering) (one : typeuse) : typeuse := Id.run (ofUse (fun x => ._IDX (r.type x)) one)
def value (r : Renumbering) (one : valtype) : valtype := Id.run (ofValue (fun x => ._IDX (r.type x)) one)
def reference (r : Renumbering) (one : reftype) : reftype := Id.run (ofReference (fun x => ._IDX (r.type x)) one)
def written (r : Renumbering) (one : synreftype) : synreftype := ((r.reference one.val).toSyn?).getD one
def writtenUse (r : Renumbering) (one : syntypeuse) : syntypeuse := match one.val with | ._IDX x => .ofIdx (r.type x) | _ => one
def block (r : Renumbering) : blocktype → blocktype
  | ._RESULT type => ._RESULT (type.map r.value)
  | ._IDX x => ._IDX (r.type x)
def catching (r : Renumbering) : catch_ → catch_
  | .CATCH x l => .CATCH (r.tag x) l
  | .CATCH_REF x l => .CATCH_REF (r.tag x) l
  | all => all

mutual
/-- Code with the new numbers. A place in the table is read as its distance from where the module's part begins. -/
partial def code (r : Renumbering) : List instr → List instr
  | .GLOBAL_GET start :: .CONST (.I32 n) :: .BINOP (.inn .I32) (.int .ADD) :: rest =>
    .GLOBAL_GET (r.global start) :: .CONST (.I32 (if r.base = some start then n + UInt32.ofNat r.slots else n)) :: .BINOP (.inn .I32) (.int .ADD) :: r.code rest
  | one :: rest => r.step one :: r.code rest
  | [] => []
partial def step (r : Renumbering) : instr → instr
  | .SELECT types => .SELECT (types.map (·.map r.value))
  | .BLOCK type inner => .BLOCK (r.block type) (r.code inner)
  | .LOOP type inner => .LOOP (r.block type) (r.code inner)
  | .IF type yes no => .IF (r.block type) (r.code yes) (r.code no)
  | .TRY_TABLE type catches inner => .TRY_TABLE (r.block type) (catches.map r.catching) (r.code inner)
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

def function (r : Renumbering) (f : Wasm.func) : Wasm.func := ⟨r.type f.typeidx_, f.locals.map fun one => ⟨r.value one.t⟩, r.code f.body⟩
def variable_ (r : Renumbering) (one : Wasm.global) : Wasm.global := ⟨{ one.globaltype_ with t := r.value one.globaltype_.t }, r.code one.init⟩
def segment (r : Renumbering) (one : data_) : data_ := { one with datamode_ := match one.datamode_ with | .ACTIVE x start => .ACTIVE (r.mem x) (r.code start) | passive => passive }
def functions (r : Renumbering) (one : Wasm.elem) : Wasm.elem :=
  ⟨r.reference one.reftype_, one.init.map r.code, match one.elemmode_ with | .ACTIVE x start => .ACTIVE (r.table x) (r.code start) | other => other⟩
end Renumbering

/-- A module's groups of types, each with its first number. -/
def groupsOf (m : module_) : List (rectype × Nat × Nat) := (m.types.foldl (init := ([], 0)) fun (groups, first) type =>
  let count := match type.rectype_ with | .REC members => members.length
  ((type.rectype_, first, count) :: groups, first + count)).1.reverse
/-- A group as its types name one another, by their places in it, and the numbers of those outside. -/
def closedGroup (type : typeidx → typeidx) (group : rectype) (first count : Nat) : rectype × List typeidx :=
  (ofGroup (M := StateM (List typeidx)) (fun x => if first ≤ x.toNat ∧ x.toNat < first + count then do modify (·.concat (x - UInt32.ofNat first)); return .REC (x.toNat - first)
    else do modify (·.concat (type x)); return ._IDX (type x)) group).run []
/-- A group as a module holds it, at its place there. -/
def openGroup (first : Nat) : rectype → rectype
  | .REC members => .REC (members.map fun | .SUB final supers shape => .SUB final (supers.map opened) (inShape shape))
where
  opened : typeuse → typeuse
    | .REC n => ._IDX (UInt32.ofNat (first + n))
    | other => other
  inValue : valtype → valtype
    | .reftype (.REF null (.typeuse type)) => .reftype (.REF null (.typeuse (opened type)))
    | plain => plain
  inField : fieldtype → fieldtype
    | .mk changes (.valtype type) => .mk changes (.valtype (inValue type))
    | packed => packed
  inShape : comptype → comptype
    | .STRUCT fields => .STRUCT (fields.map inField)
    | .ARRAY field => .ARRAY (inField field)
    | .FUNC takes gives => .FUNC (takes.map inValue) (gives.map inValue)
/-- The types of both, a group both have once, as wasm holds two such groups to be one, and the new numbers of the program's. -/
def typesJoined (library program : module_) : List type_ × (typeidx → typeidx) :=
  let start := (groupsOf library).foldl (init := (∅ : Std.HashMap (List typeidx) (List (rectype × Nat)))) fun known (group, first, count) =>
    let (closed, names) := closedGroup id group first count
    known.insert names ((closed, first) :: known.getD names [])
  let there := ((groupsOf library).map fun (_, _, count) => count).sum
  let (_, added, numbers, _) := (groupsOf program).foldl (init := (start, ([] : List type_), (#[] : Array typeidx), there)) fun (known, added, numbers, next) (group, first, count) =>
    let (closed, names) := closedGroup (fun x => numbers.getD x.toNat x) group first count
    let places (first : Nat) := (List.range count).map fun n => UInt32.ofNat (first + n)
    match (known.getD names []).find? (·.1 = closed) with
    | some (_, first) => (known, added, numbers ++ places first, next)
    | none => (known.insert names ((closed, next) :: known.getD names []), ⟨openGroup next closed⟩ :: added, numbers ++ places next, next + count)
  (library.types ++ added.reverse, fun x => numbers.getD x.toNat x)

/-- What a module imports of one sort, in order: these have the first numbers of that sort. -/
def importsOf (sort : externtype → Bool) (m : module_) : List import_ := m.imports.filter (sort ·.externtype_)
def isFunction : externtype → Bool | .FUNC _ => true | _ => false
def isGlobal : externtype → Bool | .GLOBAL _ => true | _ => false
def isTable : externtype → Bool | .TABLE _ => true | _ => false
def isMemory : externtype → Bool | .MEM _ => true | _ => false
def isTag : externtype → Bool | .TAG _ => true | _ => false

/-- The program and its library as one module, the library's functions first, with the functions' names. `named` is what the program calls the library, the two last
    say which global holds where each one's part of the table begins. What starts them is left out: the library's start runs, then the program's. -/
def linked (named : String) (library program : module_) (names more : List (Nat × String)) (base more_base : Option globalidx) : module_ × List (Nat × String) :=
  let (types, type) := typesJoined library program
  let outer (m : module_) := (importsOf isFunction m).filter (·.module_ ≠ named)
  let host := (outer library).length
  let added := (outer program).length
  let given : Std.HashMap String externidx := Std.HashMap.ofList (library.exports.map fun one => (one.name_, one.externidx_))
  let ofLibrary : funcidx → funcidx := fun x => if x.toNat < host then x else x + UInt32.ofNat added
  /- an import's own number, by what the library gives under that name -/
  let numbers (sort : externtype → Bool) (number : externidx → Option UInt32) : Array UInt32 := ((importsOf sort program).map fun one =>
    ((given[one.name_]?).bind number).getD 0).toArray
  let functions := ((importsOf isFunction program).foldl (init := ((#[] : Array funcidx), host)) fun (numbers, next) one =>
    if one.module_ = named then (numbers.push (ofLibrary ((given[one.name_]?.bind fun | .FUNC x => some x | _ => none).getD 0)), next) else (numbers.push (UInt32.ofNat next), next + 1)).1
  let globals := numbers isGlobal fun | .GLOBAL x => some x | _ => none
  let tables := numbers isTable fun | .TABLE x => some x | _ => none
  let mems := numbers isMemory fun | .MEM x => some x | _ => none
  let tags := numbers isTag fun | .TAG x => some x | _ => none
  let after (imported : Array UInt32) (there : Nat) (x : UInt32) : UInt32 := imported[x.toNat]?.getD (UInt32.ofNat (there + (x.toNat - imported.size)))
  let first : Renumbering := { type := id, func := ofLibrary }
  let own : Renumbering := {
    type
    func := after functions (host + added + library.funcs.length)
    global := fun x => if more_base = some x then base.getD 0 else after globals library.globals.length x
    table := after tables library.tables.length
    mem := after mems library.mems.length
    tag := after tags library.tags.length
    data := (· + UInt32.ofNat library.datas.length)
    elem := (· + UInt32.ofNat library.elems.length)
    base := more_base
    slots := (library.elems.map (·.init.length)).sum }
  ({ types
     imports := outer library ++ (outer program).map fun one => { one with externtype_ := match one.externtype_ with | .FUNC type => .FUNC (own.use type) | other => other }
     tags := library.tags ++ program.tags.map fun one => ⟨own.use one.tagtype_⟩
     globals := library.globals.map first.variable_ ++ program.globals.map own.variable_
     mems := library.mems ++ program.mems
     tables := library.tables ++ program.tables
     funcs := library.funcs.map first.function ++ program.funcs.map own.function
     datas := library.datas.map first.segment ++ program.datas.map own.segment
     elems := library.elems.map first.functions ++ program.elems.map own.functions
     start_ := none
     exports := [] },
   names.map (fun (place, name) => ((first.func (UInt32.ofNat place)).toNat, name)) ++
     (more.filter fun (place, _) => functions.size ≤ place).map fun (place, name) => ((own.func (UInt32.ofNat place)).toNat, name))
end Language.Wasm
