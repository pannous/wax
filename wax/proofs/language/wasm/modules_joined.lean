/- Two modules as one: a program and the library it imports, each as its file holds it. Nothing is written anew but the numbers: those of types,
   functions, globals, tables, memories, tags, data and elements, the library's first. -/
import WasmPi.Execution.Modules
import renumbered
open Wasm

namespace Language.Wasm
variable {M : Type → Type}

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
/-- Code as a module holds it, no call running within it. -/
def written_code (r : Renumbering) : List instr → List instr := code (fun m => ⟨{}, m⟩) r
def function (r : Renumbering) (f : Wasm.func) : Wasm.func := ⟨r.type f.typeidx_, f.locals.map fun one => ⟨r.value one.t⟩, r.written_code f.body⟩
def variable_ (r : Renumbering) (one : Wasm.global) : Wasm.global := ⟨{ one.globaltype_ with t := r.value one.globaltype_.t }, r.written_code one.init⟩
def segment (r : Renumbering) (one : data_) : data_ := { one with datamode_ := match one.datamode_ with | .ACTIVE x start => .ACTIVE (r.mem x) (r.written_code start) | passive => passive }
def functions (r : Renumbering) (one : Wasm.elem) : Wasm.elem :=
  ⟨r.reference one.reftype_, one.init.map r.written_code, match one.elemmode_ with | .ACTIVE x start => .ACTIVE (r.table x) (r.written_code start) | other => other⟩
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

/-- How many functions a module is given. -/
def givenTo (m : module_) : Nat := (importsOf isFunction m).length
/-- The functions that fill a module's constants before anything else of it runs: its start. One without a start is begun by a function it exports, which may be any. -/
def startsOf (m : module_) : List Wasm.func := match m.start_ with
  | some start => m.funcs[start.funcidx_.toNat - givenTo m]?.toList
  | none => m.funcs

/-- The program and its library as one module, the library's functions first, with the functions' names. `named` is what the program calls the library, the two last
    say which global holds where each one's part of the table begins. It has no start of its own: what starts
    the library and then the program stands beside it. -/
def linked (named : String) (library program : module_) (names more : List (Nat × String)) (base more_base : Option globalidx) : module_ × List (Nat × String) × List (globalidx × Nat) × List Wasm.func :=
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
  let first : Renumbering := { func := ofLibrary }
  let own : Renumbering := {
    type
    func := after functions (host + added + library.funcs.length)
    global := after globals library.globals.length
    table := after tables library.tables.length
    mem := after mems library.mems.length
    tag := after tags library.tags.length
    data := (· + UInt32.ofNat library.datas.length)
    elem := (· + UInt32.ofNat library.elems.length) }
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
     (more.filter fun (place, _) => functions.size ≤ place).map fun (place, name) => ((own.func (UInt32.ofNat place)).toNat, name),
   (base.map (·, 0)).toList ++ (more_base.map fun x => (own.global x, (library.elems.map (·.init.length)).sum)).toList,
   (startsOf library).map first.function ++ (startsOf program).map own.function)
end Language.Wasm
