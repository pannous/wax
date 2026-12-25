/- The functions of a real module as Lean definitions: WasmPi's reader decodes the bytes, and each function whose code the
   checker reads as its forms' is quoted as a term the kernel checks. -/
import WasmPi.Binary.Modules
import WasmPi.Execution.Configurations
import checks
import Lean
open Lean Wasm
syntax "quotes " ident* : command
macro_rules | `(quotes $names*) => do
  let all ← names.mapM fun name => `(deriving instance ToExpr for $name)
  return mkNullNode all
instance : ToExpr ByteArray where
  toTypeExpr := mkConst ``ByteArray
  toExpr bytes := mkApp (mkConst ``ByteArray.mk) (toExpr bytes.data)
quotes Inn Fnn Null Mut Final numtype vectype consttype absheaptype packtype lanetype typevar Jnn numval
deriving instance ToExpr for typeuse, deftype, rectype, subtype, comptype, fieldtype, storagetype, valtype, reftype, heaptype
quotes sz sx iunop funop unop ibinop fbinop binop itestop irelop frelop relop cvtop zero half memarg blocktype catch_ limits
/-- A proof of a decidable fact, for the kernel to decide. -/
def decided (statement : Expr) (instance_ : Expr) : Expr := mkApp3 (mkConst ``of_decide_eq_true) statement instance_ (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
def smaller (size : sz) (i : Inn) : Expr :=
  let one := mkApp (mkConst ``sz.toNat) (toExpr size)
  let whole := mkApp (mkConst ``size_) (mkApp (mkConst ``numtype.inn) (toExpr i))
  decided (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) one whole) (mkApp2 (mkConst ``Nat.decLt) one whole)
instance {nt} : ToExpr (loadop nt) where
  toTypeExpr := mkApp (mkConst ``loadop) (toExpr nt)
  toExpr | .mk (i := i) size sign _ => mkApp4 (mkConst ``loadop.mk) (toExpr i) (toExpr size) (toExpr sign) (smaller size i)
instance {nt} : ToExpr (storeop nt) where
  toTypeExpr := mkApp (mkConst ``storeop) (toExpr nt)
  toExpr | .mk (i := i) size _ => mkApp3 (mkConst ``storeop.mk) (toExpr i) (toExpr size) (smaller size i)
def syntactic (type test : Name) (value : Expr) : Expr :=
  let predicate := .lam `x (mkConst type) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst test) (.bvar 0)) (mkConst ``true)) .default
  mkApp4 (mkConst ``Subtype.mk [1]) (mkConst type) predicate value (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
instance : ToExpr synreftype := { toTypeExpr := mkConst ``synreftype, toExpr x := syntactic ``reftype ``reftype.isSyntactic (toExpr x.1) }
instance : ToExpr syntypeuse := { toTypeExpr := mkConst ``syntypeuse, toExpr x := syntactic ``typeuse ``typeuse.isSyntactic (toExpr x.1) }
/- vectors and what stands only in a running program are never written: a term of a missing name, which the kernel refuses -/
syntax "missing " ident* : command
macro_rules | `(missing $names*) => do
  let all ← names.mapM fun (name : Ident) => `(instance : ToExpr $name := { toTypeExpr := mkConst $(quote (`Wasm ++ name.getId)), toExpr _ := mkConst `not_written })
  return mkNullNode all
missing vloadop shape frame vvunop vvbinop vvternop vvtestop vunop vbinop vternop vtestop vrelop vshiftop vswizzlop vextunop vextbinop vextternop vcvtop ref_
/- an instruction quoted constructor by constructor; `deriving` stops at the proof `VEXTRACT_LANE` holds -/
open Elab Command in
elab "quote_instructions" : command => do
  let .inductInfo info ← getConstInfo ``instr | return
  let cases ← (info.ctors.filter (· != ``instr.VEXTRACT_LANE)).toArray.mapM fun constructor => do
    let .ctorInfo c ← getConstInfo constructor | unreachable!
    let fields := (Array.range c.numFields).map fun i => mkIdent (.mkSimple s!"field{i}")
    `(Parser.Term.matchAltExpr| | $(mkIdent constructor) $fields* => mkAppN (mkConst $(quote constructor)) #[$[toExpr $fields],*])
  elabCommand (← `(partial def $(mkIdent `quoted) (instruction : instr) : Expr :=
    haveI : ToExpr instr := { toTypeExpr := mkConst ``instr, toExpr := $(mkIdent `quoted) }
    match instruction with $cases:matchAlt* | _ => mkConst `not_written))
quote_instructions
instance : ToExpr instr := { toTypeExpr := mkConst ``instr, toExpr := quoted }
quotes local_ func


quotes Language.Wasm.Ty Language.Wasm.Signature Language.Wasm.Shape

namespace Language.Wasm
open Language.Forms (Program Case)

/-- The names a module gives its functions, by their places: the custom section "name", its part 1. -/
partial def functionNames (bytes : ByteArray) : List (Nat × String) :=
  let rec leb (at_ : Nat) (shift value : Nat := 0) : Nat × Nat :=
    let byte := bytes[at_]!.toNat
    if byte < 128 then (value + byte <<< shift, at_ + 1) else leb (at_ + 1) (shift + 7) (value + (byte - 128) <<< shift)
  let text (at_ : Nat) : String × Nat := let (size, at_) := leb at_; (String.fromUTF8! (bytes.extract at_ (at_ + size)), at_ + size)
  let rec named (count at_ : Nat) : List (Nat × String) :=
    if count = 0 then [] else let (place, at_) := leb at_; let (name, at_) := text at_; (place, name) :: named (count - 1) at_
  let rec parts (at_ stop : Nat) : List (Nat × String) :=
    if at_ ≥ stop then [] else let (size, inside) := leb (at_ + 1)
      if bytes[at_]! = 1 then let (count, first) := leb inside; named count first else parts (inside + size) stop
  let rec sections (at_ : Nat) : List (Nat × String) :=
    if at_ ≥ bytes.size then [] else let (size, inside) := leb (at_ + 1)
      let custom := bytes[at_]! = 0 && (text inside).1 = "name"
      if custom then parts (text inside).2 (inside + size) else sections (inside + size)
  sections 8

/-- A function's name with its parameters' types and its result's, as both spellings share it: the forms' `50#1 factorial
    (int) -> int` and the module's `factorial(n: int) → int`. -/
def inForms (key : String) : String := (withoutPlaces key).replace " (" "(" |>.replace " -> ø" "" |>.replace " -> " " → "
def inModule (name : String) : String :=
  match name.splitOn "(" with
  | [word, rest] => match rest.splitOn ")" with
    | [inside, gives] => s!"{word}({", ".intercalate ((inside.splitOn ", ").map fun p => ((p.splitOn ": ").getLast!.splitOn " = ").head!)}){gives}"
    | _ => name
  | _ => name

/-- A type by its name, an enum's where the module's table has its cases. -/
def typeNamed (cases : List (String × Shape)) : String → Option Ty
  | "int" => some .int | "bool" => some .truth | "text" => some .text | "" => some .nothing
  | name => if cases.any (·.2.enum = name) then some (.enum name) else none
def signatureNamed (cases : List (String × Shape)) (place : Nat) (shared : String) : Option Signature := do
  let [_, rest] := shared.splitOn "(" | none
  let [inside, gives] := rest.splitOn ")" | none
  let takes ← if inside.isEmpty then some [] else (inside.splitOn ", ").mapM (typeNamed cases)
  let gives ← typeNamed cases ((gives.dropPrefix " → ").toString)
  return ⟨UInt32.ofNat place, takes, gives⟩

def Row.word : Row → String
  | .below => "carried_below(int, int) → bool" | .not_above => "carried_not_above(int, int) → bool" | .above => "carried_above(int, int) → bool"
  | .not_below => "carried_not_below(int, int) → bool" | .sum => "carried_sum(int, int) → int" | .difference => "carried_difference(int, int) → int"
  | .product => "carried_product(int, int) → int" | .quotient => "carried_quotient(int, int) → int" | .remainder => "carried_remainder(int, int) → int"

/-- The functions the checker accepts, each calling only ones it accepts. -/
partial def accepted (program : Program) (places : Places) (entries : List Entry) : List Entry :=
  let kept := entries.filter (Entry.right program (moduleOf program places entries))
  if kept.length = entries.length then entries else accepted program places kept

/-- The globals a module's start fills with its texts: each a stretch of a data segment put into an array and that into a text. -/
def textsOf (m : module_) : List (String × globalidx) := (m.funcs.map fun f => stored f.body).flatten
where stored : List instr → List (String × globalidx)
  | .CONST (.I32 start) :: .CONST (.I32 size) :: .ARRAY_NEW_DATA _ data :: .CONST _ :: .CONST _ :: .CONST _ :: .STRUCT_NEW _ :: .GLOBAL_SET x :: rest =>
    match m.datas[data.toNat]? with
    | some ⟨bytes, _⟩ => match String.fromUTF8? ⟨((bytes.drop start.toNat).take size.toNat).toArray⟩ with
      | some t => (t, x) :: stored rest
      | none => stored rest
    | none => stored rest
  | _ :: rest => stored rest
  | [] => []

/-- A module's types by their places. -/
def typesOf (m : module_) : List subtype := m.types.flatMap fun ⟨.REC members⟩ => members
/-- The type every enum's struct is below, a struct of a tag alone, and the one an enum's own cases are below. -/
def rootOf (types : List subtype) : Option (typeidx × typeidx) := do
  let tag := comptype.STRUCT [.mk none (.valtype (.numtype (.inn .I32)))]
  let root := UInt32.ofNat (← types.findIdx? (· = .SUB none [] tag))
  return (root, UInt32.ofNat (← types.findIdx? (· = .SUB none [._IDX root] tag)))
/-- The type of a text: what a stretch of data becomes. -/
def textType (m : module_) : Option typeidx := m.funcs.findSome? fun f => stored f.body
where stored : List instr → Option typeidx
  | .ARRAY_NEW_DATA .. :: .CONST _ :: .CONST _ :: .CONST _ :: .STRUCT_NEW x :: _ => some x
  | _ :: rest => stored rest
  | [] => none
/-- The program's cases as its module holds them, of each enum whose cases are all of types known here. -/
def casesOf (m : module_) (cases : List Case) : List (String × Shape) :=
  let types := typesOf m
  let shaped (case : Case) : Option (String × Shape) := do
    let (_, base) ← rootOf types
    let parts ← case.parts.mapM fun part => match part with
      | "int" => some (Ty.int, valtype.numtype (.inn .I64)) | "bool" => some (.truth, .numtype (.inn .I32))
      | "text" => (textType m).map fun place => (.text, .reftype (.REF (some .NULL) (.typeuse (._IDX place))))
      | name => if cases.any (·.enum = name) then some (.enum name, .reftype (.REF (some .NULL) (.typeuse (._IDX base)))) else none
    let made := subtype.SUB (some .FINAL) [._IDX base] (.STRUCT (.mk none (.valtype (.numtype (.inn .I32))) :: parts.map fun (_, held) => .mk (some .MUT) (.valtype held)))
    let place ← if parts.isEmpty then some base else (types.findIdx? (· = made)).map UInt32.ofNat
    return (case.key, ⟨case.enum, UInt32.ofNat case.tag, place, parts.map (·.1)⟩)
  let whole (enum : String) : Bool := (cases.filter (·.enum = enum)).all fun case => (shaped case).isSome
  (cases.filter fun case => whole case.enum).filterMap shaped

/-- `compiled_functions name "file.wasm"`: `name.entries`, the functions of the module whose code the checker reads as what
    the forms in `Language.Forms.exported` compile to, its cases `exported_cases`, `name.places`, where it has what they share, and `name.raising`,
    the function that raises a text. -/
elab "compiled_functions " name:ident file:str : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let .ok m := Binary.parseModule bytes | throwError "no module"
  let names := (functionNames bytes).map fun (place, name) => (inModule name, place)
  let taken := m.imports.countP fun i => match i.externtype_ with | .FUNC _ => true | _ => false
  let program ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst `Language.Forms.exported)
  let cases ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr (List Case) (mkApp (mkConst ``List [0]) (mkConst ``Case)) (mkConst `Language.Forms.exported_cases)
  let slow (row : Row) : funcidx := UInt32.ofNat ((names.lookup row.word).getD 0)
  let places : Places := ⟨slow, textsOf m, (names.lookup "raise_text").map UInt32.ofNat, (names.lookup "equal(text, text) → bool").map UInt32.ofNat, casesOf m cases, ((rootOf (typesOf m)).map (·.1)).getD 0⟩
  let all := program.functions.filterMap fun f => do
    let shared := inForms f.key
    let place ← names.lookup shared
    let signature ← signatureNamed places.cases place shared
    let code ← m.funcs[place - taken]?
    return (f.key, signature, code)
  let entries := accepted program places all
  logInfo m!"compiled right: {entries.length} of the program's {program.functions.length} functions, {all.length} of them over types known here{"".intercalate (all.map fun (key, _) => if (entries.lookup key).isSome then s!"\n  {inForms key}" else s!"\n  not {inForms key}")}"
  let defined (name : Name) (type value : Expr) := addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  Elab.Command.liftTermElabM do
    defined (name.getId ++ `entries) (toTypeExpr (List Entry)) (toExpr entries)
    let row := mkConst ``Row
    let cases := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder].map fun r => toExpr (slow r)
    let slow := Expr.lam `row row (mkAppN (mkConst ``Row.rec [1]) (#[.lam `row row (mkConst ``funcidx) .default] ++ cases.toArray ++ #[.bvar 0])) .default
    defined (name.getId ++ `places) (mkConst ``Places) (mkAppN (mkConst ``Places.mk) #[slow, toExpr places.texts, toExpr places.raise, toExpr places.equal, toExpr places.cases, toExpr places.root])
    let raising := places.raise.bind fun place => m.funcs[place.toNat - taken]?
    defined (name.getId ++ `raising) (toTypeExpr (Option func)) (toExpr raising)
end Language.Wasm
