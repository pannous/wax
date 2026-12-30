/- A module as Lean's kernel reads it: all that its file holds, as a term. -/
import decoded
open Lean Wasm
quotes type_ tag globaltype global memtype mem tabletype table datamode data_ elemmode elem start_ externtype import_ externidx export_

/-- Bytes as they stand in numbers, each of so many bytes, the first byte the lowest. -/
def Language.Wasm.bytes_in (numbers : List (Nat × Nat)) : List byte := numbers.flatMap fun (count, n) => (List.range count).map fun i => UInt8.ofNat (n >>> (8 * i))
/-- So many items of a list are written in one definition. -/
def PIECE : Nat := 300
def defined (name : Name) (type value : Expr) : MetaM Expr := do
  addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  return Lean.mkConst name
/-- A list as a term, a long one as its pieces joined, each a definition of its own. -/
def in_pieces (name : Name) (type : Expr) (items : List Expr) : MetaM Expr := do
  let listed (type : Expr) (items : List Expr) := items.foldr (mkApp3 (Lean.mkConst ``List.cons [.zero]) type) (mkApp (Lean.mkConst ``List.nil [.zero]) type)
  if items.length ≤ PIECE then return listed type items
  let whole := mkApp (Lean.mkConst ``List [.zero]) type
  let all := items.toArray
  let pieces ← (List.range ((all.size + PIECE - 1) / PIECE)).mapM fun i => defined (name ++ .mkSimple s!"piece_{i}") whole (listed type (all.extract (i * PIECE) ((i + 1) * PIECE)).toList)
  return mkApp2 (Lean.mkConst ``List.flatten [.zero]) type (listed whole pieces)
def pieces_of {α : Type} [ToExpr α] (name : Name) (items : List α) : MetaM Expr := in_pieces name (toTypeExpr α) (items.map toExpr)
/-- A segment of data as it is written: a long one's bytes stand in numbers, a short one's by themselves. -/
structure Language.Wasm.Segment where
  numbers : List (Nat × Nat)
  bytes : List byte
  mode : datamode
def Language.Wasm.Segment.data (one : Segment) : data_ := ⟨bytes_in one.numbers ++ one.bytes, one.mode⟩
/-- How many bytes a segment has, none of them looked at. -/
def Language.Wasm.Segment.size (one : Segment) : Nat := (one.numbers.map (·.1)).sum + one.bytes.length
theorem Language.Wasm.segments_sized (segments : List Segment) : (segments.map Segment.data).map (·.bytes.length) = segments.map Segment.size := by
  simp [Segment.data, Segment.size, bytes_in, List.length_flatMap, Function.comp_def]
def segment_quoted (one : data_) : Expr :=
  let all := one.bytes.toArray
  let (numbers, bytes) := if all.size ≤ PIECE then ([], one.bytes) else
    ((List.range ((all.size + PIECE - 1) / PIECE)).map fun i =>
      let piece := all.extract (i * PIECE) ((i + 1) * PIECE)
      (piece.size, piece.foldr (fun byte n => n * 256 + byte.toNat) 0), [])
  mkApp3 (Lean.mkConst ``Language.Wasm.Segment.mk) (toExpr numbers) (toExpr bytes) (toExpr one.datamode_)

/-- `whole_module name "file.wasm"`: `name.whole`, the module the file holds, and `name.segments`, its data as they are written. -/
elab "whole_module " name:ident file:str : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let .ok m := Binary.parseModule bytes | throwError "no module"
  let part (sort : String) := name.getId ++ `whole ++ .mkSimple sort
  Elab.Command.liftTermElabM do
    let functions ← m.funcs.zipIdx.mapM fun (f, i) => return mkApp3 (Lean.mkConst ``func.mk) (toExpr f.typeidx_) (toExpr f.locals) (← pieces_of (part s!"body_{i}") f.body)
    let segments ← defined (name.getId ++ `segments) (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Language.Wasm.Segment)) (← in_pieces (part "datas") (Lean.mkConst ``Language.Wasm.Segment) (m.datas.map segment_quoted))
    discard <| defined (name.getId ++ `whole) (Lean.mkConst ``module_) (mkAppN (Lean.mkConst ``module_.mk) #[← pieces_of (part "types") m.types, ← pieces_of (part "imports") m.imports, toExpr m.tags, ← pieces_of (part "globals") m.globals, toExpr m.mems, toExpr m.tables,
      ← in_pieces (part "functions") (Lean.mkConst ``func) functions, mkApp4 (Lean.mkConst ``List.map [.zero, .zero]) (Lean.mkConst ``Language.Wasm.Segment) (Lean.mkConst ``data_) (Lean.mkConst ``Language.Wasm.Segment.data) segments, ← m.elems.zipIdx.foldrM (init := mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``elem)) fun (one, i) rest => do
        return mkApp3 (Lean.mkConst ``List.cons [.zero]) (Lean.mkConst ``elem) (mkApp3 (Lean.mkConst ``elem.mk) (toExpr one.reftype_) (← pieces_of (part s!"elem_{i}") one.init) (toExpr one.elemmode_)) rest,
      toExpr m.start_, ← pieces_of (part "exports") m.exports])
/-- The kernel computes that a check holds, whatever its variables are. Each is a theorem of its own: what the kernel remembers of one takes no room at the next. -/
elab "computed" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  let some (type, left, _) := (← goal.getType).eq? | throwError "no equation"
  goal.assign (← Meta.mkAuxTheorem (← goal.getType) (mkApp2 (mkConst ``Eq.refl [← Meta.getLevel type]) type left))
