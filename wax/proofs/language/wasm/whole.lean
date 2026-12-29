/- A module as Lean's kernel reads it: all that its file holds, as a term. -/
import decoded
open Lean Wasm
quotes type_ tag globaltype global memtype mem tabletype table datamode data_ elemmode elem start_ externtype import_ externidx export_

/-- `whole_module name "file.wasm"`: `name.whole`, the module the file holds. Each function is a definition of its own. -/
elab "whole_module " name:ident file:str : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let .ok m := Binary.parseModule bytes | throwError "no module"
  let defined (name : Name) (type value : Expr) := addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  Elab.Command.liftTermElabM do
    defined (name.getId ++ `whole) (mkConst ``module_) (mkAppN (mkConst ``module_.mk) #[toExpr m.types, toExpr m.imports, toExpr m.tags, toExpr m.globals, toExpr m.mems, toExpr m.tables, toExpr m.funcs, toExpr m.datas, toExpr m.elems, toExpr m.start_, toExpr m.exports])
/-- The kernel computes that a check holds, whatever its variables are. Each is a theorem of its own: what the kernel remembers of one takes no room at the next. -/
elab "computed" : tactic => do
  let goal ← Elab.Tactic.getMainGoal
  let some (type, left, _) := (← goal.getType).eq? | throwError "no equation"
  goal.assign (← Meta.mkAuxTheorem (← goal.getType) (mkApp2 (mkConst ``Eq.refl [← Meta.getLevel type]) type left))
