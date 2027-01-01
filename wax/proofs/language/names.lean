/- `wax "simplified (Level) -> Level"` is the constant the export of `wax verify --lean` made for that wax function.
   The export numbers each name by its place in the source; the numbers are left out here, so a proof outlives an edit
   elsewhere in the file. A name that fits no constant, or two, is an error. -/
open Lean Elab Term in
/-- A constant's name without the source places: `210#4 ` before a function, `typed#4 ` before one the typer made, `210@4:7 ` before a function used as a value there, ` 208 47:6` after a type. -/
def withoutPlaces (name : String) : String :=
  let ofPlace (c : Char) : Bool := c.isDigit || c == '#' || c == ':' || c == '@'
  let isPlace (word : String) : Bool :=
    let word := if word.startsWith "typed#" then (word.drop 5).toString else word
    word.length > 0 && word.any Char.isDigit && word.all ofPlace
  let kept := (name.split (· == ' ')).toList.map (·.toString) |>.foldl (init := ([] : List String)) fun words word =>
    let core := word.takeWhile ofPlace |>.toString
    if isPlace word then words
    else if isPlace core && words.length > 0 then
      match words with
      | last :: rest => (last ++ (word.drop core.length).toString) :: rest
      | [] => [word]
    else word :: words
  " ".intercalate kept.reverse

open Lean Elab Term Meta in
elab "wax " wanted:str : term => do
  let environment ← getEnv
  let fitting := environment.constants.fold (init := ([] : List (Name × Bool))) fun found name _ =>
    match name with
    | .str (.str .anonymous "Wax") own =>
      if withoutPlaces own == wanted.getString then (name, own != wanted.getString) :: found else found
    | _ => found
  -- a declaration carries its place; the bare word beside it, `axiom «Level» : Sort 1`, only names it
  let placed := fitting.filter (·.2)
  match (if placed.isEmpty then fitting else placed).map (·.1) with
  | [name] => Lean.Meta.mkConstWithFreshMVarLevels name
  | [] => throwError "the export holds no {wanted}"
  | names => throwError "the export holds several {wanted}: {names}"

open Lean Elab Command in
/-- `rests_on name` says which axioms a theorem uses, those of the export by their wax signature. -/
elab "rests_on " name:ident : command => do
  let theoremName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo name)
  let used := (← liftCoreM (collectAxioms theoremName)).toList.map fun
    | .str (.str .anonymous "Wax") own => withoutPlaces own
    | other => other.toString
  logInfo m!"{name.getId} rests on {if used.isEmpty then "nothing" else ", ".intercalate (used.toArray.qsort (· < ·)).toList}"
