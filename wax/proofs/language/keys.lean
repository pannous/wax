/- Names for what an exported program holds, found when Lean reads the file that uses them. -/
import forms
import names
namespace Language.Forms

/-! ### The keys of the exported program, by the words of its source -/

/-- The forms a form is made of. -/
def Form.made_of : Form → List Form
  | .call _ forms | .block forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => forms
  | .apply form forms | .fits form _ forms | .sifts form _ forms => form :: forms
  | .set _ form | .give form | .get form _ | .share _ form | .kept _ form => [form]
  | .put a _ b | .count _ a b | .loop a b | .tried a _ b => [a, b]
  | .choose a b c => [a, b, c]
  | _ => []
/-- A form and every form in it, but for calls of these functions and what they are given. -/
partial def Form.inside (form : Form) (without : List String := []) : List Form := match form with
  | .call key _ => if without.contains key then [] else form :: form.made_of.flatMap (·.inside without)
  | _ => form :: form.made_of.flatMap (·.inside without)
/-- The functions a form calls or holds. -/
def called_in (forms : List Form) : List String := forms.filterMap fun | .call key _ | .function key _ => some key | _ => none
def callees (form : Form) : List String := called_in form.inside
/-- What the source calls the function of this key, with its types: a key is short, `titles` has each function's whole name. -/
def titled (titles : List (String × String)) (key : String) : String := withoutPlaces ((titles.lookup key).getD key)
/-- The one function of the program with this signature; of several, the one that the function `caller` calls. -/
def functionKey (titles : List (String × String)) (program : Program) (signature : String) (caller : Option String := none) : Option String :=
  let named := fun signature => (titles.filter (withoutPlaces ·.2 == signature)).map (·.1)
  let called := fun key => match caller with
    | some caller => (named caller).any fun caller => ((program.function caller).map (callees ·.body)).any (·.contains key)
    | none => true
  match (named signature).filter called with
  | [key] => some key
  | _ => none
partial def words : Form → List String
  | .case word parts => word :: parts.flatMap words
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms => forms.flatMap words
  | .set _ form | .give form | .get form _ | .share _ form | .kept _ form | .count _ form _ => words form
  | .tried a _ b => words a ++ words b
  | .choose a b c => words a ++ words b ++ words c
  | .fits subject patterns results => words subject ++ patterns.flatMap asked ++ results.flatMap words
  | .sifts subject sieves results => words subject ++ sieves.flatMap sieved ++ results.flatMap words
  | _ => []
where
  asked : Pattern → List String
    | .case word parts => word :: parts.flatMap asked
    | _ => []
  sieved : Sieve → List String
    | .whole pattern => asked pattern
    | .case word _ parts => word :: parts.flatMap sieved
    | .list before _ after => (before ++ after).flatMap sieved
/-- The one case of this name the program's forms speak of. -/
def caseKey (program : Program) (name : String) : Option String :=
  match (program.functions.flatMap (words ·.body)).eraseDups.filter (withoutPlaces · == name) with
  | [word] => some word
  | _ => none
open Lean Elab Term in
/-- The program whose forms the file that speaks of its keys has read. -/
def exportedProgram : TermElabM Program := do unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst `Language.Forms.exported)
open Lean Elab Term in
def exportedTitles : TermElabM (List (String × String)) := do
  unsafe Meta.evalExpr (List (String × String)) (toTypeExpr (List (String × String))) (mkConst `Language.Forms.exported_titles)
/-- A key of `exported`, found when Lean reads the file: `key% "name (types) -> type"` a function's, `case% "Name"` a case's.
    Where several modules have the function, `∈ "signature"` names one that calls it. -/
syntax "key% " str (" ∈ " str)? : term
open Lean Elab Term in
def elabKey (signature : TSyntax `str) (caller : Option (TSyntax `str)) : TermElabM Expr := do match functionKey (← exportedTitles) (← exportedProgram) signature.getString (caller.map (·.getString)) with
  | some key => return mkStrLit key
  | none => throwError "no one function {signature}"
elab_rules : term
  | `(key% $signature) => elabKey signature none
  | `(key% $signature ∈ $caller) => elabKey signature (some caller)
open Lean Elab Term in
elab "case% " name:str : term => do match caseKey (← exportedProgram) name.getString with
  | some key => return mkStrLit key
  | none => throwError "no one case {name}"

/-- The variables a form writes. -/
partial def written : Form → List String
  | .set key form => key :: written form
  | .count key a b => key :: written a ++ written b
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => forms.flatMap written
  | .give form | .get form _ | .share _ form | .kept _ form => written form
  | .loop a b | .put a _ b => written a ++ written b
  | .tried a key b => key :: written a ++ written b
  | .choose a b c => written a ++ written b ++ written c
  | .apply form forms | .fits form _ forms | .sifts form _ forms => written form ++ forms.flatMap written
  | _ => []
/-- `variable% "name" ∈ "signature"`: the key of the one variable of this name in a function of `exported`;
    one the compiler made for a loop ends in a dot, `at·`. Of several of this name `variable% "at·" 2` is the second written. -/
syntax "variable% " str (num)? " ∈ " str (" ∈ " str)? : term
open Lean Elab Term in
def elabVariable (name signature : TSyntax `str) (place : Option (TSyntax `num)) (caller : Option (TSyntax `str)) : TermElabM Expr := do
  let exported ← exportedProgram
  let some function := (functionKey (← exportedTitles) exported signature.getString (caller.map (·.getString))).bind exported.function | throwError "no one function {signature}"
  let named := (function.parameters ++ written function.body).eraseDups.filter fun key => withoutPlaces ((key.dropEndWhile Char.isDigit).toString) == name.getString
  let some key := (match place with | some place => named[place.getNat - 1]? | none => if let [key] := named then some key else none) | throwError "no one variable {name}: {named}"
  return mkStrLit key
elab_rules : term
  | `(variable% $name $[$place]? ∈ $signature) => elabVariable name signature place none
  | `(variable% $name $[$place]? ∈ $signature ∈ $caller) => elabVariable name signature place (some caller)

deriving instance Lean.ToExpr for Pattern
deriving instance Lean.ToExpr for Sieve
deriving instance Lean.ToExpr for Form
deriving instance Lean.ToExpr for Function
open Lean Elab Term in
/-- The function of `exported` with this signature, as it stands there. -/
elab "function% " signature:str : term => do
  let exported ← exportedProgram
  match (functionKey (← exportedTitles) exported signature.getString).bind exported.function with
  | some function => return toExpr function
  | none => throwError "no one function {signature}"

open Lean Elab Tactic Meta in
/-- An equation whose sides compute to one value, left to Lean's kernel. -/
elab "computes" : tactic => do
  let goal ← getMainGoal
  let some (_, left, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "no equation"
  goal.assign (← mkEqRefl left)
end Language.Forms
