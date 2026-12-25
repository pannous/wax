/- The kernel's functions on levels and terms (wax/kernel/terms.wax), proven about the forms the compiler makes of them:
   `exported` is the program's forms as the emitter takes them. Levels and terms are the calculus's own trees below. -/
import forms_meet
import terms_forms
import names
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-! ### The keys of the exported program, by the words of its source -/

/-- The functions a form calls or holds. -/
partial def callees : Form → List String
  | .call key forms => key :: forms.flatMap callees
  | .function key _ => [key]
  | .block forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => forms.flatMap callees
  | .apply form forms | .fits form _ forms => callees form ++ forms.flatMap callees
  | .set _ form | .give form | .get form _ | .share _ form => callees form
  | .put a _ b | .count _ a b | .loop a b => callees a ++ callees b
  | .choose a b c => callees a ++ callees b ++ callees c
  | _ => []
/-- The one function of the program with this signature; of several, the one that the function `caller` calls. -/
def functionKey (program : Program) (signature : String) (caller : Option String := none) : Option String :=
  let named := fun signature => (program.functions.filter (withoutPlaces ·.key == signature)).map (·.key)
  let called := fun key => match caller with
    | some caller => (named caller).any fun caller => ((program.function caller).map (callees ·.body)).any (·.contains key)
    | none => true
  match (named signature).filter called with
  | [key] => some key
  | _ => none
partial def words : Form → List String
  | .case word parts => word :: parts.flatMap words
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms => forms.flatMap words
  | .set _ form | .give form | .get form _ | .share _ form | .count _ form _ => words form
  | .choose a b c => words a ++ words b ++ words c
  | .fits subject patterns results => words subject ++ patterns.flatMap asked ++ results.flatMap words
  | _ => []
where asked : Pattern → List String
  | .case word parts => word :: parts.flatMap asked
  | _ => []
/-- The one case of this name the program's forms speak of. -/
def caseKey (program : Program) (name : String) : Option String :=
  match (program.functions.flatMap (words ·.body)).eraseDups.filter (withoutPlaces · == name) with
  | [word] => some word
  | _ => none
/-- A key of `exported`, found when Lean reads the file: `key% "name (types) -> type"` a function's, `case% "Name"` a case's.
    Where several modules have the function, `∈ "signature"` names one that calls it. -/
syntax "key% " str (" ∈ " str)? : term
open Lean Elab Term in
def elabKey (signature : TSyntax `str) (caller : Option (TSyntax `str)) : TermElabM Expr := match functionKey exported signature.getString (caller.map (·.getString)) with
  | some key => return mkStrLit key
  | none => throwError "no one function {signature}"
elab_rules : term
  | `(key% $signature) => elabKey signature none
  | `(key% $signature ∈ $caller) => elabKey signature (some caller)
open Lean Elab Term in
elab "case% " name:str : term => match caseKey exported name.getString with
  | some key => return mkStrLit key
  | none => throwError "no one case {name}"

/-- The variables a form writes. -/
partial def written : Form → List String
  | .set key form => key :: written form
  | .count key a b => key :: written a ++ written b
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => forms.flatMap written
  | .give form | .get form _ | .share _ form => written form
  | .loop a b | .put a _ b => written a ++ written b
  | .choose a b c => written a ++ written b ++ written c
  | .apply form forms | .fits form _ forms => written form ++ forms.flatMap written
  | _ => []
/-- `variable% "name" ∈ "signature"`: the key of the one variable of this name in a function of `exported`;
    one the compiler made for a loop ends in a dot, `at·`. -/
syntax "variable% " str " ∈ " str (" ∈ " str)? : term
open Lean Elab Term in
def elabVariable (name signature : TSyntax `str) (caller : Option (TSyntax `str)) : TermElabM Expr := do
  let some function := (functionKey exported signature.getString (caller.map (·.getString))).bind exported.function | throwError "no one function {signature}"
  let named := (function.parameters ++ written function.body).eraseDups.filter fun key => withoutPlaces ((key.dropEndWhile Char.isDigit).toString) == name.getString
  let [key] := named | throwError "no one variable {name}: {named}"
  return mkStrLit key
elab_rules : term
  | `(variable% $name ∈ $signature) => elabVariable name signature none
  | `(variable% $name ∈ $signature ∈ $caller) => elabVariable name signature (some caller)

deriving instance Lean.ToExpr for Pattern
deriving instance Lean.ToExpr for Form
deriving instance Lean.ToExpr for Function
open Lean Elab Term in
/-- The function of `exported` with this signature, as it stands there. -/
elab "function% " signature:str : term => match (functionKey exported signature.getString).bind exported.function with
  | some function => return toExpr function
  | none => throwError "no one function {signature}"

/-! ### Levels -/

inductive Level where
  | zero
  | successor (of : Level)
  | max (left right : Level)
  | imax (left right : Level)
  | parameter (name : String)
deriving DecidableEq, Repr

/-- The value of wax that is this level. -/
def Level.held : Level → Value
  | .zero => .case (case% "Zero") []
  | .successor of => .case (case% "Successor") [of.held]
  | .max left right => .case (case% "Max") [left.held, right.held]
  | .imax left right => .case (case% "Imax") [left.held, right.held]
  | .parameter name => .case (case% "Parameter") [.text name]

theorem look_here {α : Type} {key : String} {value : α} {rest : List (String × α)} : ((key, value) :: rest).lookup key = some value := by simp [List.lookup]
theorem look_past {α : Type} {key other : String} {value : α} {rest : List (String × α)} (h : (key == other) = false) : ((other, value) :: rest).lookup key = rest.lookup key := by simp [List.lookup, h]

/-! A match's arms in turn: a case or a name is decided by the value's own form, a literal by a condition on it. -/
section
variable {program : Program} {patterns : List Pattern} {result yes no : Form} {results : List Form} {state : State} {post : Post}
theorem first_case {word : String} {parts : List Pattern} {value : Value} : doesFirst program (.case word parts :: patterns) (result :: results) value state post ↔
    (∀ held, (Pattern.case word parts).held value = some held → does program result (state.hold held) post) ∧
      ((Pattern.case word parts).held value = none → doesFirst program patterns results value state post) := by
  simp only [doesFirst]; split <;> simp_all
theorem first_any {value : Value} : doesFirst program (.any :: patterns) (result :: results) value state post ↔ does program result state post := by simp [doesFirst, Pattern.held, State.hold]
theorem first_name {key : String} {value : Value} : doesFirst program (.name key :: patterns) (result :: results) value state post ↔ does program result (state.write key value) post := by
  simp [doesFirst, Pattern.held, State.hold]
theorem on_value {next : Value → State → Prop} {value : Value} : Post.onValue next post (.value value) state ↔ next value state := .rfl
theorem on_given {next : Value → State → Prop} {value : Value} : Post.onValue next post (.given value) state ↔ post (.given value) state := .rfl
theorem on_raised {next : Value → State → Prop} {value : Value} : Post.onValue next post (.raised value) state ↔ post (.raised value) state := .rfl
theorem there {α : Type} {value : α} {next : α → Prop} : There (some value) next ↔ next value := .rfl
theorem chooses {truth : Bool} {left right : Prop} : Chooses left right (.truth truth) ↔ (truth = true → left) ∧ (truth = false → right) := .rfl
theorem held_case {word found : String} {parts : List Pattern} {values : List Value} : (Pattern.case word parts).held (.case found values) = if found = word then Pattern.allHeld parts values else none := by simp only [Pattern.held]
theorem held_name {key : String} {value : Value} : (Pattern.name key).held value = some [(key, value)] := by simp only [Pattern.held]
theorem held_any {value : Value} : Pattern.any.held value = some [] := by simp only [Pattern.held]
theorem all_held {pattern : Pattern} {value : Value} {values : List Value} : Pattern.allHeld (pattern :: patterns) (value :: values) =
    match pattern.held value, Pattern.allHeld patterns values with
    | some first, some more => some (first ++ more)
    | _, _ => none := by simp only [Pattern.allHeld]; rfl
theorem none_held : Pattern.allHeld [] [] = some [] := by simp only [Pattern.allHeld]
theorem called_value {value : Value} : called (.value value) = .value value := rfl
theorem called_given {value : Value} : called (.given value) = .value value := rfl
theorem called_raised {value : Value} : called (.raised value) = .raised value := rfl
theorem hold_done : state.hold [] = state := rfl
theorem hold_next {key : String} {value : Value} {rest : List (String × Value)} : state.hold ((key, value) :: rest) = (state.write key value).hold rest := rfl
theorem if_does {truth : Bool} : doesFirst program [.truth true, .truth false] [yes, no] (.truth truth) state post ↔
    (truth = true → does program yes state post) ∧ (truth = false → does program no state post) := by
  cases truth <;> simp [doesFirst, Pattern.held, State.hold]
end

/-- Computes what a body does down to its calls. -/
syntax "body_does" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| body_does [$more,*]) => `(tactic| simp [if_does, ↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓there, ↓chooses, ↓does, ↓doesAll, State.read, State.write, hold_done, hold_next, State.operate, operation, held_case, held_name, held_any, all_held, none_held, replaced, last, called_value, called_given, called_raised, look_here, look_past, -List.append_assoc, $more,*])
  | `(tactic| body_does) => `(tactic| body_does [])

abbrev Gives (program : Program) (key : String) (values : List Value) (value : Value) : Prop :=
  ∀ state, Calls program key values state (fun outcome after => outcome = .value value ∧ after = state)

/-- What it gives in every state, it gives a call from outside. -/
theorem Gives.run {program : Program} {key : String} {values : List Value} {value : Value} (h : Gives program key values value) : Runs program key values (.value value) := by
  obtain ⟨function, after, outcome, known, fits, ends, ended, is, _⟩ := h {}
  exact is ▸ runs_of_ends known fits ends ended
theorem Gives.calls {program : Program} {key : String} {values : List Value} {value : Value} (h : Gives program key values value) (state : State) (post : Post) :
    Calls program key values state post ↔ post (.value value) state := (h state).gives post

theorem same_texts (a b : String) : Gives exported (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := by
  intro state
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does

theorem level_same_there : exported.function (key% "level_same (Level, Level) -> bool") = some (function% "level_same (Level, Level) -> bool") := by rfl
set_option maxHeartbeats 2000000 in
/-- The kernel's comparison of two levels answers yes for equal levels alone. -/
theorem level_same_is (a b : Level) : Gives exported (key% "level_same (Level, Level) -> bool") [a.held, b.held] (.truth (a = b)) := by
  induction a generalizing b with
  | zero => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held]
  | parameter name => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(same_texts name _).calls]
  | successor of ih => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(ih _).calls]
  | max left right hl hr => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(hl _).calls, ↓(hr _).calls]; exact ⟨fun is _ => is, fun no is => absurd is no⟩
  | imax left right hl hr => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(hl _).calls, ↓(hr _).calls]; exact ⟨fun is _ => is, fun no is => absurd is no⟩
end Language.Kernel
