/- A function's body taken statement by statement, each a theorem of its own: what comes next is given to it. -/
import changing
import terms_forms
import keys
namespace Language.Kernel
open Language.Forms

open Lean Elab Term in
/-- `statement% 2 ∈ "signature"`: the statement at this place, from 0, of the body of a function of `exported`; `statement% 2 1` its part at the place 1, an argument where it is a call. -/
elab "statement% " places:num+ " ∈ " signature:str : term => do
  let exported ← exportedProgram
  let some function := (functionKey (← exportedTitles) exported signature.getString).bind exported.function | throwError "no one function {signature}"
  let part (form : Form) (place : TSyntax `num) : TermElabM Form := match form with
    | .block forms | .call _ forms => match forms[place.getNat]? with
      | some form => return form
      | none => throwErrorAt place "it has {forms.length} parts"
    | _ => throwErrorAt place "it is one form"
  return toExpr (← places.foldlM part function.body)
/-- What comes after a statement may be left open where failures are allowed there. -/
macro_rules
  | `(tactic| easily) => `(tactic| repeat first | assumption | exact Ending.easy _ _ | exact Right.easy _ | refine Post.onValue_easy ?_ | refine Rounds.easy ?_)
theorem block_starts {program : Program} {statements : List Form} {state : State} {post : Post} (h : doesAll program statements state (fun values state => post (.value (last values)) state) post) : does program (.block statements) state post := by
  unfold does; exact h
theorem statement_first {program : Program} {statement : Form} {statements : List Form} {state : State} {next : List Value → State → Prop} {post : Post}
    (h : does program statement state (.onValue (fun value state => doesAll program statements state (fun values => next (value :: values)) post) post)) : doesAll program (statement :: statements) state next post := by
  unfold doesAll; exact h
/-- Goes on after such a call as `Calls.onward`, in any program. -/
theorem _root_.Language.Forms.Calls.passes {program : Program} {key : String} {values : List Value} {state : State} {gives : Value → State → Prop} {post : Post} {held : List (String × Value)} (h : Calls program key values state (Right gives) held) (easy : post.easy)
    (goes : ∀ value after, gives value after → post (.value value) after) : Calls program key values state post held := by
  refine h.then fun outcome after is => ?_
  cases outcome <;> first | exact goes _ _ is | exact easy _ _ trivial | exact is.elim
/-- A call's arguments, each taken by itself. -/
theorem call_starts {program : Program} {key : String} {arguments : List Form} {state : State} {post : Post} (goes : program.refuses key = false) (h : doesAll program arguments state (fun values state => Calls program key values state post) post) : does program (.call key arguments) state post := by
  unfold does; rw [ite_eq_right (by simp [goes])]; exact h
example : (statement% 13 11 ∈ "inductive_checked (Environment, InductiveBlock, list<Term>) -> InductiveFacts") = .listed [] := rfl
end Language.Kernel
