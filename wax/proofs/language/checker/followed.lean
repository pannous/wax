/- The checker as its proof follows it: of a run that goes on for ever, or fails, nothing is asked; of one that gives a value, what value. -/
import refused
import rounds
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- What only fails. -/
def refusing : List String := [key% "refused (text, text) -> never", key% "raise (text) -> never"]
/-- The functions a form calls on its way to a value. -/
partial def onward (refusing : List String) : Form → List String
  | .call key forms => if refusing.contains key then [] else key :: forms.flatMap (onward refusing)
  | .function key _ => [key]
  | .block forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => forms.flatMap (onward refusing)
  | .apply form forms | .fits form _ forms => onward refusing form ++ forms.flatMap (onward refusing)
  | .set _ form | .give form | .get form _ | .share _ form | .kept _ form => onward refusing form
  | .put a _ b | .count _ a b | .loop a b | .tried a _ b => onward refusing a ++ onward refusing b
  | .choose a b c => onward refusing a ++ onward refusing b ++ onward refusing c
  | _ => []
/-- These functions, and all that come to one of them. -/
partial def comingTo (program : Program) (refusing : List String) (first : List String) : List String :=
  let calls := program.functions.map fun function => (function.key, onward refusing function.body)
  let rec grown (found : List String) : List String :=
    let more := calls.filterMap fun (key, called) => if !found.contains key && called.any found.contains then some key else none
    if more.isEmpty then found else grown (found ++ more)
  grown first
open Lean Elab Term in
/-- The keys `comingTo` finds, as this file is read: the functions of `exported` that start so, and all that come to them. -/
elab "coming_to% " names:str* : term => do
  let program ← exportedProgram
  let refusing ← unsafe Meta.evalExpr (List String) (toTypeExpr (List String)) (mkConst ``refusing)
  let starts := names.toList.map (·.getString ++ " (")
  let first := ((← exportedTitles).filter fun (_, title) => starts.any fun start => (withoutPlaces title).startsWith start).map (·.1)
  return toExpr (comingTo program refusing first)
/-- The functions that ask another one they are given, most of each item: the kernel gives them its own comparisons, which may go on for ever, so what they come to is followed too. They end where what they ask ends, and other functions call them as before. One more prints a term where it refuses, which need not end. -/
def asking : List String := [key% "pairwise (list<Term>, list<Term>, (Term, Term) -> bool) -> bool", key% "λ (fn λ<(Term, Term) -> bool, list<Term>, list<Term>>, int) -> bool" ∈ "pairwise (list<Term>, list<Term>, (Term, Term) -> bool) -> bool",
  key% "pairwise (list<Level>, list<Level>, (Level, Level) -> bool) -> bool", key% "λ (fn λ<(Level, Level) -> bool, list<Level>, list<Level>>, int) -> bool" ∈ "pairwise (list<Level>, list<Level>, (Level, Level) -> bool) -> bool",
  key% "all (list<int>, (int) -> bool) -> bool", key% "λ (fn λ<(int) -> bool>, int) -> bool" ∈ "all (list<int>, (int) -> bool) -> bool", key% "index_where (list<int>, (int) -> bool) -> position",
  key% "both_ways (Checker, Term, Term, Comparer?, (Checker, Term, Term, Comparer?) -> bool) -> bool", key% "fold (list<Term>, Checked, (Checked, Term) -> Checked) -> Checked", key% "flat_map (list<Term>, (Term) -> list<Term>) -> list<Term>", key% "flat_map (list<Term>, (Term) -> list<int>) -> list<int>", key% "flat_map (list<int>, (int) -> list<int>) -> list<int>",
  key% "index_where (list<Term>, (Term) -> bool) -> position",
  key% "any (list<Term>, (Term) -> bool) -> bool", key% "any (list<int>, (int) -> bool) -> bool",
  key% "filter (list<int>, (int) -> bool) -> list<int>",
  key% "parameters_entered (Checker, InductiveBlock) -> list<Term>",
  key% "declared_together (Environment, list<text>, (list<int>) -> list<Declaration>, (Declaration, int) -> int, bool) -> list<Declaration>",
  key% "map (list<BlockType>, (BlockType) -> BlockType) -> list<BlockType>",
  key% "map (list<int>, (int) -> list<CaseFacts>) -> list<list<CaseFacts>>",
  key% "map (list<CaseMade>, (CaseMade) -> Term) -> list<Term>",
  key% "map (list<Term>, (Term) -> Term) -> list<Term>",
  key% "map (list<text>, (text) -> Term) -> list<Term>",
  key% "map (list<int>, (int) -> text) -> list<text>",
  key% "map (list<WrittenCase>, (WrittenCase) -> CaseFacts) -> list<CaseFacts>",
  key% "map (list<WrittenCase>, (WrittenCase) -> WrittenCase) -> list<WrittenCase>",
  key% "map (list<int>, (int) -> CaseMade) -> list<CaseMade>",
  key% "map (list<int>, (int) -> Declaration) -> list<Declaration>",
  key% "map (list<int>, (int) -> Induction) -> list<Induction>",
  key% "map (list<int>, (int) -> WrittenCase) -> list<WrittenCase>",
  key% "map (list<int>, (int) -> list<CaseMade>) -> list<list<CaseMade>>",
  key% "rebuilt (Checker, Term, (Term) -> Term) -> Term",
  key% "rebuilt (Term, (Term) -> Term, (text, Term, Term) -> Term) -> Term", key% "body_read (Checker, text, Term, Term, (Term) -> Term) -> Term",
  key% "λ (fn λ<Checker, (Term) -> Term>, text, Term, Term) -> Term" ∈ "rebuilt (Checker, Term, (Term) -> Term) -> Term",
  key% "kept_if_given (Environment, () -> InductiveFacts?) -> InductiveFacts?",
  key% "kept_if_given (Environment, () -> list<Declaration>?) -> list<Declaration>?"]
/-- The functions whose runs may go on for ever, those that look a key up in a map or put it there, those that compute a term and the one that splits a level's parameters, and the ones that may refuse. -/
def endless : List String := (coming_to% "key_place" "key_slotted" "deeper" "stepped" "declaration_of" "sort_level" "levels_declared" "hypothesis_of" "numeral_rule" "quoted_rule" "level_at_most") ++ asking
/-- Their names as numbers, so that a call of another function is told from theirs at once. -/
theorem endless_packed : Packed endless (numbers_of% endless) := ⟨letters_of% endless, by computes, by computes⟩
theorem stays_outside (letters : List Char) (key : String) (is : String.ofList letters = key) (no : (numbers_of% endless).all (fun number => !number.beq (packed letters)) = true) : endless.contains key = false := endless_packed.outside letters is no
/-- The checker, followed so deep. -/
abbrev checking (depth : Nat) : Program := exported.followed endless depth refusing

section
variable {depth : Nat} {key : String} {values : List Value} {state : State} {post : Post} {held : List (String × Value)}
/-- A function that ends is called in the followed checker as in the program. -/
theorem ends_as_before (other : endless.contains key = false) : Calls (checking depth) key values state post held ↔ Calls exported key values state post held :=
  followed_calls (by simpa using other)
theorem operates_followed {name : String} : (checking depth).operate state name values = state.operate name values := rfl

theorem raises_never {arguments : List Form} (inner : allInner arguments = true) : Never (checking depth) (key% "raise (text) -> never") arguments := by
  refine .of_body (function := function% "raise (text) -> never") (by known) inner fun state after outcome ends => ?_
  obtain ⟨over, depth, ran⟩ := ends
  rcases depth with _ | _ | depth
  · simp only [run] at ran; cases ran; exact absurd rfl over
  · simp only [run, runAll] at ran; cases ran; exact absurd rfl over
  · simp only [run, runAll] at ran
    generalize state.read _ = found at ran
    rcases found with _ | value
    · cases ran; trivial
    · cases value <;> (cases ran; trivial)
theorem refused_never {arguments : List Form} (inner : allInner arguments = true) : Never (checking depth) (key% "refused (text, text) -> never") arguments :=
  .of_body (function := function% "refused (text, text) -> never") (by known) inner fun state after outcome ends => raises_never (by rfl) state after outcome ends
end

/-- What a function of the checker does where it comes to a value; that it may fail, or go on for ever, is allowed. -/
def Right (gives : Value → State → Prop) : Post := fun outcome after => match outcome with
  | .value value => gives value after
  | .raised _ | .stopped _ | .stuck _ => True
  | _ => False
/-- The same said of its body, which may also return. -/
def Ending (gives : Value → State → Prop) (locals : List (String × Value)) : Post := fun outcome after => match outcome with
  | .value value | .given value => gives value { after with locals }
  | .deeper => False
  | _ => True
theorem Right.easy (gives : Value → State → Prop) : (Right gives).easy := by intro outcome state; cases outcome <;> simp [Outcome.fails, Right]
theorem Ending.easy (gives : Value → State → Prop) (locals : List (String × Value)) : (Ending gives locals).easy := by intro outcome state; cases outcome <;> simp [Outcome.fails, Ending]
theorem _root_.Language.Forms.Post.onValue_easy {next : Value → State → Prop} {post : Post} (h : post.easy) : (Post.onValue next post).easy := by
  intro outcome state fails; cases outcome <;> first | exact h _ _ fails | exact fails.elim
theorem Rounds.easy {more : State → Prop} {post : Post} (h : post.easy) : (Rounds more post).easy := by
  intro outcome state fails; cases outcome <;> first | exact h _ _ fails | exact fails.elim

/-- A function of the followed checker, from its body with every call inside followed one less deep. -/
theorem Calls.right {depth : Nat} {key : String} {function : Function} {values : List Value} {state : State} {gives : Value → State → Prop} {held : List (String × Value)}
    (inside : endless.contains key = true) (known : exported.function key = some function) (fits : function.parameters.length = values.length)
    (h : ∀ before, depth = before + 1 → does (checking before) function.body { state with locals := held ++ function.parameters.zip values } (Ending gives state.locals)) :
    Calls (checking depth) key values state (Right gives) held := by
  refine .of_inside (by simpa using inside) known fits fun before is => ?_
  have same : (fun outcome after => called outcome ≠ .deeper ∧ Right gives (called outcome) { after with locals := state.locals }) = Ending gives state.locals := by
    funext outcome after; cases outcome <;> simp [called, Right, Ending]
  rw [same]; exact h before is
/-- Goes on after such a call. -/
theorem Calls.onward {depth : Nat} {key : String} {values : List Value} {state : State} {gives : Value → State → Prop} {post : Post} {held : List (String × Value)}
    (h : Calls (checking depth) key values state (Right gives) held) (easy : post.easy) (goes : ∀ value after, gives value after → post (.value value) after) :
    Calls (checking depth) key values state post held := by
  refine h.then fun outcome after is => ?_
  cases outcome <;> first | exact goes _ _ is | exact easy _ _ trivial | exact is.elim
rests_on refused_never
end Language.Kernel
