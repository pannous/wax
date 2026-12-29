/- What a run of a function's forms gives is what the kernel's own definition of the function gives, which the laws of its program speak of. -/
import integers
import arms
import whenever
import by_definition
import marks
open Language.Forms Language.Kernel
open Wax (toInt truth)
namespace Language.Defined
set_option maxRecDepth 100000

/-- The value of the running program that is this one, for a type of wax's kernel. -/
class Shown (α : Type) where
  value : α → Value
export Shown (value)
instance : Shown Wax.int := ⟨fun n => .int (toInt n)⟩
instance : Shown Wax.bool := ⟨fun t => .truth (truth t)⟩
instance : Shown String := ⟨.text⟩
theorem number_shown (n : Int) (k : Wax.int) (h : toInt k = n) : Value.int n = value k := by subst h; rfl
theorem yes_shown : Value.truth true = value Wax.bool.yes := rfl

/-- A choice by a truth of the kernel's. -/
theorem chooses_shown {l r : Prop} (t : Wax.bool) : Chooses l r (value t) ↔ (t = .yes → l) ∧ (t = .no → r) := by cases t <;> simp [value, Chooses, truth]

/-- Every function of the program. -/
noncomputable abbrev everything : List String := exported.functions.map (·.key)
/-- The program with every run followed so deep. -/
noncomputable abbrev upto (depth : Nat) : Program := exported.followed everything depth
theorem operates_upto {depth : Nat} {state : State} {name : String} {values : List Value} : (upto depth).operate state name values = state.operate name values := rfl
theorem refuses_upto {depth : Nat} {key : String} : (upto depth).refuses key = false := rfl
/-- Each call of it that ends in a value gives this one and changes nothing. -/
abbrev Agrees (depth : Nat) (key : String) (values : List Value) (given : Value) : Prop :=
  ∀ state, Calls (upto depth) key values state (Right fun value after => value = given ∧ after = state)
/-- What the body of one is to end in. -/
def Gave (given : Value) (state : State) : Post := Ending (fun value after => value = given ∧ after = state) state.locals
theorem Gave.easy {given : Value} {state : State} : (Gave given state).easy := Ending.easy _ _
section
variable {given value : Value} {state after : State}
@[held] theorem gave_value : Gave given state (.value value) after ↔ value = given ∧ { after with locals := state.locals } = state := .rfl
@[held] theorem gave_given : Gave given state (.given value) after ↔ value = given ∧ { after with locals := state.locals } = state := .rfl
@[held] theorem gave_raised : Gave given state (.raised value) after := trivial
@[held] theorem gave_stopped {why : String} : Gave given state (.stopped why) after := trivial
@[held] theorem gave_stuck {why : String} : Gave given state (.stuck why) after := trivial
end
theorem Agrees.calls {depth : Nat} {key : String} {values : List Value} {given : Value} (h : Agrees depth key values given) {state : State} {post : Post} (easy : post.easy)
    (holds : post (.value given) state) : Calls (upto depth) key values state post := by
  rcases h state with far | ⟨function, after, outcome, known, fits, ends, ended, is⟩
  · exact .inl far
  · refine .inr ⟨function, after, outcome, known, fits, ends, ended, ?_⟩
    generalize called outcome = outcome at is
    cases outcome <;> first | (obtain ⟨rfl, same⟩ := is; rw [same]; exact holds) | exact easy _ _ trivial | exact is.elim
/-- A finished run from outside. -/
theorem Agrees.runs {key : String} {values : List Value} {given value : Value} (h : ∀ depth, Agrees depth key values given) {before after : State}
    (run : Runs exported before key values after (.value value)) : value = given ∧ after = before := Calls.finished (fun depth => h depth before) run
/-- From its body, the calls inside at the depth before. -/
theorem Agrees.of_body {depth : Nat} {key : String} {function : Function} {values : List Value} {given : Value} (inside : everything.contains key = true) (known : exported.function key = some function)
    (fits : function.parameters.length = values.length) (h : ∀ before, depth = before + 1 → ∀ state : State, does (upto before) function.body { state with locals := function.parameters.zip values } (Gave given state)) :
    Agrees depth key values given := fun state => .of_inside (List.contains_iff_mem.mp inside) known fits fun before is => by
  have same : (fun outcome after => called outcome ≠ .deeper ∧ Right (fun value after => value = given ∧ after = state) (called outcome) { after with locals := state.locals }) = Gave given state := by
    funext outcome after; cases outcome <;> simp [called, Right, Gave, Ending]
  rw [same]; exact h before is state

/-- A call by the body of its function, the calls inside at the depth before. -/
theorem calls_by_body {depth : Nat} {key : String} {values : List Value} {state : State} {function : Function} (inside : everything.contains key = true) (known : exported.function key = some function)
    (fits : function.parameters.length = values.length) {post : Post} (h : ∀ before, depth = before + 1 → does (upto before) function.body { state with locals := function.parameters.zip values }
      (fun outcome after => called outcome ≠ .deeper ∧ post (called outcome) { after with locals := state.locals })) : Calls (upto depth) key values state post :=
  .of_inside (List.contains_iff_mem.mp inside) known fits h

/-! What waits for a truth of the kernel's: a pattern that is a literal, an operation that stops for some values. -/
/-- Whether a literal is what it is compared with. -/
def tested (is : Wax.bool) : Option (List (String × Value)) := if truth is then some [] else none
@[held] theorem tested_yes : tested .yes = some [] := rfl
@[held] theorem tested_no : tested .no = none := rfl
/-- What it stops with where this is so. -/
def stopping (is : Wax.bool) (why : String) (value : Value) : Outcome := if truth is then .stopped why else .value value
@[held] theorem stopping_yes {why : String} {value : Value} : stopping .yes why value = .stopped why := rfl
@[held] theorem stopping_no {why : String} {value : Value} : stopping .no why value = .value value := rfl
@[held] theorem first_number {program : Program} {n : Int} {patterns : List Pattern} {result : Form} {results : List Form} {value : Value} {state : State} {post : Post} :
    doesFirst program (.number n :: patterns) (result :: results) value state post ↔
    (∀ held, (Pattern.number n).held value = some held → does program result (state.hold held) post) ∧ ((Pattern.number n).held value = none → doesFirst program patterns results value state post) := by
  simp only [doesFirst]; split <;> simp_all
@[held] theorem first_text {program : Program} {t : String} {patterns : List Pattern} {result : Form} {results : List Form} {value : Value} {state : State} {post : Post} :
    doesFirst program (.text t :: patterns) (result :: results) value state post ↔
    (∀ held, (Pattern.text t).held value = some held → does program result (state.hold held) post) ∧ ((Pattern.text t).held value = none → doesFirst program patterns results value state post) := by
  simp only [doesFirst]; split <;> simp_all

open Lean Meta Elab Term in
/-- `shown% "Type"`: each case of an enum of the program as the value it is when the program runs. -/
elab "shown% " name:str : term => do
  let type ← elabTerm (← `(wax $name)) none
  let .const typeName _ := type | throwError "no type"
  let info ← getConstInfoInduct typeName
  let words ← unsafe Meta.evalExpr (List Language.Forms.Case) (mkApp (mkConst ``List [0]) (mkConst ``Language.Forms.Case)) (mkConst `Language.Forms.exported_cases)
  let mut minors : Array Expr := #[]
  for constructor in info.ctors do
    let some word := words.find? (fun case => withoutPlaces case.key == constructor.getString! && case.enum == name.getString) | throwError "no case {constructor}"
    minors := minors.push (← forallTelescope (← getConstInfoCtor constructor).type fun fields _ => do
      let own ← fields.filterM fun field => return (← inferType field) == type
      withLocalDeclsD (← own.mapIdxM fun at_ _ => return ((`below).appendIndexAfter at_, fun _ => return mkConst ``Value)) fun below => do
        let mut parts : List Expr := []
        let mut at_ := 0
        for field in fields do
          if own.contains field then parts := parts ++ [below[at_]!]; at_ := at_ + 1
          else parts := parts ++ [← mkAppM ``Shown.value #[field]]
        mkLambdaFVars (fields ++ below) (← mkAppM ``Value.case #[mkStrLit word.key, ← mkListLit (mkConst ``Value) parts]))
  withLocalDeclD `of type fun of => do
    let motive := Expr.lam `of type (mkConst ``Value) .default
    mkLambdaFVars #[of] (mkAppN (mkConst (mkRecName typeName) [1]) (#[motive] ++ minors ++ #[of]))
end Language.Defined
