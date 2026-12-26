/- The kernel's functions on levels and terms (wax/kernel/terms.wax), proven about the forms the compiler makes of them:
   `exported` is the program's forms as the emitter takes them. Levels and terms are the calculus's own trees below. -/
import forms_meet
import keys
import terms_forms
import names
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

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

/-- The forms alone say what each operation gives, however large. -/
theorem operates_all {state : State} {name : String} {values : List Value} : exported.operate state name values = state.operate name values := rfl
theorem refuses_none {room : Room} {key : String} : Program.refuses { exported with room } key = false := rfl
theorem refuses_never {key : String} : exported.refuses key = false := rfl
/-- Computes what a body does down to its calls. -/
syntax "body_does" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| body_does [$more,*]) => `(tactic| simp [if_does, ↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓there, ↓chooses, ↓does, ↓doesAll, State.read, State.write, hold_done, hold_next, State.operate, outside, operation, operates_all, refuses_none, refuses_never, Bool.false_eq_true, ↓reduceIte, held_case, held_name, held_any, all_held, none_held, replaced, last, called_value, called_given, called_raised, look_here, look_past, -List.append_assoc, $more,*])
  | `(tactic| body_does) => `(tactic| body_does [])

abbrev Gives (program : Program) (key : String) (values : List Value) (value : Value) : Prop :=
  ∀ state, Calls program key values state (fun outcome after => outcome = .value value ∧ after = state)

/-- What it gives in every state, it gives a call from outside, which changes nothing. -/
theorem Gives.run {program : Program} {before : State} {key : String} {values : List Value} {value : Value} (h : Gives program key values value) (whole : program.reach = none := by rfl) : Runs program before key values before (.value value) := by
  obtain ⟨function, after, outcome, known, fits, ends, ended, is, same⟩ := (h before).ends whole
  have run := runs_of_ends known fits ends ended
  rwa [is, same] at run
theorem Gives.calls {program : Program} {key : String} {values : List Value} {value : Value} (h : Gives program key values value) (state : State) (post : Post) (whole : program.reach = none := by rfl) :
    Calls program key values state post ↔ post (.value value) state := (h state).gives post whole

/-- The program in this much room. -/
abbrev on (room : Room) : Program := { exported with room }
theorem operates_on {room : Room} {state : State} {name : String} {values : List Value} :
    (on room).operate state name values = if (on room).outgrown state name values then (state, .stuck unsaid) else state.operate name values := rfl
theorem outgrown_on {room : Room} {state : State} {name : String} {values : List Value} : (on room).outgrown state name values = match room with
    | .endless => false
    | .machine kept => state.outgrown name values || !(inside name values || keeps kept name (state.operate name values).2)
    | .words => state.outgrown name values || !inside name values := rfl
theorem same_texts_on (room : Room) (a b : String) : Gives (on room) (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := by
  intro state
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  cases room <;> body_does [operates_on, outgrown_on, State.outgrown, inside]
theorem same_texts (a b : String) : Gives exported (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := same_texts_on .endless a b

variable {room : Room}
theorem level_same_there : (on room).function (key% "level_same (Level, Level) -> bool") = some (function% "level_same (Level, Level) -> bool") := by rfl
set_option maxHeartbeats 2000000 in
/-- The kernel's comparison of two levels answers yes for equal levels alone. -/
theorem level_same_on (a b : Level) : Gives (on room) (key% "level_same (Level, Level) -> bool") [a.held, b.held] (.truth (a = b)) := by
  induction a generalizing b with
  | zero => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held]
  | parameter name => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(same_texts_on room name _).calls]
  | successor of ih => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(ih _).calls]
  | max left right hl hr => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(hl _).calls, ↓(hr _).calls]; exact ⟨fun is _ => is, fun no is => absurd is no⟩
  | imax left right hl hr => intro state; refine .of_does level_same_there rfl ?_; cases b <;> body_does [Level.held, ↓(hl _).calls, ↓(hr _).calls]; exact ⟨fun is _ => is, fun no is => absurd is no⟩
theorem level_same_is (a b : Level) : Gives exported (key% "level_same (Level, Level) -> bool") [a.held, b.held] (.truth (a = b)) := level_same_on (room := .endless) a b
end Language.Kernel
