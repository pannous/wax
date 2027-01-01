/- The kernel's functions on levels and terms (wax/kernel/terms.wax), proven about the forms the compiler makes of them:
   `exported` is the program's forms as the emitter takes them. Levels and terms are the calculus's own trees below. -/
import arms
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

theorem same_texts_on (room : Room) (a b : String) : Gives (on room) (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := by
  intro state
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  cases room <;> body_does [operates_on, outgrown_on, State.outgrown, inside]
theorem same_texts (a b : String) : Gives exported (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := same_texts_on .endless a b

variable {room : Room}
theorem level_same_there : (on room).function (key% "level_same (Level, Level) -> bool") = some (function% "level_same (Level, Level) -> bool") := by known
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
