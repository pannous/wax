import making_all
import unwinding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
example (depth : Nat) (R x : Value) (state : State) (post : Post) : Calls (checking depth) (key% "contained (Making, Term) -> Term") [R, x] state (Right fun _ _ => True) := by
  refine Calls.right (function := function% "contained (Making, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  sorry
example (depth : Nat) (R x y : Value) (state : State) (post : Post) : Calls (checking depth) (key% "turned_back (Making, Turned, list<Term>) -> Term") [R, x, y] state (Right fun _ _ => True) := by
  refine Calls.right (function := function% "turned_back (Making, Turned, list<Term>) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  trace_state
  sorry
end Language.Kernel
