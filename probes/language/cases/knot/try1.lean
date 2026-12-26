import changing
namespace Language.Kernel
open Language.Forms
example (a b : String) (v w : Value) (state : State) (post : Post) (n : Nat) (objects : List Object) (is : state.objects = objects)
   (counts : ∀ now post, now.objects = objects → (Calls exported (key% "# (list<int>) -> int") [.object n] now post ↔ post (.value (.int 4)) now)) :
   Calls exported (key% "# (list<int>) -> int") [.object n] ((state.write a v).write b w) post := by
  have : ((state.write a v).write b w).objects = objects := by simp only [write_objects, is]
  simp only [↓counts, write_objects, is]
  trace_state
  sorry
