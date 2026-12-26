/- The last call of a body, whatever is left to do with what it gives. -/
import changing
namespace Language.Kernel
open Language.Forms
/-- Goes past a body's last call by what it gives. -/
macro "ending " call:term : tactic => `(tactic| first | refine Calls.ends_so $call ?_ | ((onward $call); simp only [doesAll, last, on_ending, on_value]))
end Language.Kernel
