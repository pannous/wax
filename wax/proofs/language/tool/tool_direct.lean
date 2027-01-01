/- Neither instance of the loaded `wax verify` hands on a call through a word it computes: each last call names its function, goes through the table or through a reference of a type of its own. -/
import tool_home
namespace Language.Wasm
open _root_.Wasm Lean
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
/-- A check of each item of a list, computed in so many theorems: what the kernel remembers of all of them at once takes too much room. -/
macro "computed_in " count:num &" parts" : tactic => do
  let every ← (Array.range count.getNat).foldlM (init := ← `(fun _ below => absurd below (Nat.not_lt_zero _))) fun before _ => `(one_part_more $before (by computed))
  `(tactic| exact all_in_parts (count := $count) (by decide) $every)
theorem library_direct : library.whole.funcs.all (direct ·.body) = true := by computed_in 16 parts
theorem tool_own_direct : tool.whole.funcs.all (direct ·.body) = true := by computed_in 32 parts
/-- So it is of the store with both, where the host's functions are the host's own. -/
theorem tool_direct {given : Nat → funcinst} (host : ∀ x, (given x).CODE = .host ()) : Direct (tool_left given).1 :=
  direct_left (s := (library_left given).1) (module := tool.whole)
    (direct_left (s := library_host given) (module := library.whole) (direct_hosted fun f among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact host _) library_direct) tool_own_direct
rests_on tool_direct
end Language.Wasm
