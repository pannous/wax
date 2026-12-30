/- The loaded `wax verify`: the one instance the tool and its library are joined to has each function of the kernel where the tool has it, and its store does what they ask of a heap. -/
import shipped_began
import shipped_installed
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable (given : Nat → funcinst)
theorem shipped_runtime_compiles : compiles exported shipped.runtime.places shipped.runtime.entries = true :=
  compiles_in_parts 1 (by decide) shipped_runtime_compiles_looks (by decide +kernel) (one_part_more (fun _ below => absurd below (Nat.not_lt_zero _)) (by decide +kernel))
theorem shipped_serving (served : ToolServed given) : Serving (tool_store given) (tool_home given) (tool_module given) HOSTED shipped.program.places shipped.runtime.places shipped.runtime.entries where
  installs := tool_installed given
  begins := (tool_shown given).begins shipped_begins (tool_separated given (by computed)) (tool_memory given)
  own := shipped_told given served
  runs := shipped_runtime_told given served
  installed := shipped_runtime_installed given
  compiled := shipped_runtime_compiles
  alone := ⟨rfl, rfl⟩
  answered := Layout.answered_from (by decide +kernel)
  digits := Layout.digits_read_from (by decide +kernel)
  spellable := by decide +kernel
  compares _ is := let ⟨_, relayed, comparer⟩ := (shipped_comparer given _ is).relayed (tool_installed given); ⟨_, relayed, comparer.comparing (tool_installed given)⟩
rests_on shipped_serving
end Language.Wasm
