/- Each function the checker's forms were read against is the function the loaded `wax verify` has at that place. -/
import shipped_helpers
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)
theorem shipped_installed : Installed (tool_store given).FUNCS (tool_home given) shipped.program.entries := entries_installed (tool_installed given) (by computed) (by computed)
theorem shipped_runtime_installed : Installed (tool_store given).FUNCS (tool_home given) shipped.runtime.entries := entries_installed (tool_installed given) (by computed) (by computed)
rests_on shipped_installed
rests_on shipped_runtime_installed
end Language.Wasm
