/- `wax verify` as its file holds it, and what it is given by the library it is linked with. -/
import library_loaded
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
whole_module tool "verify.wasm"
module_remains tool.remains "verify.wasm" after "library.wasm" of HOSTED
variable (given : Nat → funcinst)
theorem tool_types : types_right tool.whole.types = true := by computed
theorem tool_given : brought (library_left given).2.EXPORTS.toList LIBRARY_GIVEN tool.whole = tool.remains.given := by computed
end Language.Wasm
