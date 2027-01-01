/- Functions that match lists by their items and cases by what is in them, in a real module, read after the program's exported forms. -/
namespace Language.Wasm
open Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "matched.mod.wasm"
theorem matched_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on matched_compile
end Language.Wasm
