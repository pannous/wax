/- Functions that join texts in a real module, read after the program's exported forms. -/
namespace Language.Wasm
open Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "sentences.mod.wasm"
theorem sentences_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on sentences_compile
end Language.Wasm
