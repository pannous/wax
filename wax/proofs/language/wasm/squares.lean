/- Lists in emitted wasm: made, read, grown and written, in their forms and in their code. -/
namespace Language.Wasm
open Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "squares.mod.wasm"
theorem squares_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on squares_compile
end Language.Wasm
