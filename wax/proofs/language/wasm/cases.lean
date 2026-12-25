/- Functions that take an enum's cases apart and build new ones in a real module, read after the program's exported forms. -/
namespace Language.Wasm
open Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "cases.mod.wasm"
theorem cases_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on cases_compile
end Language.Wasm
