/- Loops, `break`, `continue`, early returns, `%` and raises in a real module, read after the program's exported forms. -/
namespace Language.Wasm
open Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "loops.mod.wasm"

theorem loops_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on loops_compile
/-- The module's raise throws its text twice, so `raises_text` is about it. -/
theorem loops_raise : ∃ place, module.raising = some ⟨place, [], [.LOCAL_GET 0, .LOCAL_GET 0, .THROW 0]⟩ := ⟨_, rfl⟩
end Language.Wasm
