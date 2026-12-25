/- Loops, `break`, `continue` and early returns in a real module, read after the program's exported forms. -/
namespace Language.Wasm
open Language.Forms
compiled_functions module "loops.mod.wasm"

theorem loops_compile : compiles exported module.slow module.entries = true := by decide +kernel
rests_on loops_compile
end Language.Wasm
