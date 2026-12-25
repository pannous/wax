/- What every function shares in emitted wasm: variables, constants kept from their first read on, and texts read byte by byte. -/
namespace Language.Wasm
open Language.Forms
compiled_functions module "shared.mod.wasm"
theorem shared_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on shared_compile
end Language.Wasm
