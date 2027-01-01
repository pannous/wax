/- The whole of `wax verify` as it is shipped: the tool's module joined with the types library it imports, each function of the tool read against its own forms. -/
import shipped_parts
namespace Language.Wasm
open Language.Forms
variable [Hosted]
set_option maxRecDepth 1000000
-- each function the shipped tool has among these entries is what its forms compile to, and each function used as a value too
compiled_by_parts shipped_compiles : shipped.program of 384
rests_on shipped_compiles
end Language.Wasm
