/- A whole program's emitted module, decoded, and its functions found by the numbers of their keys. The program is the one whose forms the folder
   holds, its wasm beside them; the modules program_part_<n> each read a stretch of its functions (test/wax/lean_modules.sh program_read). -/
import decoded
import terms_forms
namespace Language.Wasm
open Language.Forms
variable [Hosted]
compiled_functions module "program.mod.wasm"
compiled_looked program_compiles : module.program
compiled_looked runtime_compiles : module.runtime
end Language.Wasm
