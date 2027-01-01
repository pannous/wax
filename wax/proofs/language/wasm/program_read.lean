/- A whole program read from its emitted wasm: that each function's code is what its forms compile to, that the runtime beside it is too, and what a finished call gives. The program is the one whose forms the folder holds, its wasm beside them. -/
import loaded
import finished
import program_parts
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_by_parts program_compiles : module.program of 32
rests_on program_compiles
/-- The functions that keep and compute the ints past a word, which are wax too, compiled into the same module. -/
theorem runtime_compiles : compiles exported module.runtime.places module.runtime.entries = true :=
  compiles_in_parts 1 (by decide) runtime_compiles_looks (by decide +kernel) (one_part_more (fun _ below => absurd below (Nat.not_lt_zero _)) (by decide +kernel))
rests_on runtime_compiles

/-- The module's own function of this key: its place, that its code is what its forms compile to, and a finished call of it. -/
noncomputable abbrev placeOf (key : String) : Signature := placeAmong module.program.entries key
abbrev Emitted (key : String) (takes : List Ty) (gives : Ty) : Prop := EmittedAmong exported module.program.places module.program.entries key takes gives
abbrev Finished {functions : Array funcinst} : Heap functions → moduleinst → List Int → State → String → List Ty → List Value → config → _root_.Wasm.result → Prop := FinishedAmong module.program.places module.program.entries
end Language.Wasm
