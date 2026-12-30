/- The loaded `wax verify`: the one instance the tool and its library are joined to has each function of the kernel where the tool has it, and its store does what they ask of a heap. Of each helper it holds two, the library's and the tool's own. -/
import shipped_code
import tool_begun
import serving
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable (given : Nat → funcinst)
/-- The host gives the tool the functions it names. -/
structure ToolServed (given : Nat → funcinst) : Prop where
  host : ∀ address, (given address).CODE = .host ()
  names : ∀ name x, (name, x) ∈ shipped.program.places.outward → ((tool_home given).FUNCS[x.toNat]?).bind Hosted.function = some name

theorem tool_shapes : shapes_written (written_types joining_types.types) shipped.program.places = true := by computed
theorem tool_runtime_shapes : shapes_written (written_types joining_types.types) shipped.runtime.places = true := by computed
theorem tool_began : Began (tool_store given) (tool_home given) shipped.program.places where
  texts := by computed
  few := by computed
  spelled := by computed
  cases := by computed
  functions := by computed
  alone := by computed
  within := by computed
  literals := by computed
  base := by computed
  tabled := by computed
  listed := by computed
  flags := by computed
end Language.Wasm
