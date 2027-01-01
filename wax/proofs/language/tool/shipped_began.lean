/- What the start of the loaded `wax verify` leaves for the kernel in it: its texts, its constants and its table of functions, each looked up where the tool has it. -/
import shipped_code
import tool_sight
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
theorem shipped_began : tool_sight.Began shipped.program.places where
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
theorem shipped_runtime_began : tool_sight.Began shipped.runtime.places where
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
theorem shipped_begins : tool_sight.Begins shipped.program.places shipped.runtime.places where
  globals := by computed
  there := by computed
  started := by computed
  same := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  known := by computed
  one := shipped_began
  two := shipped_runtime_began
rests_on shipped_begins
end Language.Wasm
