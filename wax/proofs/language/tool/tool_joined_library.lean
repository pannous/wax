/- The types of `wax verify`'s library where the joined instance holds them: the same groups, each type as it is written. Apart from the
   tool's own, so no Lean process holds all that is computed of both. -/
import tool_joined_types
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
namespace joining_types
/- Both ranges are of a number the kernel has at hand: of a length it would count the list again at each item. -/
theorem library_counted : (written_types library.whole.types).length = library_count := by computed
theorem library_groups : (List.range library_count).all (grouped_alike id library_written.at_ library_spots.at_ joined_spots.at_) = true := by computed
theorem library_same : written_there id joined_written.at_ library_count = written_anew id library_written.at_ library_count := by computed
end joining_types
end Language.Wasm
