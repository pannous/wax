/- `wax verify` and its library, two instances in one store, as the one instance they are joined to: where each number of either stands there, and that its
   functions are those of one module, each with its new numbers. -/
import tool_joined_types
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
namespace joining_types
theorem right : types_right types = true := by computed
noncomputable def number (x : typeidx) : typeidx := (places.at_ x.toNat).getD NOWHERE
/- Both ranges are of a number the kernel has at hand: of a length it would count the list again at each item. -/
theorem library_counted : (written_types library.whole.types).length = library_count := by computed
theorem counted : (written_types tool.whole.types).length = count := by computed
theorem joined_counted : (written_types types).length = joined_count := by computed
theorem numbers_counted : numbers.length = count := by computed
theorem library_groups : (List.range library_count).all (grouped_alike id library_written.at_ library_spots.at_ joined_spots.at_) = true := by computed
theorem library_same : written_there id joined_written.at_ library_count = written_anew id library_written.at_ library_count := by computed
theorem groups : (List.range count).all (grouped_alike number written.at_ spots.at_ joined_spots.at_) = true := by computed
theorem same : written_there number joined_written.at_ count = written_anew number written.at_ count := by computed
end joining_types
/-- The module both make, of whose functions only the numbers are told here. -/
noncomputable def joined_module : module_ := { (⟨[], [], [], [], [], [], [], [], [], none, []⟩ : module_) with types := joining_types.types }
theorem joined_types_are : (List.range joining_types.joined_count).map (type_left joined_module) = alloctypes joining_types.types := joining_types.joined_counted ▸ types_all (module := joined_module) joining_types.right
end Language.Wasm
