/- What the starts of `wax verify` and its library leave, one behind the other, each row written out as a tree. -/
import tool_store
import sight
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
/-- The variables, the structs, the arrays, the segments and the table: the library's and then the tool's own. -/
noncomputable def values_shown : List val := library.remains.values ++ tool.remains.values
noncomputable def segments_made : List Segment := library.segments ++ tool.segments
def Segment.shown (one : Segment) : List byte := one.data.bytes
noncomputable def segments_shown : List (List byte) := library.whole.datas.map (·.bytes) ++ tool.whole.datas.map (·.bytes)
/-- Each array as its type and the segment its bytes come from: these are long, so they are looked at only where they are asked for. -/
noncomputable def arrays_placed : List (Nat × Nat) := library.remains.arrays.map (fun (x, y) => (led_type library_numbers.type x, y)) ++ tool.remains.arrays.map fun (x, y) => (led_type tool_numbers.type x, library.segments.length + y)
noncomputable def table_shown : List ref_ := ((library.remains.tables[0]?).map (·.2)).getD [] ++ tool.remains.segments.headD []
tree_of tool_seen.values : val := values_shown
tree_of tool_seen.structs : Nat × List fieldval := structs_made
tree_of tool_seen.arrays : Nat × Nat := arrays_placed
tree_of tool_seen.segments : Segment := segments_made
tree_of tool_seen.table : ref_ := table_shown
end Language.Wasm
