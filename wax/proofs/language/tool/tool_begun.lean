/- What the store of the loaded `wax verify` has for every program of it: the library's memory and its first tag, and types of which no two that must differ are alike. -/
import tool_store
import helper_code
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)
theorem tool_separated {places : Places} (check : separated_written joining_types.types places = true) : separated (tool_home given).TYPES places = true := by
  rw [home_types]; exact separated_types joining_types.right check
/-- Of the library's store the first memory and the first tag stand where they stood. -/
theorem memory_stays : (tool_store given).MEMS[0]? = (library_left given).1.MEMS[0]? :=
  (List.getElem?_toArray ..).trans ((List.getElem?_append_left (of_decide_eq_true (by computed))).trans Array.getElem?_toList)
theorem tag_stays : (tool_store given).TAGS[0]? = (library_left given).1.TAGS[0]? :=
  (List.getElem?_toArray ..).trans ((List.getElem?_append_left (of_decide_eq_true (by computed))).trans Array.getElem?_toList)
theorem tool_memory : memory_there (tool_store given) (tool_home given) = true := by
  have there : memory_there (library_left given).1 (library_left given).2 = true := memory_left rfl rfl (by computed)
  have one : (tool_home given).MEMS[0]? = some 0 := by computed
  have two : (library_left given).2.MEMS[0]? = some 0 := by computed
  simp only [memory_there, one, two, Option.bind_some, memory_stays] at there ⊢
  exact there
/-- The library's first tag, which is the joined module's, throws what its type takes. -/
theorem tool_tag : (tag_z (tool_store given, ⟨#[], tool_home given⟩) 0).bind (as_deftype ·.TYPE) = (tool_home given).TYPES[(library_numbers.type (thrown_type library.whole)).toNat]? := by
  rw [(library_leads given).types]
  refine Eq.trans ?_ (tag_left (left := library.remains) library_types rfl rfl (by computed) (of_decide_eq_true (by computed)))
  have one : (tool_home given).TAGS[(0 : tagidx).toNat]? = some 0 := by computed
  have two : (library_left given).2.TAGS[(0 : tagidx).toNat]? = some 0 := by computed
  simp only [tag_z, one, two, Option.bind_eq_bind, Option.bind_some, tag_stays]
rests_on tool_separated
rests_on tool_memory
rests_on tool_tag
end Language.Wasm
