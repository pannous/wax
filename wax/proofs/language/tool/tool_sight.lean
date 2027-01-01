/- What the loaded `wax verify` shows of its store: each lookup in it is one in a tree written out. -/
import tool_trees
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)
noncomputable def functions_shown : Nat := HOSTED + library.whole.funcs.length + tool.whole.funcs.length
/-- How many variables each has: both instances keep what these began with before what they are. -/
noncomputable def LIBRARY_VARIABLES : Nat := library.whole.globals.length
noncomputable def TOOL_VARIABLES : Nat := tool.whole.globals.length
noncomputable def tool_sight : Sight where
  globals x := if x < LIBRARY_VARIABLES then some (LIBRARY_VARIABLES + x) else if x - LIBRARY_VARIABLES < TOOL_VARIABLES then some (2 * LIBRARY_VARIABLES + TOOL_VARIABLES + (x - LIBRARY_VARIABLES)) else none
  values := tool_seen.values.at_
  structs := tool_seen.structs.at_
  arrays a := (tool_seen.arrays.at_ a).map fun (x, y) => (x, ((tool_seen.segments.at_ y).map Segment.shown).getD [])
  segments x := (tool_seen.segments.at_ x).map Segment.shown
  table := tool_seen.table.at_
  functions x := if x < functions_shown then some x else none

theorem home_type {x : Nat} (inside : x < joining_types.joined_count) : (tool_home given).TYPES[x]? = some (type_left joined_module x) := by
  rw [tool_home, List.getElem?_toArray, List.getElem?_map, List.getElem?_range inside]; rfl
theorem values_row : (tool_home given).GLOBALS.toList.map (fun address => ((tool_store given).GLOBALS[address]?).map (·.VALUE)) = values_shown.map some := by
  have none_ : globalsxa library_functions = [] := by computed
  have lengths : library.whole.globals.length = library.remains.first.length ∧ library.whole.globals.length = library.remains.values.length ∧ tool.whole.globals.length = tool.remains.first.length ∧ tool.whole.globals.length = tool.remains.values.length := ⟨by computed, by computed, by computed, by computed⟩
  obtain ⟨one, two, three, four⟩ := lengths
  have held {types : List globaltype} {values : List val} (same : types.length = values.length) : (held_by types values).length = values.length := by simp [held_by, same]
  simp only [tool_home, joined_row, none_, List.nil_append, List.map_append, values_shown, tool_store, movedStore, Unseen.store, List.size_toArray, List.length_append, List.toList_toArray]
  refine both_rows ?_ ?_
  · refine Eq.trans (placed_row (seen := (·.VALUE)) (own := held_by (library.whole.globals.map ((unseen_of (library_host given) library.whole library_functions).global ·.globaltype_)) library.remains.values)
      (before := (library_host given).GLOBALS.toList ++ held_by (library.whole.globals.map (·.globaltype_)) library.remains.first)
      (after := held_by (tool.whole.globals.map (·.globaltype_)) tool.remains.first ++ held_by (tool.whole.globals.map ((tool_unseen given).global ·.globaltype_)) tool.remains.values) (by simp only [List.append_assoc]) ?_ ?_) ?_
    · rw [List.length_append, held (by rw [List.length_map]; exact one), Array.length_toList, one]
    · rw [held (by rw [List.length_map]; exact two), two]
    · rw [held_values (by rw [List.length_map]; exact two)]
  · refine Eq.trans (placed_row (seen := (·.VALUE)) (after := []) (own := held_by (tool.whole.globals.map ((tool_unseen given).global ·.globaltype_)) tool.remains.values) (by rw [List.append_nil]) ?_ ?_) ?_
    · have first := held (types := library.whole.globals.map (·.globaltype_)) (by rw [List.length_map]; exact one)
      have kept := held (types := library.whole.globals.map ((unseen_of (library_host given) library.whole library_functions).global ·.globaltype_)) (by rw [List.length_map]; exact two)
      have own := held (types := tool.whole.globals.map (·.globaltype_)) (by rw [List.length_map]; exact three)
      simp only [List.length_append, Array.length_toList, first, kept, own, three, Nat.add_assoc]
    · rw [held (by rw [List.length_map]; exact four), four]
    · rw [held_values (by rw [List.length_map]; exact four)]
theorem variables_row (x : Nat) : (tool_home given).GLOBALS[x]? = tool_sight.globals x := by
  have none_ : globalsxa library_functions = [] := by computed
  have here : (library_host given).GLOBALS.size = 0 := rfl
  have all : (library_left given).1.GLOBALS.size = 2 * LIBRARY_VARIABLES := by
    have one : library.whole.globals.length = library.remains.first.length := by computed
    have two : library.whole.globals.length = library.remains.values.length := by computed
    simp only [Unseen.store, List.size_toArray, List.length_append, Array.length_toList, here, held_by, List.length_map, List.length_zip, ← one, ← two, Nat.min_self, LIBRARY_VARIABLES]; omega
  simp only [tool_home, joined_row, none_, List.nil_append, here, all, tool_sight, List.getElem?_toArray, List.getElem?_append, placed_after, Nat.zero_add]
  have length : (places_after library.whole.globals.length library.whole.globals.length).length = LIBRARY_VARIABLES := by simp [places_after, LIBRARY_VARIABLES]
  rw [length]
  split
  · next inside => exact ite_eq_left inside
  · rfl
theorem segments_row : (tool_home given).DATAS.toList.map ((tool_store given).DATAS[·]?) = (segments_shown.map fun bytes => (⟨⟨bytes.toArray⟩⟩ : datainst)).map some := by
  have kept (module : module_) : data_kept module = (module.datas.map (·.bytes)).map fun bytes => ⟨⟨bytes.toArray⟩⟩ := by simp [data_kept]
  simp only [tool_home, joined_row, List.nil_append, List.map_append, segments_shown, tool_store, movedStore, Unseen.store, List.size_toArray, List.length_append, List.toList_toArray, ← kept]
  refine both_rows ?_ ?_
  · exact (List.map_congr_left fun _ _ => Option.map_id'.symm).trans ((placed_row (seen := fun x => x) (before := (library_host given).DATAS.toList) (own := data_kept library.whole) rfl rfl (by simp [data_kept])).trans (by rw [List.map_id']))
  · exact (List.map_congr_left fun _ _ => Option.map_id'.symm).trans ((placed_row (seen := fun x => x) (after := []) (own := data_kept tool.whole) (by rw [List.append_nil]) (by simp) (by simp [data_kept])).trans (by rw [List.map_id']))
theorem functions_row : (tool_home given).FUNCS = (List.range functions_shown).toArray := by
  have size : (library_host given).FUNCS.size = HOSTED := by simp [hosted]
  have all : (library_left given).1.FUNCS.size = HOSTED + library.whole.funcs.length := by simp [Unseen.store, unseen_of, hosted]
  have more (n k : Nat) : List.range n ++ places_after n k = List.range (n + k) := by rw [List.range_add, places_after]; simp only [Nat.add_comm]
  simp only [tool_home, joined_row, size, all, more, functions_shown]
theorem segments_told : segments_shown = segments_made.map Segment.shown := by
  have one : library.whole.datas = library.segments.map Segment.data := rfl
  have two : tool.whole.datas = tool.segments.map Segment.data := rfl
  simp only [segments_shown, segments_made, one, two, List.map_append, List.map_map]; rfl
theorem arrays_inside : library.remains.arrays.all (fun one => decide (one.2 < library.segments.length)) = true := by computed
theorem arrays_are : arrays_made = arrays_placed.map fun (x, y) => (x, ((segments_made[y]?).map Segment.shown).getD []) := by
  have one : library.whole.datas = library.segments.map Segment.data := rfl
  have two : tool.whole.datas = tool.segments.map Segment.data := rfl
  simp only [arrays_made, arrays_placed, List.map_append, List.map_map]
  refine both_rows ?_ ?_
  · refine List.map_congr_left fun each member => ?_
    have inside : each.2 < library.segments.length := of_decide_eq_true (List.all_eq_true.mp arrays_inside each member)
    simp only [Function.comp_apply, bytes_at, one, List.getElem?_map, segments_made, List.getElem?_append_left inside, Option.map_map]; rfl
  · refine List.map_congr_left fun each member => ?_
    simp only [Function.comp_apply, bytes_at, two, List.getElem?_map, segments_made, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, Option.map_map]; rfl
theorem structs_low : structs_made.all (fun one => decide (one.1 < joining_types.joined_count)) = true ∧ arrays_made.all (fun one => decide (one.1 < joining_types.joined_count)) = true := ⟨by computed, by computed⟩
theorem table_row (place : Nat) : tabled_at (tool_store given) (tool_home given) place = table_shown[place]? := by
  obtain ⟨type, refs, there, grown, -⟩ := table_there given
  have some_ : 0 < (library_left given).1.TABLES.size := (Array.getElem?_eq_some_iff.mp there).1
  have own : (tool_home given).TABLES[0]? = some 0 := by computed
  have is : (tool_store given).TABLES[0]? = some ⟨{ type with lim := { type.lim with min := UInt64.ofNat (refs.size + (tool.remains.segments.headD []).length) } }, refs ++ (tool.remains.segments.headD []).toArray⟩ := by
    refine (List.getElem?_toArray ..).trans ((List.getElem?_append_left (by rw [Array.length_toList, grown]; simpa using some_)).trans ?_)
    rw [Array.getElem?_toList, grown, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt some_]
  have before : ((library_left given).1.TABLES[0]?).map (·.REFS) = (library.remains.tables[0]?).map (·.2.toArray) := by computed
  have theirs : refs = (((library.remains.tables[0]?).map (·.2)).getD []).toArray := by
    rw [there] at before
    cases known : library.remains.tables[0]? <;> rw [known] at before <;> cases before; rfl
  simp only [tabled_at, own, is, Option.bind_some, table_shown, theirs, List.append_toArray, List.getElem?_toArray]
theorem tool_shown : tool_sight.Of (tool_store given) (tool_home given) where
  globals := variables_row given
  values x := by
    have is := shown_row (values_row given) x
    rw [Array.toArray_toList] at is
    exact is.trans (congrFun tool_seen.values_at x).symm
  structs a := by
    simp only [tool_sight, tool_seen.structs_at, tool_store, List.getElem?_toArray, List.getElem?_map]
    cases is : structs_made[a]? with
    | none => rfl
    | some one => rw [Option.bind_some, home_type given (of_decide_eq_true (List.all_eq_true.mp structs_low.1 one (List.mem_of_getElem? is)))]; rfl
  arrays a := by
    have placed := congrArg (·[a]?) arrays_are
    simp only [List.getElem?_map] at placed
    simp only [tool_sight, tool_seen.arrays_at, tool_seen.segments_at]
    rw [← placed]
    simp only [tool_store, List.getElem?_toArray, List.getElem?_map]
    cases is : arrays_made[a]? with
    | none => rfl
    | some one => rw [Option.bind_some, home_type given (of_decide_eq_true (List.all_eq_true.mp structs_low.2 one (List.mem_of_getElem? is)))]; rfl
  typed a one is := by
    simp only [tool_sight, tool_seen.structs_at] at is
    exact ⟨_, home_type given (of_decide_eq_true (List.all_eq_true.mp structs_low.1 one (List.mem_of_getElem? is)))⟩
  segments x := by
    have is := shown_row (segments_row given) x
    rw [Array.toArray_toList] at is
    simp only [tool_sight, tool_seen.segments_at]
    rw [segments_told] at is
    exact is.trans (by simp only [List.getElem?_map])
  table place := (table_row given place).trans (congrFun tool_seen.table_at place).symm
  functions x := by
    rw [functions_row]
    simp only [tool_sight, List.getElem?_toArray]
    split
    · next inside => exact List.getElem?_range inside
    · next outside => exact List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt outside)
rests_on tool_shown
end Language.Wasm
