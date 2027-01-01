/- The one instance that `wax verify` and its library are joined to, and where each number of either stands in it. -/
import tool_joined
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)

noncomputable abbrev tool_taken : List externaddr := tool.remains.given
/-- What the joined instance has of one sort: the library's, then the tool's own. -/
abbrev joined_row (taken : List Nat) (from_ own from' own' : Nat) : List Nat := taken ++ places_after from_ own ++ places_after from' own'
noncomputable def tool_home : moduleinst :=
  let s := library_host given
  let s' := (library_left given).1
  { TYPES := ((List.range joining_types.joined_count).map (type_left joined_module)).toArray
    TAGS := (joined_row (tagsxa library_functions) s.TAGS.size library.whole.tags.length s'.TAGS.size tool.whole.tags.length).toArray
    GLOBALS := (joined_row (globalsxa library_functions) (s.GLOBALS.size + library.whole.globals.length) library.whole.globals.length (s'.GLOBALS.size + tool.whole.globals.length) tool.whole.globals.length).toArray
    MEMS := (joined_row (memsxa library_functions) s.MEMS.size library.whole.mems.length s'.MEMS.size tool.whole.mems.length).toArray
    TABLES := (joined_row (tablesxa library_functions) s.TABLES.size library.whole.tables.length s'.TABLES.size tool.whole.tables.length).toArray
    FUNCS := (joined_row (List.range HOSTED) s.FUNCS.size library.whole.funcs.length s'.FUNCS.size tool.whole.funcs.length).toArray
    DATAS := (joined_row [] s.DATAS.size library.whole.datas.length s'.DATAS.size tool.whole.datas.length).toArray
    ELEMS := (joined_row [] s.ELEMS.size library.whole.elems.length s'.ELEMS.size tool.whole.elems.length).toArray
    EXPORTS := #[] }
/-- An import's number is where what it is given stands; of the host's functions and the library's those are their addresses, and the library's variables begin behind the values they had before its start. -/
noncomputable def taken_at (before : Nat) (taken : List Nat) : Nat → Option UInt32 := placed (taken.map fun address => UInt32.ofNat (address - before))
noncomputable def library_numbers : Renumbering :=
  { type := new_number (fun _ => none) 0 (written_types library.whole.types).length 0
    func := new_number (taken_at 0 (funcsxa library_functions)) (funcsxa library_functions).length library.whole.funcs.length HOSTED
    global := new_number (fun _ => none) (globalsxa library_functions).length library.whole.globals.length 0
    table := new_number (fun _ => none) (tablesxa library_functions).length library.whole.tables.length 0
    mem := new_number (fun _ => none) (memsxa library_functions).length library.whole.mems.length 0
    tag := new_number (fun _ => none) (tagsxa library_functions).length library.whole.tags.length 0
    data := new_number (fun _ => none) 0 library.whole.datas.length 0
    elem := new_number (fun _ => none) 0 library.whole.elems.length 0 }
noncomputable def tool_numbers : Renumbering :=
  { type := joining_types.number
    func := new_number (taken_at 0 (funcsxa tool_taken)) (funcsxa tool_taken).length tool.whole.funcs.length TOOL_FROM
    global := new_number (taken_at library.whole.globals.length (globalsxa tool_taken)) (globalsxa tool_taken).length tool.whole.globals.length library.whole.globals.length
    table := new_number (taken_at 0 (tablesxa tool_taken)) (tablesxa tool_taken).length tool.whole.tables.length library.whole.tables.length
    mem := new_number (taken_at 0 (memsxa tool_taken)) (memsxa tool_taken).length tool.whole.mems.length library.whole.mems.length
    tag := new_number (taken_at 0 (tagsxa tool_taken)) (tagsxa tool_taken).length tool.whole.tags.length library.whole.tags.length
    data := new_number (fun _ => none) 0 tool.whole.datas.length library.whole.datas.length
    elem := new_number (fun _ => none) 0 tool.whole.elems.length library.whole.elems.length }

theorem home_types : (tool_home given).TYPES = (alloctypes joining_types.types).toArray := congrArg List.toArray joined_types_are
theorem home_typed : Loaded (written_types joining_types.types) (tool_home given).TYPES.toList := by rw [home_types]; exact types_loaded joining_types.right
theorem joined_size : (alloctypes joining_types.types).length ≤ NOWHERE.toNat := by rw [(types_loaded joining_types.right).size]; exact of_decide_eq_true (by computed)
theorem types_of {module : module_} (types : types_right module.types = true) (s : store) (eas : List externaddr) : ((unseen_of s module eas).module s module eas).TYPES = (alloctypes module.types).toArray := congrArg List.toArray (types_all types)
theorem library_leads : Way.Leads ⟨library_numbers, tool_home given⟩ (library_left given).2 where
  types x := by
    rw [types_of library_types, home_types]
    have size := (types_loaded library_types).size
    simp only [library_numbers, new_number, Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero, List.getElem?_toArray, UInt32.ofNat_toNat]
    split
    · next few =>
      refine types_alike library_types joining_types.right (place := id) ?_ ?_ x few
      · rw [joining_types.library_counted, ← joining_types.library_written_at, ← joining_types.library_spots_at, ← joining_types.joined_spots_at]; exact joining_types.library_groups
      · rw [joining_types.library_counted, ← joining_types.library_written_at, ← joining_types.joined_written_at]; exact joining_types.library_same
    · next many =>
      rw [List.getElem?_eq_none_iff.mpr joined_size, List.getElem?_eq_none_iff.mpr (by omega)]
  funcs x := row_leads (front := List.range HOSTED) (by computed) (of_decide_eq_true (by computed)) (by computed) x
  globals x := row_leads (front := []) rfl (of_decide_eq_true (by computed)) (by computed) x
  tables x := row_leads (front := []) rfl (of_decide_eq_true (by computed)) (by computed) x
  mems x := row_leads (front := []) rfl (of_decide_eq_true (by computed)) (by computed) x
  tags x := row_leads (front := []) rfl (of_decide_eq_true (by computed)) (by computed) x
  datas x := row_leads (given := fun _ => none) (front := []) (taken := []) rfl (of_decide_eq_true (by computed)) (by computed) x
  elems x := row_leads (given := fun _ => none) (front := []) (taken := []) rfl (of_decide_eq_true (by computed)) (by computed) x
  memory := by computed
theorem behind (row : List Nat) : row.toArray = (row ++ []).toArray := by rw [List.append_nil]
theorem tool_leads : Way.Leads ⟨tool_numbers, tool_home given⟩ (tool_left given).2 where
  types x := by
    rw [types_of tool_types, home_types]
    have size := (types_loaded tool_types).size
    simp only [tool_numbers, List.getElem?_toArray]
    by_cases few : x.toNat < (written_types tool.whole.types).length
    · refine types_alike tool_types joining_types.right (place := joining_types.number) ?_ ?_ x few
      · rw [joining_types.counted, ← joining_types.written_at, ← joining_types.spots_at, ← joining_types.joined_spots_at]; exact joining_types.groups
      · rw [joining_types.counted, ← joining_types.written_at, ← joining_types.joined_written_at]; exact joining_types.same
    · simp only [joining_types.number, joining_types.places_at]
      have none_ : joining_types.numbers[x.toNat]? = none := List.getElem?_eq_none_iff.mpr (by rw [joining_types.numbers_counted, ← joining_types.counted]; omega)
      rw [none_, Option.getD_none, List.getElem?_eq_none_iff.mpr joined_size, List.getElem?_eq_none_iff.mpr (by omega)]
  funcs x := (congrArg (·[_]?) (behind _)).trans (row_leads (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  globals x := (congrArg (·[_]?) (behind _)).trans (row_leads (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  tables x := (congrArg (·[_]?) (behind _)).trans (row_leads (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  mems x := (congrArg (·[_]?) (behind _)).trans (row_leads (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  tags x := (congrArg (·[_]?) (behind _)).trans (row_leads (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  datas x := (congrArg (·[_]?) (behind _)).trans (row_leads (given := fun _ => none) (taken := []) (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  elems x := (congrArg (·[_]?) (behind _)).trans (row_leads (given := fun _ => none) (taken := []) (by computed) (of_decide_eq_true (by computed)) (by computed) x)
  memory := by computed

/-- Both are read in the joined instance. -/
noncomputable def tool_ways : moduleinst → Way := two_ways (library_left given).2 (tool_left given).2 (tool_home given) library_numbers tool_numbers
theorem apart_by {m m' : moduleinst} (count : m.FUNCS.size ≠ m'.FUNCS.size) : m ≠ m' := fun same => count (congrArg (·.FUNCS.size) same)
theorem instances_apart : (tool_left given).2 ≠ (library_left given).2 := apart_by (of_decide_eq_true (by computed))
theorem tool_ways_lead (m : moduleinst) : (tool_ways given m).Leads m := two_ways_lead (library_leads given) (tool_leads given) m
theorem tool_ways_else : (tool_ways given ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩).home = ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩ :=
  congrArg Way.home (two_ways_else (apart_by (of_decide_eq_true (by computed))) (apart_by (of_decide_eq_true (by computed))))
/-- The module they make: its types, and its functions and tags with their new numbers. -/
noncomputable def tool_module : module_ :=
  { joined_module with funcs := library.whole.funcs.map (renumbered (tool_ways given) library_numbers) ++ tool.whole.funcs.map (renumbered (tool_ways given) tool_numbers)
                       tags := library.whole.tags.map (fun one => ⟨library_numbers.use one.tagtype_⟩) ++ tool.whole.tags.map fun one => ⟨tool_numbers.use one.tagtype_⟩ }
theorem tool_joins : Installation (movedStore (tool_ways given) (tool_left given).1) (tool_home given) (tool_module given) HOSTED :=
  linked_installs ((library_installs given).later fun is => (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp is).1).trans is) (tool_installs given) two_ways_first (two_ways_second (instances_apart given)) (tool_ways_lead given _) (tool_ways_lead given _)
    (home_typed given) rfl (row_stands (by computed) (by computed)) fun i few => (congrArg (·[_]?) (behind _)).trans (row_stands (by computed) (by computed) i few)
rests_on tool_joins
end Language.Wasm
