/- The store that `wax verify` and its library stand loaded in, told in the types of the module they make: each struct and array has the type of its new number. -/
import tool_home
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)
/-- A type of a module by its new number, where an instance is led. -/
noncomputable def led_type (number : typeidx → typeidx) (x : Nat) : Nat := (number (UInt32.ofNat x)).toNat
theorem type_led {module : module_} {way : Way} {s : store} {eas : List externaddr} (leads : way.Leads ((unseen_of s module eas).module s module eas)) (home : way.home.TYPES = (alloctypes joining_types.types).toArray) (types : types_right module.types = true) {x : Nat} (low : x < 2 ^ 32) :
    type_left module x = type_left joined_module (led_type way.numbers.type x) := by
  have is := leads.types (UInt32.ofNat x)
  rw [home, types_of types, List.getElem?_toArray, List.getElem?_toArray, UInt32.toNat_ofNat_of_lt' low] at is
  simp only [type_left, led_type, joined_module, ← is]
/-- What both starts made, each of its type in the joined module: structs with their fields, arrays with their bytes. -/
noncomputable def structs_made : List (Nat × List fieldval) := library.remains.structs.map (fun (x, fields) => (led_type library_numbers.type x, fields)) ++ tool.remains.structs.map fun (x, fields) => (led_type tool_numbers.type x, fields)
def bytes_at (module : module_) (y : Nat) : List byte := ((module.datas[y]?).map (·.bytes)).getD []
noncomputable def arrays_made : List (Nat × List byte) := library.remains.arrays.map (fun (x, y) => (led_type library_numbers.type x, bytes_at library.whole y)) ++ tool.remains.arrays.map fun (x, y) => (led_type tool_numbers.type x, bytes_at tool.whole y)
noncomputable def tool_store : store :=
  { movedStore (tool_ways given) (tool_left given).1 with
    STRUCTS := (structs_made.map fun (x, fields) => ⟨type_left joined_module x, fields.toArray⟩).toArray
    ARRAYS := (arrays_made.map fun (x, bytes) => ⟨type_left joined_module x, lettered bytes⟩).toArray }
def low_types (made : List (Nat × α)) : Bool := made.all fun (x, _) => decide (x < 2 ^ 32)
theorem library_low : low_types library.remains.structs = true ∧ low_types library.remains.arrays = true := ⟨by computed, by computed⟩
theorem tool_low : low_types tool.remains.structs = true ∧ low_types tool.remains.arrays = true := ⟨by computed, by computed⟩
theorem made_led {made : List (Nat × α)} {one other : Nat → deftype} (low : low_types made = true) {put : Nat → Nat} {build : deftype → α → β} (same : ∀ x, x < 2 ^ 32 → one x = other (put x)) :
    made.map (fun (x, rest) => build (one x) rest) = made.map fun (x, rest) => build (other (put x)) rest :=
  List.map_congr_left fun each member => by dsimp only; rw [same _ (of_decide_eq_true (List.all_eq_true.mp low each member))]
theorem tool_stored : movedStore (tool_ways given) (tool_left given).1 = tool_store given := by
  have one {x : Nat} := type_led (x := x) (library_leads given) (home_types given) library_types
  have two {x : Nat} := type_led (x := x) (tool_leads given) (home_types given) tool_types
  have structs : (movedStore (tool_ways given) (tool_left given).1).STRUCTS = (tool_store given).STRUCTS := by
    refine congrArg List.toArray (Eq.trans ?_ (List.map_append).symm)
    simp only [List.map_map]
    exact congr (congrArg _ (made_led (build := fun type fields => (⟨type, fields.toArray⟩ : structinst)) library_low.1 fun _ => one)) (made_led (build := fun type fields => (⟨type, fields.toArray⟩ : structinst)) tool_low.1 fun _ => two)
  have arrays : (movedStore (tool_ways given) (tool_left given).1).ARRAYS = (tool_store given).ARRAYS := by
    refine congrArg List.toArray (Eq.trans ?_ (List.map_append).symm)
    simp only [List.map_map]
    exact congr (congrArg _ (made_led (build := fun type y => (⟨type, lettered (bytes_at library.whole y)⟩ : arrayinst)) library_low.2 fun _ => one)) (made_led (build := fun type y => (⟨type, lettered (bytes_at tool.whole y)⟩ : arrayinst)) tool_low.2 fun _ => two)
  exact (show movedStore (tool_ways given) (tool_left given).1 = { movedStore (tool_ways given) (tool_left given).1 with STRUCTS := (movedStore (tool_ways given) (tool_left given).1).STRUCTS, ARRAYS := (movedStore (tool_ways given) (tool_left given).1).ARRAYS } from rfl).trans (by rw [structs, arrays]; rfl)
rests_on tool_stored
end Language.Wasm
