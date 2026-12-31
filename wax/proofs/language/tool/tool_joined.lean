/- `wax verify` and its library, two instances in one store, as the one instance they are joined to: where each number of either stands there, and that its
   functions are those of one module, each with its new numbers. -/
import tool_loaded
import linked_instances
open Lean Wasm
/-- `types_joined name library "library.wasm" with program "program.wasm"`: of the types of both together `name.types`, the library's and then those of the program the library has not; `name.numbers`, the place of each of the program's among them; how many the two have, `name.library_count` and `name.count`, and both `name.joined_count`;
    and as trees by their places what is looked up at each of them: the types as they are written and their spots, of the library, the program and both, and the numbers. -/
elab "types_joined " name:ident own:ident library:str " with " own':ident program:str : command => do
  let library ← module_in library
  let program ← module_in program
  let (types, number) := Language.Wasm.typesJoined library program
  let called := (← getCurrNamespace) ++ name.getId
  Elab.Command.liftTermElabM do
    let part (name : String) := called ++ .mkSimple name
    let type_list := mkApp (Lean.mkConst ``List [.zero]) (toTypeExpr type_)
    let own_types (own : Ident) : Elab.TermElabM Expr := do instantiateMVars (← Elab.Term.elabTermEnsuringType (mkIdentFrom own (own.getId ++ `whole.types)) type_list)
    let tree (name : String) {α : Type} [ToExpr α] (list : Expr) (items : List α) : MetaM Unit := Language.Wasm.placed_tree (part name) (toTypeExpr α) list (items.map toExpr).toArray
    let trees (sort : String) (list : Expr) (types : List type_) : MetaM Unit := do
      tree (sort ++ "written") (.app (Lean.mkConst ``Language.Wasm.written_types) list) (Language.Wasm.written_types types)
      tree (sort ++ "spots") (.app (Lean.mkConst ``Language.Wasm.written_spots) list) (Language.Wasm.written_spots types)
    let listed (name : String) {α : Type} [ToExpr α] (items : List α) : MetaM Expr := do
      discard <| defined (part name) (mkApp (Lean.mkConst ``List [.zero]) (toTypeExpr α)) (← pieces_of (part name) items)
      return Lean.mkConst (part name)
    let counted (name : String) (module : module_) : MetaM Unit := do discard <| defined (part name) (Lean.mkConst ``Nat) (toExpr (Language.Wasm.written_types module.types).length)
    let (library_types, program_types) := (← own_types own, ← own_types own')
    counted "library_count" library
    counted "count" program
    discard <| defined (part "joined_count") (Lean.mkConst ``Nat) (toExpr (Language.Wasm.written_types types).length)
    let added ← listed "added" (types.drop library.types.length)
    discard <| defined (part "types") type_list (← Meta.mkAppM ``HAppend.hAppend #[library_types, added])
    trees "library_" library_types library.types
    trees "" program_types program.types
    trees "joined_" (Lean.mkConst (part "types")) types
    let numbers := (List.range (Language.Wasm.written_types program.types).length).map fun x => number (UInt32.ofNat x)
    tree "places" (← listed "numbers" numbers) numbers
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)

types_joined joining_types library "library.wasm" with tool "verify.wasm"
namespace joining_types
theorem read_at {α : Type} {items : List α} {index : Index α} {bits : Nat} (right : Index.among (by_places 0 items) bits = index) : index.at_ = (items[·]?) := Shelf.indexed_is bits right
theorem library_written_at : library_written.at_ = ((written_types library.whole.types)[·]?) := read_at library_written_is
theorem library_spots_at : library_spots.at_ = ((written_spots library.whole.types)[·]?) := read_at library_spots_is
theorem written_at : written.at_ = ((written_types tool.whole.types)[·]?) := read_at written_is
theorem spots_at : spots.at_ = ((written_spots tool.whole.types)[·]?) := read_at spots_is
theorem joined_written_at : joined_written.at_ = ((written_types types)[·]?) := read_at joined_written_is
theorem joined_spots_at : joined_spots.at_ = ((written_spots types)[·]?) := read_at joined_spots_is
theorem places_at : places.at_ = ((numbers)[·]?) := read_at places_is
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
