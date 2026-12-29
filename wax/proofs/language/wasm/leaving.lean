/- What a module's start leaves, written down in the module's own words: the values its globals hold, the structs and arrays it made and its tables, each
   type by its place among the written ones. Compiled code finds it, and Lean's kernel checks it once, whatever the types and the functions are. -/
import starting
import whole
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

/-- What of a loaded module no start looks into. -/
structure Unseen where
  type : Nat → deftype
  global : globaltype → globaltype
  segment : reftype → reftype
  tags : Array taginst
  memories : Array meminst
  functions : Array funcinst

/-- The values the module begins with, and what is there after its start: arrays by the segments they are made of, tables with how many places they have. -/
structure Leavings where
  first : List val
  nulls : List ref_
  segments : List (List ref_)
  values : List val
  structs : List (Nat × List fieldval)
  arrays : List (Nat × Nat)
  tables : List (u64 × List ref_)
/-- What was there before the start ran. -/
def Leavings.before (left : Leavings) (module : module_) : Leavings :=
  { left with values := left.first, structs := [], arrays := [], tables := (module.tables.zip left.nulls).map fun (table, one) => (table.tabletype_.lim.min, List.replicate table.tabletype_.lim.min.toNat one) }

/-- The places of so many things after those that were there. -/
def places_after (before count : Nat) : List Nat := (List.range count).map (· + before)
/-- The module in the store, its exports aside. -/
def Unseen.bare (unseen : Unseen) (s : store) (module : module_) (eas : List externaddr) : moduleinst :=
  { TYPES := ((List.range (written_types module.types).length).map unseen.type).toArray
    TAGS := (tagsxa eas ++ places_after s.TAGS.size module.tags.length).toArray
    GLOBALS := (globalsxa eas ++ places_after (s.GLOBALS.size + module.globals.length) module.globals.length).toArray
    MEMS := (memsxa eas ++ places_after s.MEMS.size module.mems.length).toArray
    TABLES := (tablesxa eas ++ places_after s.TABLES.size module.tables.length).toArray
    FUNCS := (funcsxa eas ++ places_after s.FUNCS.size module.funcs.length).toArray
    DATAS := (places_after s.DATAS.size module.datas.length).toArray
    ELEMS := (places_after s.ELEMS.size module.elems.length).toArray
    EXPORTS := #[] }
def Unseen.module (unseen : Unseen) (s : store) (module : module_) (eas : List externaddr) : moduleinst :=
  { unseen.bare s module eas with EXPORTS := ((allocexports (unseen.bare s module eas) module.exports).getD []).toArray }
def held_by (types : List globaltype) (values : List val) : List globalinst := (types.zip values).map fun x => ⟨x.1, x.2⟩
def Unseen.tables (unseen : Unseen) (module : module_) (left : Leavings) : List tableinst := (module.tables.zip left.tables).map fun (table, size, refs) =>
  ⟨⟨table.tabletype_.at_, { table.tabletype_.lim with min := size }, unseen.segment table.tabletype_.rt⟩, refs.toArray⟩
def data_kept (module : module_) : List datainst := module.datas.map fun data => ⟨⟨data.bytes.toArray⟩⟩
def Unseen.elems (unseen : Unseen) (module : module_) (left : Leavings) : List eleminst := ((module.elems.map (unseen.segment ·.reftype_)).zip left.segments).map fun x => ⟨x.1, x.2.toArray⟩
def Unseen.structs (unseen : Unseen) (left : Leavings) : List structinst := left.structs.map fun (x, fields) => ⟨unseen.type x, fields.toArray⟩
def Unseen.arrays (unseen : Unseen) (module : module_) (left : Leavings) : List arrayinst := left.arrays.map fun (x, y) => ⟨unseen.type x, lettered (((module.datas[y]?).map (·.bytes)).getD [])⟩
/-- The store with this left in it. -/
def Unseen.store (unseen : Unseen) (s : store) (module : module_) (left : Leavings) : store :=
  { FUNCS := unseen.functions, TAGS := unseen.tags, MEMS := unseen.memories, EXNS := s.EXNS
    GLOBALS := (s.GLOBALS.toList ++ held_by (module.globals.map (·.globaltype_)) left.first ++ held_by (module.globals.map (unseen.global ·.globaltype_)) left.values).toArray
    TABLES := (s.TABLES.toList ++ unseen.tables module left).toArray
    DATAS := (s.DATAS.toList ++ data_kept module).toArray
    ELEMS := (s.ELEMS.toList ++ unseen.elems module left).toArray
    STRUCTS := (s.STRUCTS.toList ++ unseen.structs left).toArray
    ARRAYS := (s.ARRAYS.toList ++ unseen.arrays module left).toArray }

/-! ### It is what the specification makes -/

/-- What allocates one thing after the other puts them all behind those that were there. -/
theorem all_placed {one : store → α → store × Nat} (all_of : store → Array β) (put : store → Array β → store) (made : α → β)
    (is : ∀ s a, one s a = (put s (all_of s ++ #[made a]), (all_of s).size)) (kept : ∀ s x, all_of (put s x) = x) (again : ∀ s x y, put (put s x) y = put s y) (same : ∀ s, put s (all_of s) = s) :
    ∀ {all : List α} {s : store} {addresses : List Nat}, all.foldl (fun (z : store × List Nat) a => ((one z.1 a).1, z.2 ++ [(one z.1 a).2])) (s, addresses) =
      (put s ((all_of s).toList ++ all.map made).toArray, addresses ++ places_after (all_of s).size all.length) := by
  intro all
  induction all with
  | nil => intro s addresses; simp [places_after, same]
  | cons a all ih =>
    intro s addresses
    rw [List.foldl_cons, ih, is, kept, again]
    simp [places_after, List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]
theorem tags_placed {types : List tagtype} : alloctags s types = ({ s with TAGS := (s.TAGS.toList ++ types.map taginst.mk).toArray }, places_after s.TAGS.size types.length) :=
  all_placed (one := alloctag) (·.TAGS) (fun s x => { s with TAGS := x }) taginst.mk (fun _ _ => by simp [alloctag]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
theorem globals_placed {types : List globaltype} {values : List val} : allocglobals s types values = ({ s with GLOBALS := (s.GLOBALS.toList ++ held_by types values).toArray }, places_after s.GLOBALS.size (types.zip values).length) :=
  all_placed (one := fun s (x : globaltype × val) => allocglobal s x.1 x.2) (·.GLOBALS) (fun s x => { s with GLOBALS := x }) (fun x : globaltype × val => globalinst.mk x.1 x.2) (fun _ _ => by simp [allocglobal]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
/-- A memory as it is made. -/
def memory_made (type : memtype) : meminst := ⟨type, mkZeroBytes (type.lim.min.toNat * 64 * Ki)⟩
theorem memories_placed {types : List memtype} : allocmems s types = ({ s with MEMS := (s.MEMS.toList ++ types.map memory_made).toArray }, places_after s.MEMS.size types.length) :=
  all_placed (one := allocmem) (·.MEMS) (fun s x => { s with MEMS := x }) memory_made (fun _ _ => by simp [allocmem, memory_made]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
theorem tables_placed {types : List tabletype} {refs : List ref_} : alloctables s types refs = ({ s with TABLES := (s.TABLES.toList ++ (types.zip refs).map fun x => tableinst.mk x.1 (.replicate x.1.lim.min.toNat x.2)).toArray }, places_after s.TABLES.size (types.zip refs).length) :=
  all_placed (one := fun s (x : tabletype × ref_) => alloctable s x.1 x.2) (·.TABLES) (fun s x => { s with TABLES := x }) (fun x : tabletype × ref_ => tableinst.mk x.1 (.replicate x.1.lim.min.toNat x.2)) (fun _ _ => by simp [alloctable]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
theorem datas_placed {oks : List datatype} {bytes : List (List byte)} : allocdatas s oks bytes = ({ s with DATAS := (s.DATAS.toList ++ (oks.zip bytes).map fun x => datainst.mk ⟨x.2.toArray⟩).toArray }, places_after s.DATAS.size (oks.zip bytes).length) :=
  all_placed (one := fun s (x : datatype × List byte) => allocdata s x.1 x.2) (·.DATAS) (fun s x => { s with DATAS := x }) (fun x : datatype × List byte => datainst.mk ⟨x.2.toArray⟩) (fun _ _ => by simp [allocdata]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
theorem elems_placed {types : List elemtype} {refs : List (List ref_)} : allocelems s types refs = ({ s with ELEMS := (s.ELEMS.toList ++ (types.zip refs).map fun x => eleminst.mk x.1 x.2.toArray).toArray }, places_after s.ELEMS.size (types.zip refs).length) :=
  all_placed (one := fun s (x : elemtype × List ref_) => allocelem s x.1 x.2) (·.ELEMS) (fun s x => { s with ELEMS := x }) (fun x : elemtype × List ref_ => eleminst.mk x.1 x.2.toArray) (fun _ _ => by simp [allocelem]) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

theorem all_known {types : List deftype} {places : List func} (all : ∀ f ∈ places, f.typeidx_.toNat < types.length) :
    (places.mapM fun f => types[f.typeidx_.toNat]?) = some (places.map fun f => types[f.typeidx_.toNat]?.getD (._DEF (.REC []) 0)) := by
  induction places with
  | nil => rfl
  | cons f places ih =>
    rw [List.mapM_cons, ih fun g member => all g (List.mem_cons_of_mem _ member), List.getElem?_eq_getElem (all f List.mem_cons_self)]
    simp [List.getElem?_eq_getElem (all f List.mem_cons_self)]
/-- What the types of a module decide of it. -/
def type_left (module : module_) (i : Nat) : deftype := (alloctypes module.types)[i]?.getD (._DEF (.REC []) 0)
def named_by (module : module_) : List typeuse := (alloctypes module.types).map .deftype
def unseen_of (s : store) (module : module_) (eas : List externaddr) : Unseen :=
  let unseen : Unseen :=
    { type := type_left module, global := (subst_all_globaltype · (named_by module)), segment := (subst_all_reftype · (named_by module))
      tags := (s.TAGS.toList ++ module.tags.map fun tag => taginst.mk (subst_all_tagtype tag.tagtype_ (named_by module))).toArray
      memories := (s.MEMS.toList ++ module.mems.map fun mem => memory_made mem.memtype_).toArray, functions := #[] }
  { unseen with functions := s.FUNCS ++ (((module.funcs.map fun f => type_left module f.typeidx_.toNat).zip (module.funcs.map funccode.wasm)).map fun (type, code) => (⟨type, unseen.module s module eas, code⟩ : funcinst)).toArray }

theorem types_all {module : module_} (types : types_right module.types = true) : (List.range (written_types module.types).length).map (type_left module) = alloctypes module.types := by
  have size : (alloctypes module.types).length = (written_types module.types).length := (types_loaded types).size
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map]
  by_cases inside : i < (alloctypes module.types).length
  · simp [type_left, List.getElem?_range (size ▸ inside), List.getElem?_eq_getElem inside]
  · simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt inside), size ▸ Nat.le_of_not_lt inside]
theorem tables_before (put : reftype → reftype) : ∀ {tables : List table} {nulls : List ref_},
    ((tables.map fun table => (⟨table.tabletype_.at_, table.tabletype_.lim, put table.tabletype_.rt⟩ : tabletype)).zip nulls).map (fun x => tableinst.mk x.1 (.replicate x.1.lim.min.toNat x.2)) =
      (tables.zip ((tables.zip nulls).map fun (table, one) => (table.tabletype_.lim.min, List.replicate table.tabletype_.lim.min.toNat one))).map fun (table, size, refs) =>
        ⟨⟨table.tabletype_.at_, { table.tabletype_.lim with min := size }, put table.tabletype_.rt⟩, refs.toArray⟩
  | [], _ => rfl
  | _ :: _, [] => rfl
  | table :: tables, one :: nulls => by simpa using tables_before put (tables := tables) (nulls := nulls)
theorem datas_before : ∀ {datas : List data_}, (((List.replicate datas.length datatype.OK).zip (datas.map (·.bytes))).map fun x => datainst.mk ⟨x.2.toArray⟩) = datas.map fun data => ⟨⟨data.bytes.toArray⟩⟩
  | [] => rfl
  | _ :: datas => by simpa [List.replicate_succ] using datas_before (datas := datas)
/-- The instantiation leaves the module so, before its start runs. -/
theorem loading_written {s : store} {module : module_} {eas : List externaddr} {left : Leavings} (types : types_right module.types = true)
    (few : module.funcs.all (fun f => decide (f.typeidx_.toNat < (written_types module.types).length)) = true)
    (first : (module.globals.map (·.init)).mapM initial = some left.first) (nulls : (module.tables.map (·.init)).mapM (referred (functions_known s module eas)) = some left.nulls)
    (segments : ((module.elems.map (·.init)).mapM fun es => es.mapM (referred (functions_known s module eas))) = some left.segments)
    (exports : (allocexports ((unseen_of s module eas).bare s module eas) module.exports).isSome = true) :
    loading s module eas = some ((unseen_of s module eas).store s module (left.before module), (unseen_of s module eas).module s module eas) := by
  have size : (alloctypes module.types).length = (written_types module.types).length := (types_loaded types).size
  have all_types := types_all types
  have first_size := read_size first
  have null_size := read_size nulls
  have segment_size := read_size segments
  simp only [List.length_map] at first_size null_size segment_size
  simp only [loading, first, nulls, segments, Option.bind_eq_bind, Option.bind_some, allocmodule, tags_placed, globals_placed, memories_placed, tables_placed, datas_placed, elems_placed]
  rw [all_known (by simpa [size] using few)]
  simp only [Option.bind_some]
  obtain ⟨exported, exports_are⟩ := Option.isSome_iff_exists.mp exports
  refine Option.bind_eq_some_iff.mpr ⟨exported, Eq.trans (congrArg (allocexports · module.exports) ?_) exports_are, ?_⟩
  · simp [Unseen.bare, unseen_of, all_types, places_after, first_size, null_size, segment_size]
  · rw [show module.funcs.length = (module.funcs.map funccode.wasm).length by simp, allocated_functions (by simp)]
    simp only [Unseen.store, Unseen.module, exports_are, Option.getD_some, Leavings.before, Option.some.injEq, Prod.mk.injEq]
    refine (and_iff_right_of_imp fun same => ?_).mpr ?_
    · rw [same]
      congr 1
      · simp [unseen_of, named_by]
      · simp [held_by, unseen_of, named_by, Function.comp_def]
      · simp only [unseen_of, List.map_map]; rfl
      · exact congrArg (fun tables => (s.TABLES.toList ++ tables).toArray) (Eq.trans (by rw [List.map_map]; rfl) (tables_before (subst_all_reftype · (named_by module))))
      · have gave : exported = (allocexports ((unseen_of s module eas).bare s module eas) module.exports).getD [] := by rw [exports_are]; rfl
        rw [gave]; rfl
      · rw [datas_before]; rfl
      · simp [Unseen.elems, unseen_of, named_by, Function.comp_def]
      · simp [Unseen.structs]
      · simp [Unseen.arrays]
    · simp [Unseen.bare, unseen_of, all_types, places_after, first_size, null_size, segment_size]
/-- A start's code may be run in two parts. -/
theorem begin_parts {sources : List subtype} {m : moduleinst} {s between : store} {code : List instr} {n : Nat} (long : 8 ≤ (code.take n).length) (first : begin_ sources m s (code.take n) = some (between, []))
    (second : (code.drop n).foldlM (begun sources m) (between, []) = some z) : begin_ sources m s code = some z := by
  rw [← List.take_append_drop n code]
  generalize code.take n = one at *
  generalize code.drop n = other at *
  unfold begin_ at first
  split at first
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at first
    obtain ⟨table, at_table, place, at_segment, g, at_global, segment, there, held, kept, ⟨type, refs⟩, table_is, is⟩ := first
    split at is
    · next good =>
      obtain ⟨rfl, rfl, rfl, rfl, none, count⟩ := good
      simp only [List.cons_append, begin_, at_table, at_segment, at_global, there, kept, table_is, Option.bind_eq_bind, Option.bind_some, none, count, and_self, if_true, List.foldlM_append, is]; exact second
    · cases is
  · next other_kind =>
    unfold begin_
    split
    · next same =>
      match one, long with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ =>
        simp only [List.cons_append, List.cons.injEq] at same
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := same
        exact absurd rfl (other_kind _ _ _ _ _ _ _ _ _ _)
    · simp only [List.foldlM_append, first]; exact second
/-- What a start leaves that runs so, whatever its module's types and functions are. -/
theorem leaves_written {s : store} {module : module_} {eas : List externaddr} {left : Leavings} {f : func} (types : types_right module.types = true)
    (few : module.funcs.all (fun f => decide (f.typeidx_.toNat < (written_types module.types).length)) = true)
    (first : (module.globals.map (·.init)).mapM initial = some left.first) (nulls : (module.tables.map (·.init)).mapM (referred (functions_known s module eas)) = some left.nulls)
    (segments : ((module.elems.map (·.init)).mapM fun es => es.mapM (referred (functions_known s module eas))) = some left.segments)
    (exports : ∀ unseen : Unseen, (allocexports (unseen.bare s module eas) module.exports).isSome = true)
    (begins : (module.start_.bind fun start => module.funcs[start.funcidx_.toNat - (funcsxa eas).length]?) = some f)
    (run : ∀ unseen : Unseen, begin_ (written_types module.types) (unseen.module s module eas) (unseen.store s module (left.before module)) f.body = some (unseen.store s module left, [])) :
    leaves s module eas = some ((unseen_of s module eas).store s module left, (unseen_of s module eas).module s module eas) := by
  obtain ⟨start, starts, there⟩ := Option.bind_eq_some_iff.mp begins
  simp only [leaves, loading_written types few first nulls segments (exports _), starts, there, run, Option.bind_eq_bind, Option.bind_some, if_true]
rests_on leaves_written

/-! ### Found by compiled code -/

/-- A store of the two functions a program's module takes from its host and nothing else. -/
def host_store (one other : funcinst) : store := { FUNCS := #[one, other], TAGS := #[], GLOBALS := #[], MEMS := #[], TABLES := #[], DATAS := #[], ELEMS := #[], STRUCTS := #[], ARRAYS := #[], EXNS := #[] }
abbrev host_functions : List externaddr := [.FUNC 0, .FUNC 1]
/-- What the start of a program's module leaves after so many instructions, all of them unless said: it is run with types that are only their places. -/
def Leavings.of (module : module_) (instructions : Option Nat := none) : Option Leavings := do
  let nothing : moduleinst := ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩
  let one : funcinst := ⟨._DEF (.REC []) 0, nothing, .host ()⟩
  let s := host_store one one
  let known := referred (functions_known s module host_functions)
  let first ← (module.globals.map (·.init)).mapM initial
  let nulls ← (module.tables.map (·.init)).mapM known
  let segments ← (module.elems.map (·.init)).mapM (·.mapM known)
  let unseen : Unseen := ⟨fun i => ._DEF (.REC []) i, id, id, #[], #[], #[]⟩
  let leavings : Leavings := ⟨first, nulls, segments, [], [], [], []⟩
  let start ← module.start_
  let f ← module.funcs[start.funcidx_.toNat - 2]?
  let code := (instructions.map f.body.take).getD f.body
  let (after, stack) ← begin_ (written_types module.types) (unseen.module s module host_functions) (unseen.store s module (leavings.before module)) code
  if stack = [] then some { leavings with
    values := (after.GLOBALS.toList.drop module.globals.length).map (·.VALUE)
    structs := after.STRUCTS.toList.map fun one => (match one.TYPE with | ._DEF _ i => i, one.FIELDS.toList)
    arrays := code.filterMap fun | .ARRAY_NEW_DATA x y => some (x.toNat, y.toNat) | _ => none
    tables := after.TABLES.toList.map fun one => (one.TYPE.lim.min, one.REFS.toList) }
  else none
/-- The place near the middle of a start's code where nothing is on the stack. -/
def middle (module : module_) : Nat :=
  let size := ((module.start_.bind fun start => module.funcs[start.funcidx_.toNat - 2]?).map (·.body.length)).getD 0
  ((List.range size).find? fun n => size ≤ 2 * n && 8 ≤ n && (Leavings.of module n).isSome).getD size
end Language.Wasm
open Lean Wasm
quotes num vec_ ref_ val packval fieldval Language.Wasm.Leavings
/-- `module_remains name "file.wasm"`: `name`, what the start of the module the file holds leaves, and `name.halfway`, what is there after its first `name.half` instructions. -/
elab "module_remains " name:ident file:str : command => do
  let .ok module := Binary.parseModule (← IO.FS.readBinFile file.getString) | throwError "no module"
  let half := Language.Wasm.middle module
  let some halfway := Language.Wasm.Leavings.of module half | throwError "the module's start is not read"
  let some leavings := Language.Wasm.Leavings.of module | throwError "the module's start is not read"
  let called := (← getCurrNamespace) ++ name.getId
  let defined (ending : Name) (type value : Expr) := addDecl <| .defnDecl { name := called ++ ending, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  Elab.Command.liftTermElabM do
    defined .anonymous (mkConst ``Language.Wasm.Leavings) (toExpr leavings)
    defined `halfway (mkConst ``Language.Wasm.Leavings) (toExpr halfway)
    defined `half (mkConst ``Nat) (toExpr half)
