/- What a module's start leaves, said of the functions and the types its program stands in. -/
import shaping
import starting
import loaded
import index
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
variable {s s' : store} {module : module_} {m : moduleinst} {eas : List externaddr}

theorem leaves_from (is : leaves s module eas = some (s', m)) : ∃ between body stack, loading s module eas = some (between, m) ∧ begin_ (written_types module.types) m between body = some (s', stack) := by
  simp only [leaves, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
  obtain ⟨⟨between, m'⟩, loaded, _, _, f, _, ⟨after, stack⟩, runs, is⟩ := is
  split at is <;> cases is
  exact ⟨between, f.body, stack, loaded, runs⟩
theorem leaves_typed (is : leaves s module eas = some (s', m)) (types : types_right module.types = true) : Loaded (written_types module.types) m.TYPES.toList := by
  obtain ⟨_, _, _, loaded, _⟩ := leaves_from is
  obtain ⟨_, _, _, allocates⟩ := loading_allocates loaded
  obtain ⟨_, _, _, _, _, _, is⟩ := allocated allocates; rw [is]; exact types_loaded types
/-- A function of the module's own stands in the store as it is written. -/
theorem left_function (is : leaves s module eas = some (s', m)) {x : Nat} {f : func} (own : (funcsxa eas).length ≤ x) (there : module.funcs[x - (funcsxa eas).length]? = some f) :
    ∃ address type, m.FUNCS[x]? = some address ∧ s'.FUNCS[address]? = some ⟨type, m, .wasm f⟩ ∧ m.TYPES[f.typeidx_.toNat]? = some type := by
  obtain ⟨_, _, _, loaded, runs⟩ := leaves_from is
  obtain ⟨_, _, _, allocates⟩ := loading_allocates loaded
  rw [begin_functions runs]; exact function_there allocates own there

/-- The store holds this module, given so many functions: its types are those it writes, and each function of its own stands there as it is written. -/
structure Installation (s : store) (m : moduleinst) (module : module_) (imported : Nat) : Prop where
  typed : Loaded (written_types module.types) m.TYPES.toList
  function : ∀ {x : Nat} {f : func}, imported ≤ x → module.funcs[x - imported]? = some f → ∃ address type, m.FUNCS[x]? = some address ∧ s.FUNCS[address]? = some ⟨type, m, .wasm f⟩ ∧ m.TYPES[f.typeidx_.toNat]? = some type
theorem leaves_installs (is : leaves s module eas = some (s', m)) (types : types_right module.types = true) : Installation s' m module (funcsxa eas).length := ⟨leaves_typed is types, left_function is⟩

/-- The function type written at this place takes and gives so many values. -/
def function_type (written : Option subtype) (takes gives : Nat) : Bool := match written with
  | some (.SUB _ _ (.FUNC a b)) => decide (a.length = takes) && decide (b.length = gives)
  | _ => false
abbrev function_written (sources : List subtype) (x : typeidx) (takes gives : Nat) : Bool := function_type sources[x.toNat]? takes gives
theorem function_is {sources : List subtype} (loaded : Loaded sources m.TYPES.toList) (check : function_written sources x takes gives = true) (known : m.TYPES[x.toNat]? = some type) :
    ∃ a b, expanddt type = some (.FUNC a b) ∧ b.length = gives ∧ a.length = takes := by
  unfold function_written function_type at check
  split at check <;> try cases check
  next final supers a b written =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at check
  exact ⟨_, _, loaded.expands written (Array.getElem?_toList.trans known), by simpa using check.2, by simpa using check.1⟩
/-- So many bits hold each place of a module's lists, or the last ones are searched together. -/
def PLACE_BITS : Nat := 11
/-- The items of a list, by their places. -/
noncomputable def placed (items : List α) : Nat → Option α := (Index.among (by_places 0 items) PLACE_BITS).at_
/-- The places' types are looked up in a tree: a walk through the list for each takes 9 GB for the tool. -/
theorem shapes_from {sources : List subtype} {places : Places} (check : shapes_shown (placed sources) sources.length places = true) : shapes_written sources places = true := by
  rwa [placed, Index.at_is] at check
/-- The module's own functions at the entries' places take and give what the entries say. -/
noncomputable def entries_written (sources : List subtype) (imported : Nat) (entries : List Entry) : Bool :=
  entries.all fun (_, signature, f) => decide (imported ≤ signature.place.toNat) && function_type (placed sources f.typeidx_.toNat) signature.takes.length signature.gives.size

/-- Entries read off a module's file are the functions the loaded module calls. -/
theorem entries_installed {entries : List Entry} {imported : Nat} (is : Installation s' m module imported)
    (code : entries.map (fun entry => some entry.2.2) = entries.map fun entry => placed module.funcs (entry.2.1.place.toNat - imported))
    (check : entries_written (written_types module.types) imported entries = true) : Installed s'.FUNCS m entries := by
  intro key signature f member
  have same := List.map_inj_left.mp code _ member
  simp only [entries_written, placed, Index.at_is] at same check
  have written := List.all_eq_true.mp check _ member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at written
  obtain ⟨address, type, at_address, found, known⟩ := is.function written.1 same.symm
  obtain ⟨takes, gives, expands, b, a⟩ := function_is (is.typed) written.2 known
  exact ⟨address, _, takes, gives, at_address, found, rfl, rfl, expands, b, a, known⟩
rests_on entries_installed

/-! ### What stands at a loaded module's places, as equations a kernel computes -/

/-- What a global of the module holds. -/
def value_at (s : store) (m : moduleinst) (x : globalidx) : Option val := (m.GLOBALS[x.toNat]?).bind fun address => (s.GLOBALS[address]?).map (·.VALUE)
/-- The struct a value points to, and the array a text's struct does. -/
def pointed : Option val → structaddr | some (.ref (.REF_STRUCT_ADDR address)) => address | _ => 0
def lettering (s : store) (address : structaddr) : arrayaddr := match s.STRUCTS[address]? with
  | some kept => match (kept.FIELDS[0]? : Option fieldval) with | some (.val (.ref (.REF_ARRAY_ADDR array))) => array | _ => 0
  | none => 0
def struct_of (m : moduleinst) (x : typeidx) (fields : Array fieldval) : Option structinst := (m.TYPES[x.toNat]?).map (⟨·, fields⟩)
def array_of (m : moduleinst) (x : typeidx) (fields : Array fieldval) : Option arrayinst := (m.TYPES[x.toNat]?).map (⟨·, fields⟩)
/-- The globals a half's flags are: whether a constant is there. -/
def Places.flags (places : Places) : List globalidx := places.kept.map (·.filled) ++ places.shared.items.filterMap (·.2.filled)
/-- The globals the start writes once. -/
def Places.started (places : Places) : List globalidx := places.texts.items.map (·.2) ++ places.built.map (·.2) ++ places.bases.map (·.1)
/-- The table's function references. -/
def tabled_at (s : store) (m : moduleinst) (place : Nat) : Option ref_ := ((m.TABLES[0]?).bind (s.TABLES[·]?)).bind fun table : tableinst => (table.REFS[place]? : Option ref_)

/-- What a text's value points to: its struct and the array of its bytes. -/
def text_seen (s : store) (v : Option val) : Option val × Option structinst × Option arrayinst := (v, s.STRUCTS[pointed v]?, s.ARRAYS[lettering s (pointed v)]?)
/-- What the value of this text points to. -/
def text_meant (s : store) (m : moduleinst) (made : Listing) (t : String) (v : Option val) : Option val × Option structinst × Option arrayinst :=
  (some (.ref (.REF_STRUCT_ADDR (pointed v))),
    struct_of m made.place #[.val (.ref (.REF_ARRAY_ADDR (lettering s (pointed v)))), .val (number (.I32 0)), .val (number (.I32 (UInt32.ofNat t.toUTF8.size))), .val (number (.I32 0))],
    array_of m made.items (lettered t.toUTF8.data.toList))
/-- The part of a case at this place: its struct's fields begin with the tag. -/
def part_at (s : store) (v : Option val) (i : Nat) : Option val := (s.STRUCTS[pointed v]?).bind fun kept => match (kept.FIELDS[i + 1]? : Option fieldval) with | some (.val part) => some part | _ => none
/-- The type of a written part the start may leave. How a half writes its ints is its own matter, so none of an int is known here. -/
def Literal.left : Literal → Option Ty | .truth _ => some .truth | .text _ => some .text | .int _ => none
/-- A written part as its case's struct holds it. -/
def Literal.inside (s : store) (v : Option val) : Literal × Nat → val | (.truth yes, _) => number (.I32 (boolToU32 yes)) | (_, i) => .ref (.REF_STRUCT_ADDR (pointed (part_at s v i)))
/-- The constants that are cases, and those that are functions. -/
def Places.caseConstants (places : Places) : List ((String × List Literal) × globalidx) := places.built.filterMap fun | (.case word parts, x) => some ((word, parts), x) | _ => none
def Places.functionConstants (places : Places) : List (String × globalidx) := places.built.filterMap fun | (.function key, x) => some (key, x) | _ => none
/-- The texts that are parts of the cases a start leaves, each with its case's global and its place in it. -/
def Places.within (places : Places) : List (String × globalidx × Nat) := places.caseConstants.flatMap fun ((_, parts), x) => parts.zipIdx.filterMap fun | (.text t, i) => some (t, x, i) | _ => none

/-- Whether the struct a value points at starts with this place in the table. -/
def standing_at (s : store) (value : Option val) (slot : Nat) : Bool := match (s.STRUCTS[pointed value]?).bind fun kept => (kept.FIELDS[0]? : Option fieldval) with
  | some (.val (.num (.CONST (.I32 n)))) => n = UInt32.ofNat slot
  | _ => false

/-- The place in the table that a function built as a constant says. -/
def Closure.constant_at (made : Closure) (s : store) (v : Option val) : Option (Nat × String) := made.slots.find? fun (slot, kind) => kind = made.kind && standing_at s v slot
/-- What the start of a module leaves for one half of its program: its texts, its constants, its texts' bytes, its functions that
    are values, and no constant there yet. -/
structure Began (s : store) (m : moduleinst) (places : Places) : Prop where
  texts : places.texts.items.map (fun (_, x) => text_seen s (value_at s m x)) = places.texts.items.map fun (t, x) => text_meant s m (places.spelling.getD ⟨0, 0⟩) t (value_at s m x)
  few : (places.texts.items.map (·.1) ++ places.within.map (·.1)).all (fun t => decide (t.toUTF8.size < 2 ^ 32)) = true
  spelled : (places.spelling.isSome || places.texts.items.isEmpty && places.within.isEmpty) = true
  cases : places.caseConstants.map (fun ((word, _), x) => ((places.cases.lookup word).map fun made : Shape => made.parts.map some, value_at s m x, s.STRUCTS[pointed (value_at s m x)]?)) =
    places.caseConstants.map fun ((word, parts), x) => ((places.cases.lookup word).map fun _ => parts.map Literal.left, some (.ref (.REF_STRUCT_ADDR (pointed (value_at s m x)))),
      (places.cases.lookup word).bind fun made => struct_of m made.place (.val (number (.I32 made.tag)) :: (parts.zipIdx.map (Literal.inside s (value_at s m x))).map .val).toArray)
  functions : places.functionConstants.map (fun (_, x) => (value_at s m x, s.STRUCTS[pointed (value_at s m x)]?)) = places.functionConstants.map fun (key, x) => (some (.ref (.REF_STRUCT_ADDR (pointed (value_at s m x)))),
    (do struct_of m (← places.closing) #[.val (number (.I32 (UInt32.ofNat (← (← places.closures.lookup key).constant_at s (value_at s m x)).1))), .val (.ref .REF_NULL_ADDR)]))
  alone : ((places.functionConstants.isEmpty || places.closing.isSome) && places.functionConstants.all fun (key, x) => (places.closures.lookup key).any fun made => made.kept.isNone && (made.constant_at s (value_at s m x)).isSome) = true
  within : places.within.map (fun (_, x, i) => text_seen s (part_at s (value_at s m x) i)) =
    places.within.map fun (t, x, i) => text_meant s m (places.spelling.getD ⟨0, 0⟩) t (part_at s (value_at s m x) i)
  literals : places.literals.items.map (fun (_, x) => (m.DATAS[x.toNat]?).bind (s.DATAS[·]?)) = places.literals.items.map fun (t, _) => some ⟨t.toUTF8⟩
  base : places.bases.map (fun (x, _) => value_at s m x) = places.bases.map fun (_, far) => some (number (.I32 (0 + UInt32.ofNat far)))
  tabled : places.table.items.zipIdx.map (fun (_, place) => tabled_at s m (0 + UInt32.ofNat place).toNat) = places.table.items.zipIdx.map fun (x, _) => (m.FUNCS[x.toNat]?).map fun address => (.REF_FUNC_ADDR address : ref_)
  listed : places.table.items.all (fun x => decide (x.toNat < m.FUNCS.size)) = true
  flags : places.flags.map (value_at s m) = places.flags.map fun _ => some (number (.I32 0))

theorem value_at_is (h : value_at s m x = some v) : ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ kept.VALUE = v ∧ Layout.address m x = address := by
  simp only [value_at, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨address, at_address, kept, there, is⟩ := h
  exact ⟨address, kept, at_address, there, is, by simp [Layout.address, at_address]⟩
theorem struct_of_is (h : struct_of m x fields = some kept) : ∃ type, m.TYPES[x.toNat]? = some type ∧ kept = ⟨type, fields⟩ := by
  simp only [struct_of, Option.map_eq_some_iff] at h
  obtain ⟨type, known, rfl⟩ := h; exact ⟨type, known, rfl⟩

namespace Layout
variable {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {places : Places} {sources : List subtype}
/-- What a start left is what one half's heap begins with. -/
theorem started (numbers : layout.Numbers mine other functions first) (named : (layout.heap numbers).Named m places) (types : layout.types = fun x => m.TYPES[x.toNat]?) (loaded : Loaded sources m.TYPES.toList)
    (shapes : shapes_written sources places = true) (no_base : layout.base = 0) (at_memory : m.MEMS[0]? = some layout.memory) (outward : Outward functions m places) (began : Began first m places) (nothing : first.placed ++ first.others = [] ∧ first.arrays ++ first.otherArrays = [])
    (none_own : ∀ x ∈ places.started, ¬ mine.has (address m x) ∧ ¬ other.has (address m x)) : layout.Starts numbers m places := by
  have typed_at {x : typeidx} : layout.types x = m.TYPES[x.toNat]? := congrFun types x
  have spells {made : Listing} {t : String} {v : Option val} (spelling : places.spelling = some made) (few : t.toUTF8.size < 2 ^ 32) (same : text_seen first v = text_meant first m made t v) :
      v = some (.ref (.REF_STRUCT_ADDR (pointed v))) ∧ layout.spells first (.ref (.REF_STRUCT_ADDR (pointed v))) t := by
    simp only [text_seen, text_meant, Prod.mk.injEq] at same
    obtain ⟨is, struct, array⟩ := same
    simp only [shapes_written, shapes_shown, Bool.and_eq_true] at shapes
    obtain ⟨bytes, writes⟩ := Bool.and_eq_true_iff.mp (holds_known shapes.1.1.1.1.1.1.1 spelling :)
    obtain ⟨struct_type, _, struct_known, _⟩ := struct_is loaded writes
    obtain ⟨array_type, array_known, _⟩ := bytes_are loaded bytes
    simp only [struct_of, struct_known, Option.map_some] at struct
    simp only [array_of, array_known, Option.map_some] at array
    refine ⟨is, _, _, _, 0, _, _, _, rfl, struct, ?_, ?_, array, ?_, ?_, ?_, fun one is => ?_⟩
    · simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt few
    · simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few, show (0 : u32).toNat = 0 from rfl, Nat.zero_add]; exact Nat.le_of_lt few
    · intro i b is
      rw [_root_.Wasm.ByteArray.toList_eq_data_toList] at is
      simp only [lettered, List.getElem?_toArray, List.getElem?_map, show (0 : u32).toNat = 0 from rfl, Nat.zero_add, is, Option.map_some]
    · rw [nothing.1]; simp
    · rw [nothing.2]; simp
    · cases (named.spelling.symm.trans spelling).symm.trans is; exact typed_at.trans struct_known
  constructor
  · intro t x known
    have member := known
    obtain ⟨made, spelling⟩ := Option.isSome_iff_exists.mp ((Bool.or_eq_true _ _ ▸ began.spelled).resolve_right fun none => by
      rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp none).1] at member; cases member)
    obtain ⟨is, there_spelled⟩ := spells spelling (of_decide_eq_true (List.all_eq_true.mp began.few t (List.mem_append_left _ (List.mem_map_of_mem member)))) (by have is := List.map_inj_left.mp began.texts _ member; rw [spelling] at is; exact is)
    obtain ⟨address, kept, at_address, there, value, is_address⟩ := value_at_is is
    exact ⟨address, kept, at_address, is_address ▸ none_own x (by simp only [Places.started, List.mem_append, List.mem_map]; exact .inl (.inl ⟨_, member, rfl⟩)), there, value ▸ there_spelled⟩
  · intro one x known
    have listed := known
    have mine_not {address : globaladdr} (is : Layout.address m x = address) := is ▸ none_own x (by simp only [Places.started, List.mem_append, List.mem_map]; exact .inl (.inr ⟨_, listed, rfl⟩))
    cases one with
    | function key =>
      have member : (key, x) ∈ places.functionConstants := List.mem_filterMap.mpr ⟨_, listed, rfl⟩
      have same := List.map_inj_left.mp began.functions _ member
      simp only [Prod.mk.injEq] at same
      obtain ⟨is, struct⟩ := same
      obtain ⟨address, kept, at_address, there, value, is_address⟩ := value_at_is is
      refine ⟨address, kept, at_address, mine_not is_address, there, fun type typed => ?_⟩
      obtain ⟨made, at_closure, rfl⟩ := Option.map_eq_some_iff.mp typed
      have alone := Bool.and_eq_true_iff.mp began.alone
      obtain ⟨place, closing⟩ := Option.isSome_iff_exists.mp ((Bool.or_eq_true _ _ ▸ alone.1).resolve_left fun none => by rw [List.isEmpty_iff.mp none] at member; cases member)
      have at_places : places.closures.lookup key = some made := (congrArg (Table.lookup · key) named.closures).trans at_closure
      have keeps := List.all_eq_true.mp alone.2 _ member
      simp only [at_places, Option.any_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at keeps
      simp only [shapes_written, shapes_shown, Bool.and_eq_true] at shapes
      obtain ⟨type, _, type_known, _⟩ := struct_is loaded (holds_known (p := (struct_written sources · 2)) shapes.1.1.1.2 closing)
      obtain ⟨slot, found⟩ := Option.isSome_iff_exists.mp keeps.2
      have placed := List.mem_of_find?_eq_some found
      have as_made := List.find?_some found
      simp only [Bool.and_eq_true, decide_eq_true_eq] at as_made
      rw [← as_made.1]
      simp only [closing, at_places, found, struct_of, type_known, Option.bind_eq_bind, Option.bind_some, Option.map_some] at struct
      rw [value]
      exact .closure (beside := .ref .REF_NULL_ADDR) at_closure placed (named.closing.symm.trans closing) (typed_at.trans type_known) (by rw [struct]; simp [heap, no_base]) (.free at_closure keeps.1)
    | case word parts =>
    have member : ((word, parts), x) ∈ places.caseConstants := List.mem_filterMap.mpr ⟨_, listed, rfl⟩
    have same := List.map_inj_left.mp began.cases _ member
    simp only [Prod.mk.injEq] at same
    obtain ⟨types_are, is, struct⟩ := same
    obtain ⟨address, kept, at_address, there, value, is_address⟩ := value_at_is is
    refine ⟨address, kept, at_address, mine_not is_address, there, fun type typed => ?_⟩
    obtain ⟨made, at_case, rfl⟩ := Option.map_eq_some_iff.mp typed
    have at_places : places.cases.lookup word = some made := (congrArg (Table.lookup · word) named.cases).trans at_case
    simp only [at_places, Option.map_some, Option.some.injEq, Option.bind_some] at types_are struct
    have count : parts.length = made.parts.length := by simpa using (congrArg List.length types_are).symm
    simp only [shapes_written, shapes_shown, Bool.and_eq_true] at shapes
    have written := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shapes.1.1.1.1.1.1.2 _ (Table.mem at_places))
    obtain ⟨type, _, type_known, _⟩ := struct_is loaded written.1
    simp only [struct_of, type_known, Option.map_some] at struct
    rw [value]
    refine .case at_case (typed_at.trans type_known) struct (by simpa using count) (by simpa using count) fun i type part v type_is part_is v_is => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at part_is v_is
    obtain ⟨literal, literal_is, rfl⟩ := part_is
    obtain ⟨_, again, rfl⟩ := v_is
    cases literal_is.symm.trans again
    have left := congrArg (·[i]?) types_are
    simp only [List.getElem?_map, type_is, literal_is, Option.map_some, Option.some.injEq] at left
    cases literal with
    | int => cases left
    | truth yes => cases left; exact .truth
    | text t =>
      cases left
      have inside : (t, x, i) ∈ places.within := List.mem_flatMap.mpr ⟨_, member, List.mem_filterMap.mpr ⟨(.text t, i), List.mem_zipIdx_iff_getElem?.mpr literal_is, rfl⟩⟩
      obtain ⟨made, spelling⟩ := Option.isSome_iff_exists.mp ((Bool.or_eq_true _ _ ▸ began.spelled).resolve_right fun none => by
        rw [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp none).2] at inside; cases inside)
      simp only [Function.comp, Literal.inside, Nat.zero_add]
      exact .text (spells spelling (of_decide_eq_true (List.all_eq_true.mp began.few t (List.mem_append_right _ (List.mem_map_of_mem inside)))) (by have is := List.map_inj_left.mp began.within _ inside; rw [spelling] at is; exact is)).2
  · intro t x known
    have same := List.map_inj_left.mp began.literals _ known
    simpa [Option.bind_eq_some_iff] using same
  · intro x far known
    have is : value_at first m x = some (number (.I32 (0 + UInt32.ofNat far))) := List.map_inj_left.mp began.base _ known
    obtain ⟨address, kept, at_address, there, value, is_address⟩ := value_at_is is
    exact ⟨address, kept, at_address, is_address ▸ none_own x (List.mem_append_right _ (List.mem_map_of_mem known)), there, by rw [value, no_base]⟩
  · intro place x known
    have member : (x, place) ∈ places.table.items.zipIdx := List.mem_zipIdx_iff_getElem?.mpr known
    have same := List.map_inj_left.mp began.tabled _ member
    have inside := of_decide_eq_true (List.all_eq_true.mp began.listed x (List.mem_of_getElem? known))
    obtain ⟨address, at_address⟩ : ∃ address, m.FUNCS[x.toNat]? = some address := ⟨_, Array.getElem?_eq_getElem inside⟩
    simp only [tabled_at, at_address, Option.map_some, Option.bind_eq_some_iff] at same
    obtain ⟨table, ⟨at_table, at_module, there⟩, is⟩ := same
    exact ⟨at_table, table, address, at_module, there, at_address, by rw [no_base]; exact is⟩
  · exact at_memory
  · exact outward
rests_on started
end Layout
end Language.Wasm
