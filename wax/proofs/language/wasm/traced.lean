/- A module's start followed once from its first instruction to its last. What it makes is put in a row and what it writes is noted, and only at its end is
   that compared with what is said to be left: so a start of any length is followed in as much time as it is long. -/
import started
import leaving
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

/-- What a start has made and written so far, the last first, and how many structs and arrays the store has with them. -/
structure Trace where
  structs : List (Nat × List fieldval) := []
  made : Nat
  arrays : List (Nat × Nat) := []
  lettered : Nat
  writes : List (Nat × val) := []
  stack : List val := []
/-- One instruction followed in a module of these types and so many letters in each segment, given so many globals beside its own. -/
def Trace.next (sources : Nat → Option subtype) (lengths : Nat → Option Nat) (given own : Nat) (t : Trace) : instr → Option Trace
  | .CONST n => some { t with stack := number n :: t.stack }
  | .REF_NULL _ => some { t with stack := .ref .REF_NULL_ADDR :: t.stack }
  | .BINOP type operation => match t.stack with
    | .num (.CONST b) :: .num (.CONST a) :: stack => match binopTyped type operation a b with
      | [result] => some { t with stack := number result :: stack }
      | _ => none
    | _ => none
  | .GLOBAL_SET x => match t.stack with
    | v :: stack => if given ≤ x.toNat ∧ x.toNat < given + own then some { t with writes := (x.toNat - given, v) :: t.writes, stack } else none
    | [] => none
  | .STRUCT_NEW x => match sources x.toNat with
    | some (.SUB _ _ (.STRUCT fields)) => if fields.all (fun field => field.zt matches .valtype _) && fields.length ≤ t.stack.length then
        some { t with structs := (x.toNat, (t.stack.take fields.length).reverse.map .val) :: t.structs, made := t.made + 1, stack := .ref (.REF_STRUCT_ADDR t.made) :: t.stack.drop fields.length } else none
    | _ => none
  | .ARRAY_NEW_DATA x y => match t.stack, sources x.toNat, lengths y.toNat with
    | .num (.CONST (.I32 n)) :: .num (.CONST (.I32 i)) :: stack, some (.SUB _ _ (.ARRAY item)), some long => if item.zt = .packtype .I8 ∧ i = 0 ∧ n.toNat = long then
        some { t with arrays := (x.toNat, y.toNat) :: t.arrays, lettered := t.lettered + 1, stack := .ref (.REF_ARRAY_ADDR t.lettered) :: stack } else none
    | _, _, _ => none
  | _ => none

/-- The values after these writes, the last first. -/
def written_over (values : List val) (writes : List (Nat × val)) : List val := writes.foldr (fun w vs => vs.set w.1 w.2) values
theorem written_long (values : List val) : ∀ writes, (written_over values writes).length = values.length
  | [] => rfl
  | w :: writes => by simp only [written_over, List.foldr_cons, List.length_set]; exact written_long values writes
def Unseen.struct_made (unseen : Unseen) (one : Nat × List fieldval) : structinst := ⟨unseen.type one.1, one.2.toArray⟩
def Unseen.array_made (unseen : Unseen) (module : module_) (one : Nat × Nat) : arrayinst := ⟨unseen.type one.1, lettered (((module.datas[one.2]?).map (·.bytes)).getD [])⟩
/-- The store with what a start made and wrote so far, on what it began with. -/
def Trace.store (t : Trace) (unseen : Unseen) (first : store) (module : module_) (older : List globalinst) (values : List val) : store :=
  { first with
    GLOBALS := (older ++ held_by (module.globals.map (unseen.global ·.globaltype_)) (written_over values t.writes)).toArray
    STRUCTS := (first.STRUCTS.toList ++ t.structs.reverse.map unseen.struct_made).toArray
    ARRAYS := (first.ARRAYS.toList ++ t.arrays.reverse.map (unseen.array_made module)).toArray }

theorem held_written {types : List globaltype} {values : List val} {i : Nat} {type : globaltype} {old v : val} (at_ : (types.zip values)[i]? = some (type, old)) : held_by types (values.set i v) = (held_by types values).set i ⟨type, v⟩ := by
  have at_type := (List.getElem?_zip_eq_some.mp at_).1
  apply List.ext_getElem?; intro j
  simp only [held_by, List.getElem?_map, List.getElem?_set, List.length_map]
  by_cases same : i = j
  · subst same
    have few : i < (types.zip values).length := (List.getElem?_eq_some_iff.mp at_).1
    have few' : i < values.length := by simp at few; omega
    rw [ite_eq_left rfl, ite_eq_left few, show (types.zip (values.set i v))[i]? = some (type, v) from List.getElem?_zip_eq_some.mpr ⟨at_type, by simp [few']⟩]; rfl
  · rw [ite_eq_right same, ← List.getElem?_map, ← List.getElem?_map]
    simp only [List.getElem?_map, List.zip, List.getElem?_zipWith, List.getElem?_set, ite_eq_right same]

variable {unseen : Unseen} {s first : store} {module : module_} {eas : List externaddr} {older : List globalinst} {values : List val}
/-- What the store and the module are while the start is followed. -/
structure Following (s first : store) (module : module_) (eas : List externaddr) (older : List globalinst) (values : List val) (t : Trace) : Prop where
  datas : first.DATAS = (s.DATAS.toList ++ data_kept module).toArray
  older : older.length = s.GLOBALS.size + module.globals.length
  values : values.length = module.globals.length
  made : t.made = first.STRUCTS.size + t.structs.length
  lettered : t.lettered = first.ARRAYS.size + t.arrays.length

theorem place_after {before count x : Nat} {front : List Nat} (low : front.length ≤ x) (high : x < front.length + count) : (front ++ places_after before count)[x]? = some (before + (x - front.length)) := by
  rw [List.getElem?_append_right low, places_after, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Nat.add_comm]
theorem type_at {x : Nat} (few : x < (written_types module.types).length) : (unseen.module s module eas).TYPES[x]? = some (unseen.type x) := by
  simp [Unseen.module, Unseen.bare, List.getElem?_range few]
theorem next_begun {t t' : Trace} {instruction : instr} (following : Following s first module eas older values t)
    (is : t.next ((written_types module.types)[·]?) ((module.datas.map (·.bytes.length))[·]?) (globalsxa eas).length module.globals.length instruction = some t') :
    begun (written_types module.types) (unseen.module s module eas) (t.store unseen first module older values, t.stack) instruction = some (t'.store unseen first module older values, t'.stack) ∧ Following s first module eas older values t' := by
  obtain ⟨datas, older_is, values_are, made, lettered_⟩ := following
  unfold Trace.next at is
  split at is
  · cases is; exact ⟨rfl, datas, older_is, values_are, made, lettered_⟩
  · cases is; exact ⟨rfl, datas, older_is, values_are, made, lettered_⟩
  · split at is <;> try cases is
    next at_stack =>
    split at is <;> cases is
    next result =>
    exact ⟨by simp only [begun, at_stack, result]; rfl, datas, older_is, values_are, made, lettered_⟩
  · next x =>
    split at is <;> try cases is
    next v stack at_stack =>
    split at is <;> cases is
    next inside =>
    refine ⟨?_, datas, older_is, values_are, made, lettered_⟩
    have address : (unseen.module s module eas).GLOBALS[x.toNat]? = some (s.GLOBALS.size + module.globals.length + (x.toNat - (globalsxa eas).length)) := by
      simp only [Unseen.module, Unseen.bare, List.getElem?_toArray]; exact place_after inside.1 inside.2
    have few : x.toNat - (globalsxa eas).length < module.globals.length := by omega
    obtain ⟨⟨type, old⟩, at_⟩ : ∃ one, ((module.globals.map (unseen.global ·.globaltype_)).zip (written_over values t.writes))[x.toNat - (globalsxa eas).length]? = some one :=
      ⟨_, List.getElem?_eq_getElem (by simp [written_long, values_are, few])⟩
    simp only [begun, at_stack, address, Option.bind_eq_bind, Option.bind_some, Trace.store, List.getElem?_toArray, ← older_is]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [held_by, List.getElem?_map, at_, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    show (older ++ held_by _ _).toArray.set! _ _ = _
    rw [Array.set!_eq_setIfInBounds, List.setIfInBounds_toArray, List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ← held_written at_]
    rfl
  · next x =>
    split at is <;> try cases is
    next fields source =>
    split at is <;> cases is
    next good =>
    have few := (List.getElem?_eq_some_iff.mp source).1
    refine ⟨?_, datas, older_is, values_are, by simp [made]; omega, lettered_⟩
    simp only [begun, type_at few, source, Option.bind_eq_bind, Option.bind_some]
    refine Eq.trans (ite_eq_left (by exact good)) ?_
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, by simp [Trace.store, made]⟩
    simp [Trace.store, Unseen.struct_made]
  · next x y =>
    split at is <;> try cases is
    next n i stack _ _ item long at_stack source at_length =>
    split at is <;> cases is
    next good =>
    have few := (List.getElem?_eq_some_iff.mp source).1
    obtain ⟨data, at_data, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans at_length)
    have few' := (List.getElem?_eq_some_iff.mp at_data).1
    have place : (unseen.module s module eas).DATAS[y.toNat]? = some (s.DATAS.size + y.toNat) := by
      simpa [Unseen.module, Unseen.bare] using place_after (front := []) (before := s.DATAS.size) (Nat.zero_le y.toNat) (by simpa using few')
    have segment : (t.store unseen first module older values).DATAS[s.DATAS.size + y.toNat]? = some ⟨⟨data.bytes.toArray⟩⟩ := by
      simp only [Trace.store, datas, List.getElem?_toArray]
      rw [List.getElem?_append_right (by simp), Array.length_toList, Nat.add_sub_cancel_left]; simp [data_kept, at_data]
    refine ⟨?_, datas, older_is, values_are, made, by simp [lettered_]; omega⟩
    simp only [begun, at_stack, type_at few, place, segment, source, Option.bind_eq_bind, Option.bind_some]
    rw [ite_eq_left (by simpa using good)]
    simp [Trace.store, Unseen.array_made, lettered_, at_data]
  · cases is
theorem all_followed : ∀ {code : List instr} {t t' : Trace}, Following s first module eas older values t →
    code.foldlM (Trace.next ((written_types module.types)[·]?) ((module.datas.map (·.bytes.length))[·]?) (globalsxa eas).length module.globals.length) t = some t' →
    code.foldlM (begun (written_types module.types) (unseen.module s module eas)) (t.store unseen first module older values, t.stack) = some (t'.store unseen first module older values, t'.stack)
  | [], _, _, _, is => by cases is; rfl
  | one :: code, t, t', following, is => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at is ⊢
    obtain ⟨between, next, is⟩ := is
    obtain ⟨begins, following⟩ := next_begun (unseen := unseen) following next
    exact ⟨_, begins, all_followed following is⟩

/-- A start followed with all that is known at hand, so that nothing is asked again: the same as one instruction after the other. -/
def followed (sources : Nat → Option subtype) (lengths : Nat → Option Nat) (given own : Nat) :
    List instr → List (Nat × List fieldval) → Nat → List (Nat × Nat) → Nat → List (Nat × val) → List val → Option Trace
  | [], structs, made, arrays, lettered, writes, stack => some { structs, made, arrays, lettered, writes, stack }
  | .CONST n :: code, structs, made, arrays, lettered, writes, stack => followed sources lengths given own code structs made arrays lettered writes (number n :: stack)
  | .REF_NULL _ :: code, structs, made, arrays, lettered, writes, stack => followed sources lengths given own code structs made arrays lettered writes (.ref .REF_NULL_ADDR :: stack)
  | .BINOP type operation :: code, structs, made, arrays, lettered, writes, stack => match stack with
    | .num (.CONST b) :: .num (.CONST a) :: stack => match binopTyped type operation a b with
      | [result] => followed sources lengths given own code structs made arrays lettered writes (number result :: stack)
      | _ => none
    | _ => none
  | .GLOBAL_SET x :: code, structs, made, arrays, lettered, writes, stack => match stack with
    | v :: stack => if given ≤ x.toNat ∧ x.toNat < given + own then followed sources lengths given own code structs made arrays lettered ((x.toNat - given, v) :: writes) stack else none
    | [] => none
  | .STRUCT_NEW x :: code, structs, made, arrays, lettered, writes, stack => match sources x.toNat with
    | some (.SUB _ _ (.STRUCT fields)) => if fields.all (fun field => field.zt matches .valtype _) && fields.length ≤ stack.length then
        followed sources lengths given own code ((x.toNat, (stack.take fields.length).reverse.map .val) :: structs) (made + 1) arrays lettered writes (.ref (.REF_STRUCT_ADDR made) :: stack.drop fields.length) else none
    | _ => none
  | .ARRAY_NEW_DATA x y :: code, structs, made, arrays, lettered, writes, stack => match stack, sources x.toNat, lengths y.toNat with
    | .num (.CONST (.I32 n)) :: .num (.CONST (.I32 i)) :: stack, some (.SUB _ _ (.ARRAY item)), some long => if item.zt = .packtype .I8 ∧ i = 0 ∧ n.toNat = long then
        followed sources lengths given own code structs made ((x.toNat, y.toNat) :: arrays) (lettered + 1) writes (.ref (.REF_ARRAY_ADDR lettered) :: stack) else none
    | _, _, _ => none
  | _ :: _, _, _, _, _, _, _ => none
theorem followed_first {sources : Nat → Option subtype} {lengths : Nat → Option Nat} {given own : Nat} {one : instr} {code : List instr} {structs made arrays lettered writes stack} :
    followed sources lengths given own (one :: code) structs made arrays lettered writes stack =
      (Trace.next sources lengths given own ⟨structs, made, arrays, lettered, writes, stack⟩ one).bind fun t => followed sources lengths given own code t.structs t.made t.arrays t.lettered t.writes t.stack := by
  cases one <;> first
    | rfl
    | (simp only [followed, Trace.next]; repeat' split) <;> first | rfl | (exfalso; simp_all; done) | (simp_all; done)
theorem followed_is {sources : Nat → Option subtype} {lengths : Nat → Option Nat} {given own : Nat} : ∀ {code : List instr} {structs made arrays lettered writes stack},
    followed sources lengths given own code structs made arrays lettered writes stack = code.foldlM (Trace.next sources lengths given own) ⟨structs, made, arrays, lettered, writes, stack⟩
  | [], _, _, _, _, _, _ => rfl
  | one :: code, _, _, _, _, _, _ => by
    rw [followed_first, List.foldlM_cons]
    exact congrArg _ (funext fun _ => followed_is)

/-- The values after these writes, the first first, each past the one before. -/
def overwritten : List val → Nat → List (Nat × val) → List val
  | [], _, _ => []
  | values, _, [] => values
  | old :: values, place, (at_, v) :: writes => if at_ = place then v :: overwritten values (place + 1) writes else old :: overwritten values (place + 1) ((at_, v) :: writes)
def ascends : Nat → List (Nat × val) → Bool
  | _, [] => true
  | place, (at_, _) :: writes => decide (place ≤ at_) && ascends (at_ + 1) writes
theorem ascends_past : ∀ {writes : List (Nat × val)} {place : Nat}, ascends place writes = true → ∀ w ∈ writes, place ≤ w.1
  | [], _, _, _, member => by cases member
  | (at_, v) :: writes, place, up, w, member => by
    simp only [ascends, Bool.and_eq_true, decide_eq_true_eq] at up
    rcases List.mem_cons.mp member with rfl | member
    · exact up.1
    · have := ascends_past up.2 w member; omega
theorem ascends_later {writes : List (Nat × val)} {place : Nat} (up : ascends place writes = true) (first : ∀ w ∈ writes.head?, place < w.1) : ascends (place + 1) writes = true := by
  cases writes with
  | nil => rfl
  | cons w writes =>
    simp only [ascends, Bool.and_eq_true, decide_eq_true_eq] at up ⊢
    exact ⟨first w rfl, up.2⟩
theorem sets_past {old : val} {place : Nat} : ∀ {writes : List (Nat × val)} {values : List val}, (∀ w ∈ writes, place + 1 ≤ w.1) →
    writes.foldl (fun vs w => vs.set (w.1 - place) w.2) (old :: values) = old :: writes.foldl (fun vs w => vs.set (w.1 - (place + 1)) w.2) values
  | [], _, _ => rfl
  | w :: writes, values, past => by
    have := past w List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, show w.1 - place = w.1 - (place + 1) + 1 by omega, List.set_cons_succ]
    exact sets_past fun w member => past w (List.mem_cons_of_mem _ member)
theorem overwritten_is : ∀ {values : List val} {place : Nat} {writes : List (Nat × val)}, ascends place writes = true → overwritten values place writes = writes.foldl (fun vs w => vs.set (w.1 - place) w.2) values
  | [], place, writes, up => by
    unfold overwritten
    clear up
    induction writes with
    | nil => rfl
    | cons _ _ ih => exact ih
  | old :: values, _, [], _ => rfl
  | old :: values, place, (at_, v) :: writes, up => by
    unfold overwritten
    split
    · next is =>
      subst is
      simp only [ascends, Bool.and_eq_true] at up
      rw [List.foldl_cons, Nat.sub_self, List.set_cons_zero, sets_past (ascends_past up.2), overwritten_is up.2]
    · next no =>
      have later := ascends_later up fun w is => by cases is; have := ascends_past up _ List.mem_cons_self; simp only at this ⊢; omega
      rw [sets_past (ascends_past later), overwritten_is later]
theorem written_is {values : List val} {writes : List (Nat × val)} (up : ascends 0 writes = true) : written_over values writes.reverse = overwritten values 0 writes := by
  rw [overwritten_is up]; simp [written_over]

/-! ### At its end -/

/-- What a followed start leaves: its structs, its arrays and the values of its globals, if nothing is left on the stack. -/
def trace_ended (values : List val) (t : Trace) : Option (List (Nat × List fieldval) × List (Nat × Nat) × List val) :=
  if t.stack = [] ∧ ascends 0 t.writes.reverse then some (t.structs.reverse, t.arrays.reverse, overwritten values 0 t.writes.reverse) else none
/-- A start followed over these values from where nothing is made yet leaves what is said. -/
theorem trace_leaves {code : List instr} {left middle : Leavings} {sources : Nat → Option subtype} {lengths : Nat → Option Nat} {given own : Nat} {tables : Array tableinst}
    (sources_are : ∀ i, sources i = (written_types module.types)[i]?) (lengths_are : ∀ i, lengths i = (module.datas.map (·.bytes.length))[i]?)
    (given_is : given = (globalsxa eas).length) (own_is : own = module.globals.length)
    (none_yet : middle.structs = [] ∧ middle.arrays = []) (else_same : middle.first = left.first ∧ middle.segments = left.segments ∧ middle.tables = left.tables)
    (first_long : left.first.length = module.globals.length) (long : middle.values.length = module.globals.length)
    (is : (followed sources lengths given own code [] s.STRUCTS.size [] s.ARRAYS.size [] []).bind (trace_ended middle.values) = some (left.structs, left.arrays, left.values)) :
    code.foldlM (begun (written_types module.types) (unseen.module s module eas)) (unseen.store { s with TABLES := tables } module middle, []) = some (unseen.store { s with TABLES := tables } module left, []) := by
  obtain rfl : sources = ((written_types module.types)[·]?) := funext sources_are
  obtain rfl : lengths = ((module.datas.map (·.bytes.length))[·]?) := funext lengths_are
  subst given_is own_is
  rw [followed_is] at is
  obtain ⟨t, ran, ends⟩ := Option.bind_eq_some_iff.mp is
  unfold trace_ended at ends
  split at ends
  · next good =>
    obtain ⟨no_stack, up⟩ := good
    simp only [Option.some.injEq, Prod.mk.injEq] at ends
    obtain ⟨structs, arrays, values⟩ := ends
    have all := all_followed (unseen := unseen) (s := s) (first := unseen.store { s with TABLES := tables } module middle) (module := module) (eas := eas) (values := middle.values)
      (older := s.GLOBALS.toList ++ held_by (module.globals.map (·.globaltype_)) middle.first)
      ⟨rfl, by simp [held_by, else_same.1, first_long], long, by simp [Unseen.store, Unseen.structs, none_yet.1], by simp [Unseen.store, Unseen.arrays, none_yet.2]⟩ ran
    rw [no_stack] at all
    refine Eq.trans (congrArg (fun one => List.foldlM _ (one, []) code) ?_) (all.trans (congrArg (fun one => some (one, [])) ?_))
    · simp [Trace.store, written_over, Unseen.store]
    · have written := (written_is (values := middle.values) up).trans values
      rw [List.reverse_reverse] at written
      simp only [Trace.store, Unseen.store, written, structs, arrays, else_same.1]
      simp [Unseen.structs, Unseen.arrays, none_yet.1, none_yet.2, Unseen.tables, Unseen.elems, else_same.2.1, else_same.2.2]; exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · cases ends
rests_on trace_leaves
/-- What a start leaves that makes its table and is followed from there. -/
theorem leaves_traced {left tabled : Leavings} {f : func} {sources : Nat → Option subtype} {lengths : Nat → Option Nat} {given own : Nat} {tables : Array tableinst} (types : types_right module.types = true)
    (few : module.funcs.all (fun f => decide (f.typeidx_.toNat < (written_types module.types).length)) = true)
    (first : (module.globals.map (·.init)).mapM initial = some left.first) (nulls : (module.tables.map (·.init)).mapM (referred (functions_known s module eas)) = some left.nulls)
    (segments : ((module.elems.map (·.init)).mapM fun es => es.mapM (referred (functions_known s module eas))) = some left.segments)
    (exports : ∀ unseen : Unseen, (allocexports (unseen.bare s module eas) module.exports).isSome = true)
    (begins : (module.start_.bind fun start => module.funcs[start.funcidx_.toNat - (funcsxa eas).length]?) = some f)
    (long : TABLING ≤ (f.body.take TABLING).length)
    (made : ∀ unseen : Unseen, begin_ (written_types module.types) (unseen.module s module eas) (unseen.store s module (left.before module)) (f.body.take TABLING) = some (unseen.store { s with TABLES := tables } module tabled, []))
    (sources_are : ∀ i, sources i = (written_types module.types)[i]?) (lengths_are : ∀ i, lengths i = (module.datas.map (·.bytes.length))[i]?)
    (given_is : given = (globalsxa eas).length) (own_is : own = module.globals.length)
    (none_yet : tabled.structs = [] ∧ tabled.arrays = []) (else_same : tabled.first = left.first ∧ tabled.segments = left.segments ∧ tabled.tables = left.tables)
    (first_long : left.first.length = module.globals.length) (values_long : tabled.values.length = module.globals.length)
    (is : (followed sources lengths given own (f.body.drop TABLING) [] s.STRUCTS.size [] s.ARRAYS.size [] []).bind (trace_ended tabled.values) = some (left.structs, left.arrays, left.values)) :
    leaves s module eas = some ((unseen_of s module eas).store { s with TABLES := tables } module left, (unseen_of s module eas).module s module eas) :=
  leaves_written types few first nulls segments exports begins fun unseen =>
    begin_parts long (made unseen) (trace_leaves sources_are lengths_are given_is own_is none_yet else_same first_long values_long is)
rests_on leaves_traced

/-- A reference as a module writes it, where its own functions stand in a row from this address on: no list of them is looked through. -/
def pointed_at (given : List Nat) (count first : Nat) : expr → Option ref_
  | [.REF_FUNC x] => if x.toNat < given.length then (given[x.toNat]?).map .REF_FUNC_ADDR else if x.toNat < given.length + count then some (.REF_FUNC_ADDR (first + (x.toNat - given.length))) else none
  | [.REF_NULL _] => some .REF_NULL_ADDR
  | _ => none
theorem pointed_at_is {count first : Nat} (count_is : count = module.funcs.length) (first_is : first = s.FUNCS.size) : pointed_at (funcsxa eas) count first = referred (functions_known s module eas) := by
  subst count_is first_is
  funext e
  unfold pointed_at referred
  split
  · next x =>
    simp only [functions_known, List.getElem?_toArray, List.getElem?_append]
    split
    · rfl
    · split
      · next few => rw [List.getElem?_map, List.getElem?_range (by omega)]; simp [Nat.add_comm]
      · next many => rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
  · rfl
  · next no none_ =>
    split
    · exact absurd rfl (no _)
    · exact absurd rfl (none_ _)
    · rfl

/-- The table's part of a start, where the module is given the table: what the module brings stands behind what was there. -/
theorem table_begun {left : Leavings} {r : heaptype} {n : UInt32} {x b y : UInt32} {address : Nat} {type : tabletype} {refs : Array ref_} {brings : List ref_}
    (brought_ : (tablesxa eas)[x.toNat]? = some address) (there : s.TABLES[address]? = some ⟨type, refs⟩) (segment : left.segments[y.toNat]? = some brings) (declared : left.segments.length = module.elems.length)
    (ours : (globalsxa eas).length ≤ b.toNat ∧ b.toNat < (globalsxa eas).length + module.globals.length) (many : refs.size + brings.length < 2 ^ 32 - 1) (count : n.toNat = brings.length)
    (first_long : left.first.length = module.globals.length) (long : left.values.length = module.globals.length) :
    begin_ (written_types module.types) (unseen.module s module eas) (unseen.store s module left) [.REF_NULL r, .CONST (.I32 n), .TABLE_GROW x, .GLOBAL_SET b, .GLOBAL_GET b, .CONST (.I32 0), .CONST (.I32 n), .TABLE_INIT x y] =
      some (unseen.store { s with TABLES := s.TABLES.set! address ⟨{ type with lim := { type.lim with min := UInt64.ofNat (refs.size + brings.length) } }, refs ++ brings.toArray⟩ } module
        { left with values := left.values.set (b.toNat - (globalsxa eas).length) (number (.I32 (UInt32.ofNat refs.size))) }, []) := by
  have few : y.toNat < module.elems.length := declared ▸ (List.getElem?_eq_some_iff.mp segment).1
  have at_table : (unseen.module s module eas).TABLES[x.toNat]? = some address := by
    simp only [Unseen.module, Unseen.bare, List.getElem?_toArray]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp brought_).1]; exact brought_
  have at_segment : (unseen.module s module eas).ELEMS[y.toNat]? = some (s.ELEMS.size + y.toNat) := by
    simp [Unseen.module, Unseen.bare, places_after, List.getElem?_range few, Nat.add_comm]
  have at_held : (unseen.store s module left).ELEMS[s.ELEMS.size + y.toNat]? = some ⟨unseen.segment (module.elems[y.toNat]).reftype_, brings.toArray⟩ := by
    simp only [Unseen.store, List.getElem?_toArray]
    rw [List.getElem?_append_right (by simp)]
    simp only [Array.length_toList, Nat.add_sub_cancel_left, Unseen.elems, List.getElem?_map]
    rw [show (((module.elems.map (unseen.segment ·.reftype_)).zip left.segments)[y.toNat]?) = some (unseen.segment (module.elems[y.toNat]).reftype_, brings) from List.getElem?_zip_eq_some.mpr ⟨by simp [List.getElem?_eq_getElem few], segment⟩]
    rfl
  have in_store : address < s.TABLES.size := (Array.getElem?_eq_some_iff.mp there).1
  have there' : (unseen.store s module left).TABLES[address]? = some ⟨type, refs⟩ := by
    simp only [Unseen.store, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using in_store)]; simpa using there
  let start : Trace := { made := (unseen.store s module left).STRUCTS.size, lettered := (unseen.store s module left).ARRAYS.size, stack := [number (.I32 (UInt32.ofNat refs.size))] }
  have following : Following s (unseen.store s module left) module eas (s.GLOBALS.toList ++ held_by (module.globals.map (·.globaltype_)) left.first) left.values start :=
    ⟨rfl, by simp [held_by, first_long], long, rfl, rfl⟩
  have next := (next_begun (unseen := unseen) (instruction := .GLOBAL_SET b) following (t' := { start with writes := [(b.toNat - (globalsxa eas).length, number (.I32 (UInt32.ofNat refs.size)))], stack := [] })
    (by simp only [Trace.next, start]; rw [ite_eq_left ours])).1
  have begins : start.store unseen (unseen.store s module left) module (s.GLOBALS.toList ++ held_by (module.globals.map (·.globaltype_)) left.first) left.values = unseen.store s module left := by
    simp [Trace.store, start, written_over, Unseen.store]
  rw [begins] at next
  simp only [begun, start, Option.bind_eq_bind, Option.bind_eq_some_iff] at next
  obtain ⟨at_, at_global, held, there_held, next⟩ := next
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at next
  simp only [begin_, at_table, at_segment, at_global, at_held, there_held, there', Option.bind_eq_bind, Option.bind_some, List.foldlM_nil]
  rw [ite_eq_left ⟨trivial, trivial, trivial, trivial, by simpa using many, by simpa using count⟩]
  have globals := congrArg store.GLOBALS next
  simp only [Trace.store, written_over, List.foldr_cons, List.foldr_nil] at globals
  refine congrArg (fun one => some (one, [])) ?_
  rw [globals]
  simp only [Unseen.store, List.size_toArray]
  congr 1
  · simp only [Array.set!_eq_setIfInBounds]
    apply Array.ext'; simp [List.set_append_left, in_store, Unseen.tables]
rests_on table_begun

/-! ### Found by compiled code -/

/-- What a module is loaded beside: what it is given, and how much of each sort the store has by then. The first table it is given has so many functions. -/
structure Beside where
  given : List externaddr
  functions : Nat
  structs : Nat := 0
  arrays : Nat := 0
  filled : Nat := 0
/-- What a program's module is given: by its name what the library its instance is of has, and from this address on the functions the host has. -/
def brought (exports : List exportinst) (host : Nat) (program : module_) : List externaddr := (program.imports.foldl (init := (([] : List externaddr), host)) fun (given, next) one =>
  match exports.find? (·.NAME = one.name_) with
  | some there => (there.ADDR :: given, next)
  | none => (.FUNC next :: given, next + 1)).1.reverse
/-- What is left once the module's table is made, and what its start leaves. -/
def Leavings.of (module : module_) (beside : Beside) : Option (Leavings × Leavings) := do
  let known : moduleinst := { (⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩ : moduleinst) with FUNCS := (funcsxa beside.given ++ places_after beside.functions module.funcs.length).toArray }
  let first ← (module.globals.map (·.init)).mapM initial
  let nulls ← (module.tables.map (·.init)).mapM (referred known)
  let segments ← (module.elems.map (·.init)).mapM (·.mapM (referred known))
  let given := (globalsxa beside.given).length
  let start ← module.start_
  let f ← module.funcs[start.funcidx_.toNat - (funcsxa beside.given).length]?
  let .TABLE_GROW x ← f.body[2]? | none
  let .GLOBAL_SET b ← f.body[3]? | none
  let segment ← segments.head?
  let before := (⟨first, nulls, segments, [], [], [], []⟩ : Leavings).before module
  let ours := x.toNat - (tablesxa beside.given).length
  let tabled := { before with
    values := first.set (b.toNat - given) (number (.I32 (UInt32.ofNat (if x.toNat < (tablesxa beside.given).length then beside.filled else 0))))
    tables := if x.toNat < (tablesxa beside.given).length then before.tables else before.tables.modify ours fun (_, refs) => (UInt64.ofNat (refs.length + segment.length), refs ++ segment) }
  let sources := (written_types module.types).toArray
  let lengths := (module.datas.map (·.bytes.length)).toArray
  let (structs, arrays, values) ← (followed (sources[·]?) (lengths[·]?) given module.globals.length (f.body.drop TABLING) [] beside.structs [] beside.arrays [] []).bind (trace_ended tabled.values)
  some (tabled, { tabled with structs, arrays, values })
/-- What a program is loaded beside once its library is, where the host has so many functions, the first of them the library's. -/
def Beside.after (library program : module_) (hosts : Nat) : Option Beside := do
  let taken := library.imports.length
  let given := (List.range taken).map externaddr.FUNC
  let (_, left) ← Leavings.of library { given, functions := hosts }
  let nothing : moduleinst := ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩
  let instance_ := (⟨fun i => ._DEF (.REC []) i, id, id, #[], #[], #[]⟩ : Unseen).module (hosted (List.replicate hosts ⟨._DEF (.REC []) 0, nothing, .host ()⟩)) library given
  some { given := brought instance_.EXPORTS.toList taken program, functions := hosts + library.funcs.length, structs := left.structs.length, arrays := left.arrays.length, filled := (left.tables.map (·.2.length)).headD 0 }
end Language.Wasm
open Lean Wasm
quotes num vec_ ref_ val packval fieldval Language.Wasm.Leavings externaddr
/-- `name`, what the start of the module leaves, and `name.tabled`, what is there once its table is made, and `name.given`, what it is given. -/
def remains_defined (name : Name) (module : module_) (beside : Language.Wasm.Beside) : Elab.Command.CommandElabM Unit := do
  let some (tabled, leavings) := Language.Wasm.Leavings.of module beside | throwError "the module's start is not read"
  let called := (← getCurrNamespace) ++ name
  Elab.Command.liftTermElabM do
    let refs := Lean.mkConst ``ref_
    let ref_lists := mkApp (Lean.mkConst ``List [.zero]) refs
    let written (called : Name) (left : Language.Wasm.Leavings) : MetaM Unit := do
      let part (sort : String) := called ++ .mkSimple sort
      let segments ← left.segments.zipIdx.mapM fun (one, i) => pieces_of (part s!"segment_{i}") one
      discard <| defined called (Lean.mkConst ``Language.Wasm.Leavings) (mkAppN (Lean.mkConst ``Language.Wasm.Leavings.mk) #[← pieces_of (part "first") left.first, toExpr left.nulls, ← in_pieces (part "segments") ref_lists segments,
        ← pieces_of (part "values") left.values, ← pieces_of (part "structs") left.structs, ← pieces_of (part "arrays") left.arrays, toExpr left.tables])
    written called leavings
    written (called ++ `tabled) tabled
    discard <| defined (called ++ `given) (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``externaddr)) (← pieces_of (called ++ `given) beside.given)
def module_in (file : TSyntax `str) : Elab.Command.CommandElabM module_ := do
  let .ok module := Binary.parseModule (← IO.FS.readBinFile file.getString) | throwError "no module"
  return module
/-- `hosts_counted all taken "library.wasm" "program.wasm"`: `taken` counts the functions of the host the library takes, `all` those and the program's own, which it takes after them. -/
elab "hosts_counted " all:ident taken:ident library:str program:str : command => do
  let library ← module_in library
  let own := (← module_in program).imports.filter fun one => !library.exports.any (·.name_ == one.name_)
  Elab.Command.elabCommand (← `(def $taken : Nat := $(quote library.imports.length)
    def $all : Nat := $(quote (library.imports.length + own.length))))
/-- The number a term of a command stands for. -/
def number_meant (term : TSyntax `term) : Elab.Command.CommandElabM Nat := Elab.Command.liftTermElabM do
  let .lit (.natVal n) ← Meta.whnf (← Elab.Term.elabTermEnsuringType term (Lean.mkConst ``Nat)) | throwErrorAt term "no number"
  return n
/-- `module_remains name "file.wasm" of n`: what the start of the module the file holds leaves, all it is given being functions of its host, which has n. -/
elab "module_remains " name:ident file:str " of " hosts:term : command => do
  let module ← module_in file
  remains_defined name.getId module { given := (List.range module.imports.length).map .FUNC, functions := ← number_meant hosts }
/-- `module_remains name "file.wasm" after "library.wasm" of n`: the same of a program linked with this library, the first of the host's functions being the library's. -/
elab "module_remains " name:ident file:str &" after " library:str &" of " hosts:term : command => do
  let module ← module_in file
  let some beside := Language.Wasm.Beside.after (← module_in library) module (← number_meant hosts) | throwError "the library's start is not read"
  remains_defined name.getId module beside
