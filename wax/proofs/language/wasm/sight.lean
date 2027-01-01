/- What a module's instance shows of its store, by lookups: the values of its variables, the structs and arrays by the numbers of their types, its segments, its table and its functions. A large module's start is checked against these, for a list is walked at each lookup where a tree is not. -/
import halves
import computed
import leaving
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

structure Sight where
  globals : Nat → Option globaladdr
  values : Nat → Option val
  structs : Nat → Option (Nat × List fieldval)
  arrays : Nat → Option (Nat × List byte)
  segments : Nat → Option (List byte)
  table : Nat → Option ref_
  functions : Nat → Option funcaddr
structure Sight.Of (sight : Sight) (s : store) (m : moduleinst) : Prop where
  globals : ∀ x : Nat, m.GLOBALS[x]? = sight.globals x
  values : ∀ x : Nat, ((m.GLOBALS[x]?).bind fun address => (s.GLOBALS[address]?).map (·.VALUE)) = sight.values x
  structs : ∀ a : Nat, s.STRUCTS[a]? = (sight.structs a).bind fun one => (m.TYPES[one.1]?).map (⟨·, one.2.toArray⟩)
  arrays : ∀ a : Nat, s.ARRAYS[a]? = (sight.arrays a).bind fun one => (m.TYPES[one.1]?).map (⟨·, lettered one.2⟩)
  typed : ∀ a one, sight.structs a = some one → ∃ type, m.TYPES[one.1]? = some type
  segments : ∀ x : Nat, ((m.DATAS[x]?).bind (s.DATAS[·]?)) = (sight.segments x).map fun bytes => ⟨⟨bytes.toArray⟩⟩
  table : ∀ place, tabled_at s m place = sight.table place
  functions : ∀ x : Nat, m.FUNCS[x]? = sight.functions x

namespace Sight
variable (sight : Sight)
def value (x : globalidx) : Option val := sight.values x.toNat
def address (x : globalidx) : globaladdr := (sight.globals x.toNat).getD 0
def letters (a : structaddr) : arrayaddr := match (sight.structs a).bind fun one => (one.2[0]? : Option fieldval) with | some (.val (.ref (.REF_ARRAY_ADDR array))) => array | _ => 0
def text (v : Option val) : Option val × Option (Nat × List fieldval) × Option (Nat × List byte) := (v, sight.structs (pointed v), sight.arrays (sight.letters (pointed v)))
def meant (made : Listing) (t : String) (v : Option val) : Option val × Option (Nat × List fieldval) × Option (Nat × List byte) :=
  (some (.ref (.REF_STRUCT_ADDR (pointed v))),
    some (made.place.toNat, [.val (.ref (.REF_ARRAY_ADDR (sight.letters (pointed v)))), .val (number (.I32 0)), .val (number (.I32 (UInt32.ofNat t.toUTF8.size))), .val (number (.I32 0))]),
    some (made.items.toNat, t.toUTF8.data.toList))
def part (v : Option val) (i : Nat) : Option val := (sight.structs (pointed v)).bind fun one => match (one.2[i + 1]? : Option fieldval) with | some (.val part) => some part | _ => none
def inside (v : Option val) : Literal × Nat → val | (.truth yes, _) => number (.I32 (boolToU32 yes)) | (_, i) => .ref (.REF_STRUCT_ADDR (pointed (sight.part v i)))
def standing (v : Option val) (slot : Nat) : Bool := match (sight.structs (pointed v)).bind fun one => (one.2[0]? : Option fieldval) with
  | some (.val (.num (.CONST (.I32 n)))) => n = UInt32.ofNat slot
  | _ => false
def constant (made : Closure) (v : Option val) : Option (Nat × String) := made.slots.find? fun (slot, kind) => kind = made.kind && sight.standing v slot

/-- What a start leaves for one half of its program, as the instance shows it. -/
structure Began (places : Places) : Prop where
  texts : places.texts.items.map (fun (_, x) => sight.text (sight.value x)) = places.texts.items.map fun (t, x) => sight.meant (places.spelling.getD ⟨0, 0⟩) t (sight.value x)
  few : (places.texts.items.map (·.1) ++ places.within.map (·.1)).all (fun t => decide (t.toUTF8.size < 2 ^ 32)) = true
  spelled : (places.spelling.isSome || places.texts.items.isEmpty && places.within.isEmpty) = true
  cases : places.caseConstants.map (fun ((word, _), x) => ((places.cases.lookup word).map fun made : Shape => made.parts.map some, sight.value x, sight.structs (pointed (sight.value x)))) =
    places.caseConstants.map fun ((word, parts), x) => ((places.cases.lookup word).map fun _ => parts.map Literal.left, some (.ref (.REF_STRUCT_ADDR (pointed (sight.value x)))),
      (places.cases.lookup word).map fun made => (made.place.toNat, .val (number (.I32 made.tag)) :: (parts.zipIdx.map (sight.inside (sight.value x))).map .val))
  functions : places.functionConstants.map (fun (_, x) => (sight.value x, sight.structs (pointed (sight.value x)))) = places.functionConstants.map fun (key, x) => (some (.ref (.REF_STRUCT_ADDR (pointed (sight.value x)))),
    places.closing.bind fun place => (places.closures.lookup key).bind fun made => (sight.constant made (sight.value x)).map fun one => (place.toNat, [.val (number (.I32 (UInt32.ofNat one.1))), .val (.ref .REF_NULL_ADDR)]))
  alone : ((places.functionConstants.isEmpty || places.closing.isSome) && places.functionConstants.all fun (key, x) => (places.closures.lookup key).any fun made => made.kept.isNone && (sight.constant made (sight.value x)).isSome) = true
  within : places.within.map (fun (_, x, i) => sight.text (sight.part (sight.value x) i)) = places.within.map fun (t, x, i) => sight.meant (places.spelling.getD ⟨0, 0⟩) t (sight.part (sight.value x) i)
  literals : places.literals.items.map (fun (_, x) => sight.segments x.toNat) = places.literals.items.map fun (t, _) => some t.toUTF8.data.toList
  base : places.bases.map (fun (x, _) => sight.value x) = places.bases.map fun (_, far) => some (number (.I32 (0 + UInt32.ofNat far)))
  tabled : places.table.items.zipIdx.map (fun (_, place) => sight.table (0 + UInt32.ofNat place).toNat) = places.table.items.zipIdx.map fun (x, _) => (sight.functions x.toNat).map fun address => (.REF_FUNC_ADDR address : ref_)
  listed : places.table.items.all (fun x => (sight.functions x.toNat).isSome) = true
  flags : places.flags.map sight.value = places.flags.map fun _ => some (number (.I32 0))
/-- What it leaves for both halves. -/
structure Begins (program runtime : Places) : Prop where
  globals : distinct ((program.globals ++ runtime.globals).map sight.address) = true
  there : (program.globals ++ runtime.globals).all (fun x => (sight.value x).isSome) = true
  started : (program.started ++ runtime.started).all (fun x => !(marked ((program.globals ++ runtime.globals).map sight.address)).testBit (sight.address x)) = true
  same : runtime.spelling = program.spelling ∧ runtime.cases = program.cases ∧ runtime.classes = program.classes ∧ runtime.lists = program.lists ∧ runtime.closing = program.closing ∧ runtime.boxes = program.boxes
  known : (frozenOf program.cases program.closing runtime.closures program.boxes).all (frozenOf program.cases program.closing program.closures program.boxes).contains = true
  one : sight.Began program
  two : sight.Began runtime
end Sight

/-! ### So it is in the store -/

theorem mapped_so {f g : α → β} {f' g' : α → γ} {items : List α} (seen : items.map f = items.map g) (so : ∀ one, f one = g one → f' one = g' one) : items.map f' = items.map g' :=
  List.map_congr_left fun one among => so one (List.map_inj_left.mp seen one among)
namespace Sight.Of
variable {sight : Sight} {s : store} {m : moduleinst} (shown : sight.Of s m)
include shown
theorem value (x : globalidx) : value_at s m x = sight.value x := shown.values _
theorem struct (a : structaddr) : (∃ one type, sight.structs a = some one ∧ s.STRUCTS[a]? = some ⟨type, one.2.toArray⟩) ∨ sight.structs a = none ∧ s.STRUCTS[a]? = none := by
  have is := shown.structs a
  cases seen : sight.structs a with
  | none => exact .inr ⟨rfl, by rw [is, seen]; rfl⟩
  | some one => obtain ⟨type, known⟩ := shown.typed a one seen; exact .inl ⟨one, type, rfl, by rw [is, seen, Option.bind_some, known]; rfl⟩
theorem letters (a : structaddr) : lettering s a = sight.letters a := by
  rcases shown.struct a with ⟨⟨_, fields⟩, type, seen, is⟩ | ⟨seen, is⟩ <;> simp only [lettering, Sight.letters, seen, is, Option.bind_some, Option.bind_none, List.getElem?_toArray]
  rcases fields[0]? with _ | (_ | _) <;> try rfl
theorem part (v : Option val) (i : Nat) : part_at s v i = sight.part v i := by
  rcases shown.struct (pointed v) with ⟨⟨_, fields⟩, type, seen, is⟩ | ⟨seen, is⟩ <;> simp only [part_at, Sight.part, seen, is, Option.bind_some, Option.bind_none, List.getElem?_toArray]
  rcases fields[i + 1]? with _ | (_ | _) <;> rfl
theorem inside (v : Option val) : Literal.inside s v = sight.inside v := by
  funext ⟨one, i⟩; cases one <;> simp only [Literal.inside, Sight.inside, shown.part]
theorem standing (v : Option val) (slot : Nat) : standing_at s v slot = sight.standing v slot := by
  rcases shown.struct (pointed v) with ⟨⟨_, fields⟩, type, seen, is⟩ | ⟨seen, is⟩ <;> simp only [standing_at, Sight.standing, seen, is, Option.bind_some, Option.bind_none, List.getElem?_toArray]
  rcases fields[0]? with _ | (v | _) <;> try rfl
theorem constant (made : Closure) (v : Option val) : made.constant_at s v = sight.constant made v := by simp only [Closure.constant_at, Sight.constant, shown.standing]
theorem text {v : Option val} {made : Listing} {t : String} (is : sight.text v = sight.meant made t v) : text_seen s v = text_meant s m made t v := by
  simp only [Sight.text, Sight.meant, Prod.mk.injEq] at is
  obtain ⟨one, two, three⟩ := is
  simp only [text_seen, text_meant, shown.letters, shown.structs, shown.arrays, two, three, struct_of, array_of, Option.bind_some, ← one]
theorem began {places : Places} (is : sight.Began places) : Language.Wasm.Began s m places where
  texts := mapped_so is.texts fun _ one => by simp only [shown.value]; exact shown.text one
  few := is.few
  spelled := is.spelled
  cases := mapped_so is.cases fun ⟨⟨word, parts⟩, x⟩ one => by
    simp only [Prod.mk.injEq] at one
    obtain ⟨a, b, c⟩ := one
    simp only [shown.value, shown.structs, shown.inside, a, c, ← b]
    cases places.cases.lookup word <;> rfl
  functions := mapped_so is.functions fun ⟨key, x⟩ one => by
    simp only [Prod.mk.injEq] at one
    obtain ⟨b, c⟩ := one
    simp only [shown.value, shown.structs, shown.constant, c, ← b]
    cases places.closing <;> try rfl
    cases places.closures.lookup key <;> try rfl
    next made => simp only [Option.bind_eq_bind, Option.bind_some]; cases sight.constant made (sight.value x) <;> rfl
  alone := by simp only [shown.value, shown.constant]; exact is.alone
  within := mapped_so is.within fun _ one => by simp only [shown.value, shown.part]; exact shown.text one
  literals := mapped_so is.literals fun ⟨t, x⟩ one => by simp only [shown.segments, one, Option.map_some]
  base := mapped_so is.base fun _ one => by simp only [shown.value]; exact one
  tabled := mapped_so is.tabled fun _ one => by simp only [shown.table, shown.functions]; exact one
  listed := List.all_eq_true.mpr fun x among => by
    obtain ⟨_, is⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp is.listed x among)
    exact decide_eq_true (Array.getElem?_eq_some_iff.mp ((shown.functions _).trans is)).1
  flags := mapped_so is.flags fun _ one => by simp only [shown.value]; exact one
theorem address : Layout.address m = sight.address := by funext x; simp only [Layout.address, Sight.address, shown.globals]
theorem begins {program runtime : Places} (is : sight.Begins program runtime) (separate : separated m.TYPES program = true) (memory : memory_there s m = true) : Language.Wasm.Begins s m program runtime where
  separate
  globals := by rw [shown.address]; exact is.globals
  there := by simp only [shown.value]; exact is.there
  started := by rw [shown.address]; exact is.started
  same := is.same
  known := is.known
  memory
  one := shown.began is.one
  two := shown.began is.two
end Sight.Of
rests_on Sight.Of.begins

/-! ### Lists as trees, and rows of addresses -/

open Lean in
/-- `tree_of name : type := list`: the list's tree by its places, and `name_at`, that what is looked up in it is what the list has there. -/
elab "tree_of " name:ident " : " type:term " := " list:term : command => do
  let whole := (← getCurrNamespace) ++ name.getId
  Elab.Command.liftTermElabM do
    let type ← instantiateMVars (← Elab.Term.elabType type)
    let list ← instantiateMVars (← Elab.Term.elabTermEnsuringType list (mkApp (Lean.mkConst ``List [.zero]) type))
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    indexed_by_place whole type (← instantiateMVars list)
  let (is, at_) := (mkIdentFrom name (name.getId.appendAfter "_is"), mkIdentFrom name (name.getId.appendAfter "_at"))
  Elab.Command.elabCommand (← `(theorem $at_ : ($name).at_ = (($list : List $type)[·]?) := Shelf.indexed_is _ $is))
/-- What a row of an instance's addresses comes to, looked up by the place in the row. -/
theorem shown_row {row : List Nat} {seen : Nat → Option β} {values : List β} (is : row.map seen = values.map some) (x : Nat) : (row.toArray[x]?).bind seen = values[x]? := by
  have at_ := congrArg (·[x]?) is
  simp only [List.getElem?_map] at at_
  rw [List.getElem?_toArray]
  cases one : row[x]? <;> cases two : values[x]? <;> simp_all
/-- What one instance put into the store stands behind what was there and before what came after. -/
theorem placed_row {all before own after : List α} {seen : α → β} {from_ count : Nat} (is : all = before ++ own ++ after) (at_ : from_ = before.length) (many : count = own.length) :
    (places_after from_ count).map (fun address => (all.toArray[address]?).map seen) = (own.map seen).map some := by
  subst is at_ many
  apply List.ext_getElem?; intro i
  simp only [places_after, List.getElem?_map, List.getElem?_toArray]
  by_cases inside : i < own.length
  · rw [List.getElem?_range inside, Option.map_some, Option.map_some, Nat.add_comm, List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_append_left inside, List.getElem?_eq_getElem inside]; rfl
  · rw [List.getElem?_eq_none (by simpa using inside), List.getElem?_eq_none (Nat.le_of_not_lt inside)]; rfl
theorem placed_after {from_ count x : Nat} : (places_after from_ count)[x]? = if x < count then some (from_ + x) else none := by
  rw [places_after, List.getElem?_map]
  split
  · next inside => rw [List.getElem?_range inside, Option.map_some, Nat.add_comm]
  · next outside => rw [List.getElem?_eq_none (by simpa using outside)]; rfl
theorem held_values {types : List globaltype} {values : List val} (same : types.length = values.length) : (held_by types values).map (·.VALUE) = values := by
  rw [held_by, List.map_map]; exact List.map_snd_zip (Nat.le_of_eq same.symm)
/-- Two rows are the same where each half is: said by itself, so that no half is looked into. -/
theorem both_rows {one one' two two' : List α} (is : one = one') (is' : two = two') : one ++ two = one' ++ two' := by rw [is, is']
rests_on shown_row
rests_on placed_row
end Language.Wasm
