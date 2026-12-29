/- The code of patterns that ask for a list's items, or for a case inside those around it: a test leaves whether the value
   fits, then each name is written with its part of the value, a list's remaining items as a new list. A case inside others
   is taken out of them once, into a local of its own. The code that reads a part stands again wherever the part is used. -/
import patterns
import slices
import texts
namespace Language.Forms
mutual
/-- A pattern as the sieve that asks the same of its parts. -/
def Pattern.sieved : Pattern → Sieve
  | .case word parts => .case word none (Pattern.allSieved parts)
  | pattern => .whole pattern
def Pattern.allSieved : List Pattern → List Sieve | [] => [] | one :: more => one.sieved :: Pattern.allSieved more
end
mutual
/-- A sieve whose whole patterns ask nothing of a value's parts: each part has a sieve of its own. -/
def Sieve.apart : Sieve → Sieve
  | .whole pattern => pattern.sieved
  | .case word inside parts => .case word inside (Sieve.allApart parts)
  | .list before rest after => .list (Sieve.allApart before) rest (Sieve.allApart after)
def Sieve.allApart : List Sieve → List Sieve | [] => [] | one :: more => one.apart :: Sieve.allApart more
end
/-- It fits every value. -/
def Sieve.fits_any : Sieve → Bool | .whole .any | .whole (.name _) => true | _ => false

/-- Of sieves that each ask a whole pattern the first one a value fits is the first of those patterns. -/
theorem sifted_whole {objects : List Object} {value : Value} : ∀ (patterns : List Pattern) (results : List Form), sifted objects (patterns.map .whole) results value = match chosen patterns results value with
    | some (held, result) => (.fits (held.map fun one => (one.1, .value one.2)), result) | none => (.no, .nothing)
  | [], _ | _ :: _, [] => by simp [sifted, chosen]
  | pattern :: patterns, _ :: results => by
    simp only [List.map_cons, sifted, chosen, Sieve.held]
    cases pattern.held value with
    | none => exact sifted_whole patterns results
    | some _ => rfl
theorem takes_values : ∀ (held : List (String × Value)) (state : State), state.takes (held.map fun one => (one.1, .value one.2)) = state.hold held
  | [], _ => rfl
  | one :: held, state => takes_values held (state.write one.1 one.2)
/-- A match of patterns goes as the one of sieves that each ask a whole pattern. -/
theorem run_sieved {program : Program} {subject : Form} {patterns : List Pattern} {results : List Form} : ∀ (depth : Nat) (state : State),
    run program depth state (.fits subject patterns results) = run program depth state (.sifts subject (patterns.map .whole) results)
  | 0, _ => rfl
  | depth + 1, state => by
    simp only [run]
    split
    · simp only [sifted_whole]
      cases chosen patterns results _ with
      | none => rfl
      | some one => simp only [takes_values]
    · rfl
end Language.Forms
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State Pattern Form Sieve Fitting Taken Object itemsAt enough)

variable {functions : Array funcinst} {heap : Heap functions} {state state' : State} {value part : Value} {items parts : List Value} {item part_type : Ty}

/-! ### The code -/

/-- What a stretch of code uses of its module, by its places. -/
structure Used where
  functions : List funcidx := []
  globals : List globalidx := []
  data : List dataidx := []
/-- Where a module has what its patterns ask, its functions with it: those that take a slice of such a list, and those
    that take a value out of those of this case around it. A module linked with its library has one of its own and the
    library's, and a text may stand in it twice; code is read by the one it uses. -/
structure Sieving extends Places where
  slicing : Ty → List funcidx
  unwrapping : String → List funcidx
  called : Used := {}
def Sieving.sliced (m : Sieving) (item : Ty) : Option funcidx := (m.slicing item).find? (· ∈ m.called.functions)
def Sieving.unwraps (m : Sieving) (word : String) : Option funcidx := (m.unwrapping word).find? (· ∈ m.called.functions)

/-- The code that reads an item, from the code that reads the list and the code that gives the item's place. -/
def item_part (path : List instr) (made : Listing) (place : List instr) : List instr :=
  path ++ .STRUCT_GET none made.place 1 :: (path ++ .STRUCT_GET none made.place 2 :: (place ++ [.BINOP (.inn .I32) (.int .ADD), .ARRAY_GET none made.items]))
/-- The code of a list's count, and of a place counted from its end. -/
def count_part (path : List instr) (made : Listing) : List instr := path ++ [.STRUCT_GET none made.place 0]
def last_place (path : List instr) (made : Listing) (back : Nat) : List instr := count_part path made ++ [.CONST (.I32 (UInt32.ofNat back)), .BINOP (.inn .I32) (.int .SUB)]
/-- The parts of a case, its first item's place on, each with its type and the code that reads it. -/
def case_places (path : List instr) (place : typeidx) : List Ty → Nat → List (Ty × List instr)
  | [], _ => []
  | type :: types, at_ => (type, part_code path place at_) :: case_places path place types (at_ + 1)
/-- As many items from a place on, and as many up to the end. -/
def first_places (path : List instr) (made : Listing) (item : Ty) : Nat → Nat → List (Ty × List instr)
  | 0, _ => []
  | count + 1, at_ => (item, item_part path made [.CONST (.I32 (UInt32.ofNat at_))]) :: first_places path made item count (at_ + 1)
def last_places (path : List instr) (made : Listing) (item : Ty) : Nat → List (Ty × List instr)
  | 0 => []
  | back + 1 => (item, item_part path made (last_place path made (back + 1))) :: last_places path made item back

/-- Takes the node in this local out of those of this tag around it, by the function that does; most are in none. -/
def unwrapping (root : typeidx) (slot : localidx) (tag : u32) (helper : funcidx) : List instr :=
  [.LOCAL_GET slot, .REF_IS_NULL, .BR_IF 0, .LOCAL_GET slot, .STRUCT_GET none root 0, .CONST (.I32 tag), .RELOP (.inn .I32) (.int .NE), .BR_IF 0, .LOCAL_GET slot, .CALL helper, .LOCAL_SET slot]
/-- What a sieve for a case looks at: the code before it, the locals nothing may write from then on, the code that reads it; of
    the locals the code was seen to use the ones that are left. -/
def seen (m : Sieving) (slots : Slots) (size : Nat) (enum : String) : Option String → List localidx → List instr → List localidx → Option (List instr × List localidx × List instr × List localidx)
  | none, kept, path, used => some ([], kept, path, used)
  | some around, kept, path, slot :: used => match m.cases.lookup around, m.unwraps around with
    | some made, some helper => if made.enum = enum ∧ made.parts.head? = some (.enum enum) ∧ slots.unused slot ∧ slot ∉ kept ∧ slot.toNat < size then
        some (path ++ [.LOCAL_SET slot, .BLOCK (._RESULT none) (unwrapping m.root slot made.tag helper)], slot :: kept, [.LOCAL_GET slot], used) else none
    | _, _ => none
  | some _, _, _, [] => none

/-- The test whether a list has as many items as asked for. -/
def enough_test (path : List instr) (made : Listing) (fixed : Nat) (open_ : Bool) : List instr :=
  count_part path made ++ [.CONST (.I32 (UInt32.ofNat fixed)), .RELOP (.inn .I32) (.int (if open_ then .GE .U else .EQ))]

/-- The code of a text the program writes: a constant's, or that which makes it of its bytes. -/
def letters (m : Sieving) (t : String) : Option (List instr) := match m.texts.find? fun one => one.1 = t ∧ one.2 ∈ m.called.globals with
  | some (_, x) => some [.GLOBAL_GET x]
  | none => match m.spelling, m.literals.find? fun one => one.1 = t ∧ one.2 ∈ m.called.data with
    | some made, some (_, x) => if (UInt32.ofNat t.toUTF8.size).toNat = t.toUTF8.size then some (text_code made x (UInt32.ofNat t.toUTF8.size)) else none
    | _, _ => none

mutual
/-- The test whether the value this code reads fits, and the used locals left; none where a sieve's test is not known. -/
def asks (m : Sieving) (slots : Slots) (size : Nat) : Sieve → Ty → List localidx → List instr → List localidx → Option (List instr × List localidx)
  | .whole (.number n), .int, _, path, used => let word := UInt64.ofInt n
    if word.toBitVec.toInt = n ∧ Small n then some (path ++ [.CONST (.I64 word), .RELOP (.inn .I64) (.int .EQ)], used) else none
  | .whole (.truth yes), .truth, _, path, used => some (path ++ [.CONST (.I32 (boolToU32 yes)), .RELOP (.inn .I32) (.int .EQ)], used)
  | .whole (.text t), .text, _, path, used => match letters m t, m.equal.find? (· ∈ m.called.functions) with
    | some made, some place => some (path ++ (made ++ [.CALL place]), used)
    | _, _ => none
  | .case word inside parts, type, kept, path, used => match m.cases.lookup word with
    | some made => if type.there = .enum made.enum ∧ parts.length = made.parts.length then match seen m slots size made.enum inside kept path used with
        | some (before, kept, path, used) => match asks_all m slots size parts (case_places path made.place made.parts 0) kept used with
          | some (more, used) => some (before ++ (case_test m.root path made.tag ++ more), used)
          | none => none
        | none => none
      else none
    | none => none
  | .list before rest after, .list item, kept, path, used => match m.lists.lookup item with
    | some made => if before.length + after.length < 2 ^ 32 ∧ (rest.isSome = true ∨ after.isEmpty = true) then match asks_all m slots size before (first_places path made item before.length 0) kept used with
        | some (first, used) => match asks_all m slots size after (last_places path made item after.length) kept used with
          | some (last, used) => some (enough_test path made (before.length + after.length) rest.isSome ++ (first ++ last), used)
          | none => none
        | none => none
      else none
    | none => none
  | _, _, _, _, _ => none
/-- After a test, the tests of the parts, each run where all before it fit. -/
def asks_all (m : Sieving) (slots : Slots) (size : Nat) : List Sieve → List (Ty × List instr) → List localidx → List localidx → Option (List instr × List localidx)
  | sieve :: sieves, (type, path) :: places, kept, used => if sieve.fits_any then asks_all m slots size sieves places kept used else match asks m slots size sieve type kept path used with
    | some (test, used) => match asks_all m slots size sieves places kept used with
      | some (more, used) => some (.IF (._RESULT (some (.numtype (.inn .I32)))) test [.CONST (.I32 0)] :: more, used)
      | none => none
    | none => none
  | [], [], _, used => some ([], used)
  | _, _, _, _ => none
end

/-- The code that names what is left of a list between its first and its last items. -/
def binds_rest (m : Sieving) (size : Nat) (path : List instr) (made : Listing) (item : Ty) (first last : Nat) (kept : List localidx) : Option Pattern → Slots → List localidx → Option (List instr × Slots × List localidx)
  | some (.name key), slots, place :: used => match m.sliced item with
    | some x => if place ∉ kept ∧ slots.takes (.own key) place size (.list item) then
        some (path ++ .CONST (.I64 (UInt64.ofNat first)) :: (last_place path made (first + last) ++ [widen, .CALL x, .LOCAL_TEE place, .DROP]), (.own key, place, .list item) :: slots, used) else none
    | none => none
  | some (.name _), _, [] => none
  | _, slots, used => some ([], slots, used)
mutual
/-- The code that binds the sieve's names, each to a local nothing else is read from: the names known then, and the used locals left. -/
def binds (m : Sieving) (size : Nat) : Sieve → Ty → List localidx → List instr → Slots → List localidx → Option (List instr × Slots × List localidx)
  | .whole (.name key), type, kept, path, slots, place :: used =>
    if type ≠ .nothing ∧ place ∉ kept ∧ slots.takes (.own key) place size type then some (path ++ [.LOCAL_TEE place, .DROP], (.own key, place, type) :: slots, used) else none
  | .whole (.name _), _, _, _, _, [] | .whole (.case _ _), _, _, _, _, _ => none
  | .whole _, _, _, _, slots, used => some ([], slots, used)
  | .case word inside parts, type, kept, path, slots, used => match m.cases.lookup word with
    | some made => if type.there = .enum made.enum then match seen m slots size made.enum inside kept path used with
        | some (before, kept, path, used) => match binds_all m size parts (case_places path made.place made.parts 0) kept slots used with
          | some (more, slots, used) => some (before ++ more, slots, used)
          | none => none
        | none => none
      else none
    | none => none
  | .list before rest after, .list item, kept, path, slots, used => match m.lists.lookup item with
    | some made => if before.length + after.length < 2 ^ 32 then match binds_all m size before (first_places path made item before.length 0) kept slots used with
        | some (first, slots, used) => match binds_rest m size path made item before.length after.length kept rest slots used with
          | some (between, slots, used) => match binds_all m size after (last_places path made item after.length) kept slots used with
            | some (last, slots, used) => some (first ++ (between ++ last), slots, used)
            | none => none
          | none => none
        | none => none
      else none
    | none => none
  | .list _ _ _, _, _, _, _, _ => none
def binds_all (m : Sieving) (size : Nat) : List Sieve → List (Ty × List instr) → List localidx → Slots → List localidx → Option (List instr × Slots × List localidx)
  | sieve :: sieves, (type, path) :: places, kept, slots, used => match binds m size sieve type kept path slots used with
    | some (first, slots, used) => match binds_all m size sieves places kept slots used with
      | some (more, slots, used) => some (first ++ more, slots, used)
      | none => none
    | none => none
  | [], [], _, slots, used => some ([], slots, used)
  | _, _, _, _, _ => none
end

/-! ### Reading a part -/

/-- These locals hold what they held. -/
def Unmoved (kept : List localidx) (before after : Locals) : Prop := ∀ x ∈ kept, after[x.toNat]? = before[x.toNat]?
theorem Unmoved.trans (one : Unmoved kept a b) (two : Unmoved kept b c) : Unmoved kept a c := fun x among => (two x among).trans (one x among)
theorem Unmoved.set (no : x ∉ kept) : Unmoved kept locals (locals.set! x.toNat v) := fun y among => by
  have : x.toNat ≠ y.toNat := fun same => no (UInt32.toNat_inj.mp same ▸ among)
  simp [Array.set!_eq_setIfInBounds, this]

/-- The objects of a state and maybe more, all else that it shares the same. -/
def Extended (before after : State) : Prop := (∃ more, after.objects = before.objects ++ more) ∧ after.globals = before.globals ∧ after.world = before.world
theorem Extended.same {state : State} : Extended state state := ⟨⟨[], by simp⟩, rfl, rfl⟩
theorem Extended.trans {a b c : State} (one : Extended a b) (two : Extended b c) : Extended a c :=
  let ⟨⟨x, is⟩, g, w⟩ := one; let ⟨⟨y, is'⟩, g', w'⟩ := two; ⟨⟨x ++ y, by rw [is', is, List.append_assoc]⟩, g'.trans g, w'.trans w⟩
theorem Extended.items_at {a b : State} (h : Extended a b) (is : itemsAt a.objects value = some items) : itemsAt b.objects value = some items := by
  obtain ⟨⟨more, same⟩, _⟩ := h
  unfold itemsAt at *
  split at is <;> try cases is
  next address =>
  split at is <;> cases is
  next there => rw [same, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there]

/-- This code puts what stands for the value on the stack, in this store and every later one with these objects, wherever these locals hold what they hold here. -/
structure Fetched (heap : Heap functions) (m : moduleinst) (kept : List localidx) (state : State) (s : Memory) (locals : Locals) (path : List instr) (type : Ty) (value : Value) : Prop where
  stands : ∃ v, Stands heap s type value [v]
  reads : ∀ {state' : State} {s' : Memory} {locals' d stack rest after outcome}, Extended state state' → heap.Later s s' → Held heap state'.objects state'.globals state'.world s' → Unmoved kept locals locals' →
    Within d (s', ⟨locals', m⟩) (pushed stack) (path ++ rest) after outcome → ∃ v, Stands heap s' type value [v] ∧ Within d (s', ⟨locals', m⟩) (pushed (v :: stack)) rest after outcome
theorem Fetched.from (h : Fetched heap m kept state s locals path type value) (grown : Extended state state') (later : heap.Later s s') (same : Unmoved kept locals locals') : Fetched heap m kept state' s' locals' path type value :=
  ⟨let ⟨v, is⟩ := h.stands; ⟨v, is.later later⟩, fun more after held still => h.reads (grown.trans more) (later.trans after) held (same.trans still)⟩
theorem fetched_local (stands : Stands heap s type value [v]) (at_ : At locals x v) (among : x ∈ kept) : Fetched heap m kept state s locals [.LOCAL_GET x] type value :=
  ⟨⟨v, stands⟩, fun _ later _ same h => ⟨v, stands.later later, straight_ends (code := [.LOCAL_GET _]) (by rw [straight_get (show At _ x v from (same x among).trans at_)]; rfl) h⟩⟩

/-- A part of a case is read as the case is. -/
theorem Fetched.case_part {made : Shape} (h : Fetched heap m kept state s locals path type (.case word parts)) (typed : heap.Typed m) (its : type.there = .enum made.enum) (known : heap.cases.lookup word = some made)
    (type_is : made.parts[i]? = some part_type) (part_is : parts[i]? = some part) : Fetched heap m kept state s locals (part_code path made.place i) part_type part := by
  have there : ∀ {s : Memory} {v}, Stands heap s type (.case word parts) [v] → ∃ (kind : deftype) (address : structaddr) (vs : List val) (w : val), v = .ref (.REF_STRUCT_ADDR address) ∧ heap.types made.place = some kind ∧ s.STRUCTS[address]? = some ⟨kind, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ ∧ vs[i]? = some w ∧ Stands heap s part_type part [w] := by
    intro s v stands
    rcases stands.when_there its with ⟨no, _⟩ | stands
    · cases no
    obtain ⟨found, made', kind, address, _, vs, same, rfl, known', enum, kind_is, there, parts_count, vs_count, stand⟩ := stands.of_case
    cases same
    cases known.symm.trans known'
    have inside : i < made.parts.length := (List.getElem?_eq_some_iff.mp type_is).1
    have found : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    exact ⟨kind, address, vs, _, rfl, kind_is, there, found, stand i _ _ _ type_is part_is found⟩
  obtain ⟨_, same_type, its_type, valid, few, _⟩ := typed _ _ _ (.inl ⟨known, rfl⟩)
  have inside : i < made.parts.length := (List.getElem?_eq_some_iff.mp type_is).1
  refine ⟨let ⟨v, is⟩ := h.stands; let ⟨_, _, _, w, _, _, _, _, is⟩ := there is; ⟨w, is⟩, fun grown later held same run => ?_⟩
  rw [part_code, List.append_assoc] at run
  obtain ⟨v, is, run⟩ := h.reads grown later held same run
  obtain ⟨kind, address, vs, w, rfl, kind_is, struct_, found, is⟩ := there is
  cases kind_is.symm.trans same_type
  refine ⟨w, is, get_ends struct_ ?_ (cast_ends its_type valid struct_ run)⟩
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp [found]

theorem itemsAt_is {objects : List Object} (h : itemsAt objects value = some items) : ∃ place, value = .object place ∧ objects[place]? = some (.list items) := by
  unfold itemsAt at h
  split at h <;> try cases h
  split at h <;> cases h
  next there => exact ⟨_, rfl, there⟩

/-- The count of a list is that of its items. -/
theorem Fetched.count (h : Fetched heap m kept state s locals path (.list item) value) (is : itemsAt state.objects value = some items) {state' : State} {s' : Memory} (grown : Extended state state') (later : heap.Later s s')
    (held : Held heap state'.objects state'.globals state'.world s') (same : Unmoved kept locals locals') (run : Within d (s', ⟨locals', m⟩) (pushed stack) (count_part path made ++ rest) after outcome) :
    ∃ count : u32, count.toNat = items.length ∧ Within d (s', ⟨locals', m⟩) (pushed (number (.I32 count) :: stack)) rest after outcome := by
  rw [count_part, List.append_assoc] at run
  obtain ⟨v, stands, run⟩ := h.reads grown later held same run
  obtain ⟨place, address, type, span, kept, found, rfl, rfl, _, object, struct_, _, _, _, _, count, _⟩ := held.list_ stands
  obtain ⟨_, same, there⟩ := itemsAt_is (grown.items_at is)
  cases same
  cases object.symm.trans there
  exact ⟨_, count, get_ends struct_ (by simp [Span.fields]) run⟩

/-- This code gives this place, wherever these locals hold what they hold here. -/
def Places_at (heap : Heap functions) (m : moduleinst) (kept : List localidx) (state : State) (s : Memory) (locals : Locals) (code : List instr) (n : Nat) : Prop :=
  ∀ {state' : State} {s' : Memory} {locals' d stack rest after outcome}, Extended state state' → heap.Later s s' → Held heap state'.objects state'.globals state'.world s' → Unmoved kept locals locals' →
    Within d (s', ⟨locals', m⟩) (pushed stack) (code ++ rest) after outcome → ∃ w : u32, w.toNat = n ∧ Within d (s', ⟨locals', m⟩) (pushed (number (.I32 w) :: stack)) rest after outcome
theorem places_const (few : n < 2 ^ 32) : Places_at heap m kept state s locals [.CONST (.I32 (UInt32.ofNat n))] n := fun _ _ _ _ run =>
  ⟨_, by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few], straight_ends (code := [.CONST _]) rfl run⟩
theorem Fetched.from_end (h : Fetched heap m kept state s locals path (.list item) value) (is : itemsAt state.objects value = some items) (few : back < 2 ^ 32) (enough : back ≤ items.length) :
    Places_at heap m kept state s locals (last_place path made back) (items.length - back) := fun grown later held same run => by
  rw [last_place, List.append_assoc] at run
  obtain ⟨count, count_is, run⟩ := h.count is grown later held same run
  have back_is : (UInt32.ofNat back).toNat = back := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]
  refine ⟨count - UInt32.ofNat back, ?_, straight_ends (code := [.CONST _, .BINOP _ _]) (by rfl) run⟩
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, back_is, count_is]; exact enough), back_is, count_is]

/-- An item of a list is read as the list is. -/
theorem Fetched.list_item (h : Fetched heap m kept state s locals path (.list item) value) (held0 : Held heap state.objects state.globals state.world s) (is : itemsAt state.objects value = some items) (place : Places_at heap m kept state s locals code i) (item_is : items[i]? = some part) :
    Fetched heap m kept state s locals (item_part path made code) item part := by
  have there : ∀ {state' : State} {s : Memory} {v}, Extended state state' → Held heap state'.objects state'.globals state'.world s → Stands heap s (.list item) value [v] → ∃ (place : Nat) (address : structaddr) (type : deftype) (span : Span) (array : arrayinst) (w : val),
      value = .object place ∧ v = .ref (.REF_STRUCT_ADDR address) ∧ s.placed[place]? = some (address, .list item) ∧ s.STRUCTS[address]? = some ⟨type, span.fields⟩ ∧ s.ARRAYS[span.array]? = some array ∧
      array.FIELDS.size < 2 ^ 32 ∧ span.start.toNat + i < array.FIELDS.size ∧ array.FIELDS[span.start.toNat + i]? = some (.val w) ∧ Stands heap s item part [w] := by
    intro state' s v grown held stands
    obtain ⟨place, address, type, span, array, found, rfl, rfl, placed, object, struct_, _, at_array, few, _, count, room, _, _, are⟩ := held.list_ stands
    obtain ⟨_, same, there⟩ := itemsAt_is (grown.items_at is)
    cases same
    cases object.symm.trans there
    obtain ⟨w, at_w, good⟩ := are _ _ item_is
    exact ⟨_, _, _, _, _, _, rfl, rfl, placed, struct_, at_array, few, (Array.getElem?_eq_some_iff.mp at_w).1, at_w, good⟩
  refine ⟨let ⟨v, stands⟩ := h.stands; let ⟨_, _, _, _, _, w, _, _, _, _, _, _, _, _, good⟩ := there .same held0 stands; ⟨w, good⟩, fun grown later held same run => ?_⟩
  simp only [item_part, List.append_assoc, List.cons_append] at run
  obtain ⟨v, stands, run⟩ := h.reads grown later held same run
  obtain ⟨at_, address, type, span, array, w, is_, rfl, placed, struct_, at_array, few, inside, at_w, good⟩ := there grown held stands
  have run := get_ends struct_ (at_ := 1) (v := .ref (.REF_ARRAY_ADDR span.array)) (by simp [Span.fields]) run
  obtain ⟨v, stands, run⟩ := h.reads grown later held same run
  obtain ⟨at', address', _, _, _, _, is', rfl, placed', _⟩ := there grown held stands
  cases is_.symm.trans is'
  cases placed.symm.trans placed'
  have run := get_ends struct_ (at_ := 2) (v := number (.I32 span.start)) (by simp [Span.fields]) run
  obtain ⟨n, n_is, run⟩ := place grown later held same run
  have at_n : (span.start + n).toNat = span.start.toNat + i := by rw [UInt32.toNat_add, n_is]; omega
  rw [← at_n] at at_w
  exact ⟨w, good, looks_ends (code := [.BINOP _ _, .ARRAY_GET none _]) (by looking [at_array, -UInt32.toNat_add, at_w]) run⟩

/-- Each of these parts is read by its code. -/
def Fetched_all (heap : Heap functions) (m : moduleinst) (kept : List localidx) (state : State) (s : Memory) (locals : Locals) : List (Ty × List instr) → List Value → Prop
  | [], [] => True
  | (type, path) :: places, part :: parts => Fetched heap m kept state s locals path type part ∧ Fetched_all heap m kept state s locals places parts
  | _, _ => False
theorem Fetched_all.from : ∀ {places : List (Ty × List instr)} {parts : List Value}, Fetched_all heap m kept state s locals places parts → Extended state state' → heap.Later s s' → Unmoved kept locals locals' → Fetched_all heap m kept state' s' locals' places parts
  | [], [], _, _, _, _ => trivial
  | _ :: _, _ :: _, h, grown, later, same => ⟨h.1.from grown later same, Fetched_all.from h.2 grown later same⟩
theorem Fetched.case_all {made : Shape} (h : Fetched heap m kept state s locals path type (.case word parts)) (typed : heap.Typed m) (its : type.there = .enum made.enum) (known : heap.cases.lookup word = some made) (count : parts.length = made.parts.length) :
    ∀ {i : Nat} {types : List Ty} {values : List Value}, made.parts.drop i = types → parts.drop i = values → Fetched_all heap m kept state s locals (case_places path made.place types i) values := by
  intro i types
  induction types generalizing i with
  | nil =>
    intro values none is
    have := congrArg List.length none
    have : values = [] := by rw [← is]; exact List.drop_eq_nil_of_le (by simp at this; omega)
    subst this; trivial
  | cons one types ih =>
    intro values here is
    have inside : i < made.parts.length := by have := congrArg List.length here; simp at this; omega
    rw [List.drop_eq_getElem_cons inside] at here
    rw [List.drop_eq_getElem_cons (by omega)] at is
    cases here; cases is
    exact ⟨h.case_part typed its known (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem (by omega)), ih rfl rfl⟩
theorem Fetched.first_all (h : Fetched heap m kept state s locals path (.list item) value) (held : Held heap state.objects state.globals state.world s) (is : itemsAt state.objects value = some items) :
    ∀ {count at_ : Nat}, at_ + count ≤ items.length → at_ + count < 2 ^ 32 → Fetched_all heap m kept state s locals (first_places path made item count at_) ((items.drop at_).take count)
  | 0, _, _, _ => by simp [first_places, Fetched_all]
  | count + 1, at_, inside, few => by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    exact ⟨h.list_item held is (places_const (by omega)) (List.getElem?_eq_getElem (by omega)), h.first_all held is (by omega) (by omega)⟩
theorem Fetched.last_all (h : Fetched heap m kept state s locals path (.list item) value) (held : Held heap state.objects state.globals state.world s) (is : itemsAt state.objects value = some items) :
    ∀ {back : Nat}, back ≤ items.length → back < 2 ^ 32 → Fetched_all heap m kept state s locals (last_places path made item back) (items.drop (items.length - back))
  | 0, _, _ => by simp [last_places, Fetched_all]
  | back + 1, inside, few => by
    rw [List.drop_eq_getElem_cons (by omega), show items.length - (back + 1) + 1 = items.length - back by omega]
    exact ⟨h.list_item held is (h.from_end is few inside) (List.getElem?_eq_getElem (by omega)), h.last_all held is (by omega) (by omega)⟩

/-! ### Taking a case out of those around it -/

/-- The function at this place takes a value out of those of this case around it. -/
def Heap.Unwraps (heap : Heap functions) (m : moduleinst) (word : String) (x : funcidx) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under} {made : Shape} {value : Value} {v type rest after outcome}, heap.ready s → heap.cases.lookup word = some made → made.parts.head? = some (.enum made.enum) →
    Stands heap s (.enum made.enum) value [v] → Within d (s, own) (under ++ pushed [v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ v', Stands heap s (.enum made.enum) (value.unwrapped word) [v'] ∧ Within d (s, own) (under ++ pushed [v']) rest after outcome

theorem unwrapped_other (other : found ≠ word) : (Value.case found parts).unwrapped word = .case found parts := by simp [Value.unwrapped, other]

/-- What stands where a value of the enum may be missing, once it is there. -/
theorem Stands.back {type : Ty} (h : Stands heap s (.enum key) value [v]) (is : type.there = .enum key) : Stands heap s type value [v] := by
  unfold Ty.there at is
  split at is
  · cases is; exact .present rfl h
  · subst is; exact h

theorem unwrapping_ends {made : Shape} {type : Ty} (ready : heap.ready s) (tagged : heap.Tagged) (known : heap.cases.lookup around = some made) (opens : heap.Unwraps m around helper) (its : type.there = .enum made.enum) (inner : made.parts.head? = some (.enum made.enum))
    (stands : Stands heap s type value [v]) (inside : slot.toNat < locals.size) (at_ : At locals slot v) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (.BLOCK (._RESULT none) (unwrapping root slot made.tag helper) :: rest) after outcome) :
    ∃ w, Stands heap s type (value.unwrapped around) [w] ∧ Within d (s, ⟨locals.set! slot.toNat (some w), m⟩) (pushed stack) rest after outcome := by
  have as_was : locals.set! slot.toNat (some v) = locals := by
    obtain ⟨low, is⟩ := Array.getElem?_eq_some_iff.mp at_
    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_def, dite_eq_left low, ← is]; exact Array.set_getElem_self low
  obtain ⟨lower, between, ending, given, less, run, leaves, h⟩ := block_ends h
  have get {stack rest after outcome} (h : Within lower (s, ⟨locals, m⟩) (pushed stack) (.LOCAL_GET slot :: rest) after outcome) : Within lower (s, ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome :=
    straight_ends (code := [.LOCAL_GET _]) (by rw [straight_get at_]; rfl) h
  have left (run : between = ((s : store), ⟨locals, m⟩) ∧ ending = .branch 0 (pushed [])) : Within d (s, ⟨locals.set! slot.toNat (some v), m⟩) (pushed stack) rest after outcome := by
    obtain ⟨rfl, rfl⟩ := run
    rw [leaves_here leaves] at h
    rw [as_was]
    exact h.higher (Nat.le_of_lt less)
  have run := get (stack := []) (by simpa [unwrapping] using run)
  rcases stands.when_there its with ⟨rfl, rfl⟩ | there
  · have run := jump_ends (absent_ends run)
    simp only [show ((1 : u32) = 0) = False from eq_false (by decide), ite_false] at run
    exact ⟨_, stands, left run⟩
  obtain ⟨found, made', kind, address, parts, vs, rfl, rfl, known', enum, kind_is, struct_, parts_count, vs_count, stand⟩ := there.of_case
  have run := jump_ends (present_ends run)
  simp only [ite_true] at run
  have run := get_ends struct_ (at_ := 0) (v := number (.I32 made'.tag)) (by simp) (get run)
  have run := straight_ends (code := [.CONST (.I32 made.tag), .RELOP (.inn .I32) (.int .NE)]) (stack' := [number (.I32 (boolToU32 (made'.tag != made.tag)))]) (rest := .BR_IF 0 :: _) (locals' := locals) rfl run
  have run := jump_ends run
  by_cases same : made'.tag = made.tag
  · rw [ite_eq_left (by simp [same, boolToU32])] at run
    cases tagged _ _ _ _ known' known same
    obtain ⟨address', at_address, does⟩ := opens
    obtain ⟨_, run⟩ := call_reference at_address (get run)
    obtain ⟨w, stands', run⟩ := does (under := []) ready known inner there (by simpa using run)
    have run := straight_ends (locals := locals) (stack := [w]) (stack' := []) (code := [.LOCAL_SET slot]) (locals' := locals.set! slot.toNat (some w)) (rest := []) (by simp [straight, inside]) (by simpa using run)
    obtain ⟨rfl, rfl⟩ := ends_done run
    cases leaves
    exact ⟨w, stands'.back its, (by simpa using h : Within lower _ _ _ _ _).higher (Nat.le_of_lt less)⟩
  · have other : found ≠ around := fun is => by subst is; cases known.symm.trans known'; exact same rfl
    rw [ite_eq_right (by simp [same, boolToU32])] at run
    exact ⟨_, by rw [unwrapped_other other]; exact stands, left run⟩

/-- After the code that comes before a sieve for a case, what it looks at is read from where it says. -/
theorem seen_ends {places : Sieving} {pins : Pins} (cases_is : places.cases = heap.cases) (tagged : heap.Tagged) (opens : ∀ word, ∀ x ∈ places.unwrapping word, heap.Unwraps m word x) (is : seen places slots size enum inside kept path used = some (lead, kept', path', used'))
    (ready : heap.ready s) (good : Good heap pins size slots state s locals) (its : type.there = .enum enum) (fetch : Fetched heap m kept state s locals path type value) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (lead ++ rest) after outcome) :
    ∃ locals', Good heap pins size slots state s locals' ∧ Unmoved kept locals locals' ∧ (∀ x ∈ kept, x ∈ kept') ∧ Fetched heap m kept' state s locals' path' type (value.within inside) ∧ Within d (s, ⟨locals', m⟩) (pushed stack) rest after outcome := by
  unfold seen at is
  split at is
  · cases is; exact ⟨locals, good, fun _ _ => rfl, fun _ => id, fetch, h⟩
  · split at is <;> try cases is
    next around _ _ slot _ _ _ made helper known helps =>
    split at is <;> cases is
    next right =>
    obtain ⟨rfl, inner, unused, new, inside⟩ := right
    rw [cases_is] at known
    rw [List.append_assoc] at h
    obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
    have h := straight_ends (code := [.LOCAL_SET slot]) (locals' := locals.set! slot.toNat (some v)) (stack' := stack) (by simp [straight, good.size_is, inside]) h
    obtain ⟨w, stands', h⟩ := unwrapping_ends ready tagged known (opens _ _ (List.mem_of_find?_eq_some helps)) its inner stands (by rw [size_set, good.size_is]; exact inside) (at_same (by rw [good.size_is]; exact inside)) h
    refine ⟨_, (good.scratch unused).scratch unused, (Unmoved.set new).trans (.set new), fun _ => List.mem_cons_of_mem _, ?_, h⟩
    exact fetched_local stands' (at_same (by rw [size_set, good.size_is]; exact inside)) List.mem_cons_self
  · cases is

/-- One round of the function that does: where the value in its parameter is of the case, the first part takes its place. -/
def unwrapping_round (root : typeidx) (made : Shape) : List instr :=
  [.LOCAL_GET 0, .REF_IS_NULL, .BR_IF 1, .LOCAL_GET 0, .STRUCT_GET none root 0, .CONST (.I32 made.tag), .RELOP (.inn .I32) (.int .NE), .BR_IF 1,
    .LOCAL_GET 0, .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX made.place)), rfl⟩, .STRUCT_GET none made.place 1, .LOCAL_SET 0, .BR 0]
def unwrapped_code (root : typeidx) (made : Shape) : List instr := [.BLOCK (._RESULT none) [.LOOP (._RESULT none) (unwrapping_round root made)], .LOCAL_GET 0]
theorem unwrapping_rounds {made : Shape} (ready : heap.ready s) (typed : heap.Typed m) (tagged : heap.Tagged) (known : heap.cases.lookup around = some made) (inner : made.parts.head? = some (.enum made.enum)) :
    ∀ (d : Nat) {value : Value} {v after outcome}, Stands heap s (.enum made.enum) value [v] → Within d (s, ⟨#[some v], m⟩) [] [.LOOP (._RESULT none) (unwrapping_round root made)] after outcome →
      ∃ w, Stands heap s (.enum made.enum) (value.unwrapped around) [w] ∧ after = ((s : store), ⟨#[some w], m⟩) ∧ outcome = .branch 0 (pushed []) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d lower_ =>
  intro value v after outcome stands h
  obtain ⟨lower, between, ending, given, less, run, leaves, h⟩ := loop_ends h
  obtain ⟨found, made', kind, address, parts, vs, rfl, rfl, known', enum, kind_is, struct_, parts_count, vs_count, stand⟩ := stands.of_case
  have get {stack rest after outcome} (h : Within lower (s, ⟨#[some (.ref (.REF_STRUCT_ADDR address))], m⟩) (pushed stack) (.LOCAL_GET 0 :: rest) after outcome) :
      Within lower (s, ⟨#[some (.ref (.REF_STRUCT_ADDR address))], m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome := straight_ends (code := [.LOCAL_GET _]) rfl h
  have run := jump_ends (present_ends (get (stack := []) (by simpa [unwrapping_round] using run)))
  simp only [ite_true] at run
  have run := get_ends struct_ (at_ := 0) (v := number (.I32 made'.tag)) (by simp) (get run)
  have jumped := jump_ends (straight_ends (code := [.CONST (.I32 made.tag), .RELOP (.inn .I32) (.int .NE)]) (stack' := [number (.I32 (boolToU32 (made'.tag != made.tag)))]) (rest := .BR_IF 1 :: _) (locals' := #[_]) rfl run)
  by_cases same : made'.tag = made.tag
  · rw [ite_eq_left (by simp [same, boolToU32])] at jumped
    cases tagged _ _ _ _ known' known same
    cases known'.symm.trans known
    have at_first := List.head?_eq_getElem? ▸ inner
    have some_part : 0 < made.parts.length := (List.getElem?_eq_some_iff.mp at_first).1
    obtain ⟨_, same_type, its_type, valid, few, _⟩ := typed _ _ _ (.inl ⟨known, rfl⟩)
    cases kind_is.symm.trans same_type
    match parts, parts_count, vs, vs_count with
    | [], count, _, _ | _, _, [], count => simp at count; omega
    | part :: parts, _, w :: vs, _ =>
      have run := get_ends struct_ (at_ := 1) (v := w) (by simp) (cast_ends its_type valid struct_ (get jumped))
      have run := straight_ends (stack := [w]) (stack' := []) (code := [.LOCAL_SET 0]) (locals' := #[some w]) (rest := [.BR 0]) rfl run
      obtain ⟨rfl, rfl⟩ := ends_branch run
      have given_is : given = [.LOOP (._RESULT none) (unwrapping_round root made)] := by
        generalize is : pushed [] = stack at leaves
        cases leaves with
        | here none => simp [List.length_eq_zero_iff.mp none]
        | outer no => simp at no
      subst given_is
      obtain ⟨w', stands', rfl, rfl⟩ := lower_ lower less (stand 0 _ _ _ at_first rfl rfl) (by simpa using h)
      exact ⟨w', by simpa [Value.unwrapped, Value.firstUnwrapped] using stands', rfl, rfl⟩
  · rw [ite_eq_right (by simp [same, boolToU32])] at jumped
    have other : found ≠ around := fun is => by subst is; cases known.symm.trans known'; exact same rfl
    obtain ⟨rfl, rfl⟩ := jumped
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact ⟨_, by rw [unwrapped_other other]; exact stands, rfl, rfl⟩
/-- The function whose code that is does it. -/
theorem unwrapped_unwraps {made : Shape} {callee : funcinst} (tagged : heap.Tagged) (typed_ : heap.Typed m) (known : heap.cases.lookup around = some made) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 1 ∧ gives.length = 1) (code : callee.CODE = .wasm ⟨place, [], unwrapped_code root made⟩) (home : callee.MODULE = m) : heap.Unwraps m around x := by
  subst home
  refine ⟨address, at_address, fun {d s own under made' value v type rest after outcome} ready known' inner stands h => ?_⟩
  cases known.symm.trans known'
  obtain ⟨lower, between, inside, less, body, fallen, gone, _⟩ := reference_ends (arguments := [v]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  obtain ⟨_, mid, ending, given, less', run, leaves, body⟩ := block_ends (z := (s, ⟨#[some v], callee.MODULE⟩)) (stack := []) (by simpa [unwrapped_code] using body)
  obtain ⟨w, stands', rfl, rfl⟩ := unwrapping_rounds ready typed_ tagged known inner _ stands run
  rw [leaves_here leaves] at body
  obtain ⟨rfl, rfl⟩ := ends_done (straight_ends (stack := []) (stack' := [w]) (code := [.LOCAL_GET 0]) (locals' := #[some w]) (rest := []) rfl (by simpa using body))
  exact ⟨w, stands', (gone [w] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt less)⟩
rests_on unwrapped_unwraps

/-! ### The tests -/

/-- Whether a value fits, where that is said. -/
def _root_.Language.Forms.Fitting.says : Fitting → Option Bool | .fits _ => some true | .no => some false | .unsaid => none
theorem says_and {one two : Fitting} : (one.and two).says = match one.says with | some true => two.says | other => other := by cases one <;> cases two <;> rfl
theorem says_whole {pattern : Pattern} {objects : List Object} : ((Sieve.whole pattern).held objects value).says = some (pattern.held value).isSome := by
  rw [Sieve.held]; cases pattern.held value <;> rfl

theorem says_no {fitting : Fitting} (h : fitting.says = some false) : fitting = .no := by cases fitting <;> first | rfl | cases h
/-- What stands ready where a test is run, and what it leaves: whether the value fits, no local written that is read from. -/
def Asked (heap : Heap functions) (pins : Pins) (size : Nat) (s : Memory) (m : moduleinst) (kept : List localidx) (slots : Slots) (state : State) (locals : Locals) (said : Option Bool) (d : Nat) (stack : List val) (rest : List instr) (after : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  ∃ (s' : Memory) (locals' : Locals) (yes : Bool), heap.Quiet s s' ∧ Good heap pins size slots state s' locals' ∧ Unmoved kept locals locals' ∧ said = some yes ∧
    Within d (s', ⟨locals', m⟩) (pushed (number (.I32 (boolToU32 yes)) :: stack)) rest after outcome

/-- What a sieve's code asks of the module: its functions do what they are called for. -/
structure Sieving.Serves (places : Sieving) (heap : Heap functions) (m : moduleinst) (room : Language.Forms.Room) : Prop where
  serves : heap.Serves m places.toPlaces room
  tagged : heap.Tagged
  unwraps : ∀ word, ∀ x ∈ places.unwrapping word, heap.Unwraps m word x
  slices : ∀ item, ∀ x ∈ places.slicing item, heap.Operates m x "list_slice" [.list item, .int, .int] (.list item)

theorem case_asked {type : Ty} {asked : Shape} (ready : heap.ready s) (tagged : heap.Tagged) (good : Good heap pins size slots state s locals) (known : heap.cases.lookup word = some asked) (its : type.there = .enum asked.enum)
    (fetch : Fetched heap m kept state s locals path type value) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (case_test root path asked.tag ++ rest) after outcome) :
    ∃ yes : Bool, (yes = true ↔ ∃ parts, value = .case word parts ∧ parts.length = asked.parts.length) ∧ (yes = false → ∀ parts, value ≠ .case word parts) ∧ Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 yes)) :: stack)) rest after outcome := by
  rw [case_test, List.append_assoc] at h
  obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
  rcases stands.when_there its with ⟨rfl, rfl⟩ | there
  · obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends (absent_ends h)
    have body : Within d (s, ⟨locals, m⟩) (pushed []) ([.CONST (.I32 0)] ++ []) between inside := by simpa using body
    obtain ⟨rfl, rfl⟩ := ends_done (straight_ends (stack' := [number (.I32 0)]) (locals' := locals) rfl body)
    cases leaves
    exact ⟨false, by simp, fun _ _ => nofun, truths (by simpa [boolToU32] using h)⟩
  obtain ⟨found, made, kind, address, parts, vs, rfl, rfl, known', enum, kind_is, struct_, parts_count, vs_count, stand⟩ := there.of_case
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends (present_ends h)
  simp only [ite_true] at body
  obtain ⟨v', stands', body⟩ := fetch.reads (stack := []) .same (.same ready) good.objects (fun _ _ => rfl) (by simpa using body)
  rcases stands'.when_there its with ⟨no, _⟩ | there'
  · cases no
  obtain ⟨_, made', kind', address', _, vs', same, rfl, known'', _, _, struct', _⟩ := there'.of_case
  cases same
  cases known'.symm.trans known''
  have body := get_ends struct' (at_ := 0) (v := number (.I32 made.tag)) (by simp) body
  have body := straight_ends (code := [.CONST (.I32 asked.tag), .RELOP (.inn .I32) (.int .EQ)]) (stack' := [number (.I32 (boolToU32 (made.tag == asked.tag)))]) (rest := []) (locals' := locals) rfl body
  obtain ⟨rfl, rfl⟩ := ends_done body
  cases leaves
  have same : (made.tag == asked.tag) = decide (found = word) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨tagged _ _ _ _ known' known, fun e => by subst e; cases known.symm.trans known'; rfl⟩
  rw [same] at h
  refine ⟨decide (found = word), ?_, ?_, truths (by simpa using h)⟩
  · simp only [decide_eq_true_eq]
    exact ⟨fun is => by subst is; cases known.symm.trans known'; exact ⟨_, rfl, parts_count⟩, fun ⟨_, is, _⟩ => by cases is; rfl⟩
  · intro no parts is; cases is; simp at no

/-- The count of a list is as many as asked for. -/
theorem enough_asked {made : Listing} {fixed : Nat} {rest_ : Option Pattern} (ready : heap.ready s) (good : Good heap pins size slots state s locals) (few : fixed < 2 ^ 32) (is : itemsAt state.objects value = some items)
    (fetch : Fetched heap m kept state s locals path (.list item) value) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (enough_test path made fixed rest_.isSome ++ rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 (enough fixed rest_ items.length))) :: stack)) rest after outcome := by
  rw [enough_test, List.append_assoc] at h
  obtain ⟨count, count_is, h⟩ := fetch.count is .same (.same ready) good.objects (fun _ _ => rfl) h
  have fixed_is : (UInt32.ofNat fixed).toNat = fixed := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]
  cases rest_ with
  | none =>
    have h := straight_ends (code := [.CONST _, .RELOP (.inn .I32) (.int .EQ)]) (stack' := number (.I32 (boolToU32 (count == UInt32.ofNat fixed))) :: stack) (locals' := locals) rfl h
    have same : (count == UInt32.ofNat fixed) = enough fixed none items.length := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, enough, Option.isSome_none, Bool.false_eq_true, ite_false]
      rw [← UInt32.toNat_inj, fixed_is, count_is]
    rwa [same] at h
  | some one =>
    have h := straight_ends (code := [.CONST _, .RELOP (.inn .I32) (.int (.GE .U))]) (stack' := number (.I32 (boolToU32 (decide (count ≥ UInt32.ofNat fixed)))) :: stack) (locals' := locals) rfl h
    have same : decide (count ≥ UInt32.ofNat fixed) = enough fixed (some one) items.length := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, enough, Option.isSome_some, ite_true]
      rw [ge_iff_le, UInt32.le_iff_toNat_le, fixed_is, count_is]
    rwa [same] at h

/-- A test whose first half already says no says no. -/
theorem Asked.map {said said' : Option Bool} (h : Asked heap pins size s m kept slots state locals said d stack rest after outcome) (is : said = said') : Asked heap pins size s m kept slots state locals said' d stack rest after outcome := is ▸ h

/-- A text's code gives a text of these letters, and changes nothing that is there. -/
theorem letters_end {m : Sieving} {instance_ : moduleinst} {s : Memory} (serves : heap.Serves instance_ m.toPlaces room) (is : letters m t = some made) (ready : heap.ready s)
    (h : Within d (s, ⟨locals, instance_⟩) (pushed stack) (made ++ rest) after outcome) : ∃ (s' : Memory) (v : val), heap.Quiet s s' ∧ heap.text s' v t ∧ Within d (s', ⟨locals, instance_⟩) (pushed (v :: stack)) rest after outcome := by
  unfold letters at is
  split at is
  · next known =>
    cases is
    have one := List.find?_some known
    simp only [decide_eq_true_eq] at one
    obtain ⟨v, there, h⟩ := text_ends serves (one.1 ▸ List.mem_of_find?_eq_some known) ready h
    exact ⟨s, v, .same ready, there, h⟩
  · split at is <;> try cases is
    next spelled known =>
    split at is <;> cases is
    next size_is =>
    rw [serves.spelling] at spelled
    obtain ⟨items, place, items_is, place_is, arrays, structs, _⟩ := serves.spelled _ spelled
    have one := List.find?_some known
    simp only [decide_eq_true_eq] at one
    obtain ⟨segment, at_data, there⟩ := serves.literals _ _ (one.1 ▸ List.mem_of_find?_eq_some known) s ready
    obtain ⟨quiet, is⟩ := written_quiet (t := t) ready spelled items_is place_is size_is
    exact ⟨_, _, quiet, is, written_ends arrays structs at_data there rfl (by rw [size_is, _root_.Wasm.ByteArray.toList_eq_data_toList]; rfl) h⟩

mutual
theorem asks_ends {places : Sieving} (serves : places.Serves heap m room) : ∀ (sieve : Sieve) {type kept path used code used'} {value : Value} {s : Memory} {locals : Locals} {d stack rest after outcome}, asks places slots size sieve type kept path used = some (code, used') → d ≤ 2 ^ 62 → heap.ready s →
    Good heap pins size slots state s locals → Fetched heap m kept state s locals path type value → Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome →
    Asked heap pins size s m kept slots state locals (sieve.held state.objects value).says d stack rest after outcome
  | .whole (.number n), type, kept, path, used, code, used', value, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    cases type <;> simp only [asks] at is <;> try cases is
    split at is <;> cases is
    next right =>
    rw [List.append_assoc] at h
    obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
    refine ⟨s, locals, (Pattern.number n |>.held value).isSome, .same ready, good, fun _ _ => rfl, says_whole, ?_⟩
    have right_word := (heap.small ready (by rw [right.1]; exact right.2)).mpr right.1
    cases stands with
    | @bare a word is large =>
      have h := straight_ends (stack' := number (.I32 (boolToU32 (word == UInt64.ofInt n))) :: stack) (locals' := locals) (code := [.CONST (.I64 _), .RELOP (.inn .I64) (.int .EQ)]) rfl h
      have same : (word == UInt64.ofInt n) = false := beq_eq_false_iff_ne.mpr fun same => large (by rw [← is, same, right.1]; exact right.2)
      rw [same] at h
      have none : (Pattern.number n).held (.bare a) = none := rfl
      rw [none]; simpa using h
    | @int word a holds =>
      have h := straight_ends (stack' := number (.I32 (boolToU32 (word == UInt64.ofInt n))) :: stack) (locals' := locals) (code := [.CONST (.I64 _), .RELOP (.inn .I64) (.int .EQ)]) rfl h
      have same : (word == UInt64.ofInt n) = decide (a = n) := by
        rw [Bool.eq_iff_iff]; simpa using heap.one_word ready holds right_word
      rw [same] at h
      rw [Pattern.held]; by_cases yes : a = n <;> simpa [yes] using h
  | .whole (.truth yes), type, kept, path, used, code, used', value, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    cases type <;> simp only [asks] at is <;> cases is
    rw [List.append_assoc] at h
    obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
    refine ⟨s, locals, (Pattern.truth yes |>.held value).isSome, .same ready, good, fun _ _ => rfl, says_whole, ?_⟩
    cases stands with | @truth a =>
    have h := straight_ends (stack' := number (.I32 (boolToU32 (boolToU32 a == boolToU32 yes))) :: stack) (locals' := locals) (code := [.CONST (.I32 _), .RELOP (.inn .I32) (.int .EQ)]) rfl h
    rw [Pattern.held]; cases a <;> cases yes <;> simpa [boolToU32] using h
  | .whole (.text t), type, kept, path, used, code, used', value, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    cases type <;> simp only [asks] at is <;> try cases is
    split at is <;> cases is
    next text_is equal_is =>
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
    cases stands with | @text _ a holds =>
    obtain ⟨s1, w, made, there, h⟩ := letters_end serves.serves text_is ready h
    obtain ⟨s', later, h⟩ := equal_ends serves.serves (List.mem_of_find?_eq_some equal_is) short made.later.1 (made.later.2.2.1 _ _ holds) there h
    have later := made.trans later
    refine ⟨s', locals, (Pattern.text t |>.held (.text a)).isSome, later, good.quiet later, fun _ _ => rfl, says_whole, ?_⟩
    rw [Pattern.held]; by_cases yes : a = t <;> simpa [yes] using h
  | .whole .any, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _ | .whole (.name _), _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _
  | .whole (.case _ _), _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _ => by simp [asks] at is
  | .case word inside parts, type, kept, path, used, code, used', value, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    unfold asks at is
    split at is <;> try cases is
    next made known =>
    split at is <;> try cases is
    next right =>
    split at is <;> try cases is
    next looks =>
    split at is <;> cases is
    next tests =>
    rw [serves.serves.cases] at known
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨locals1, good1, same1, more1, fetch1, h⟩ := seen_ends serves.serves.cases serves.tagged serves.unwraps looks ready good right.1 fetch h
    obtain ⟨yes, yes_is, no_is, h⟩ := case_asked ready serves.tagged good1 known right.1 fetch1 h
    obtain ⟨s2, locals2, yes2, quiet, good2, same2, says, h⟩ := asks_all_ends serves parts (yes := yes) (values := match value.within inside with | .case _ values => values | _ => []) tests short ready good1 (fun is => by
      obtain ⟨values, value_is, count⟩ := yes_is.mp is
      rw [value_is] at fetch1 ⊢
      exact fetch1.case_all serves.serves.typed right.1 known count rfl rfl) h
    refine ⟨s2, locals2, yes2, quiet, good2, fun x among => (same2 x (more1 x among)).trans (same1 x among), ?_, h⟩
    rw [← says, Sieve.held]
    cases yes with
    | false =>
      have no := no_is rfl
      split
      · next found values value_is => rw [ite_eq_right (fun same => no values (by rw [value_is, same]))]; rfl
      · rfl
    | true => obtain ⟨values, value_is, _⟩ := yes_is.mp rfl; simp only [value_is, ite_true]
  | .list before_ rest_ after_, type, kept, path, used, code, used', value, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    cases type <;> simp only [asks] at is <;> try cases is
    next item =>
    split at is <;> try cases is
    next made known =>
    split at is <;> try cases is
    next right =>
    split at is <;> try cases is
    next firsts =>
    split at is <;> cases is
    next lasts =>
    obtain ⟨v, stands⟩ := fetch.stands
    obtain ⟨place, _, _, _, _, items, rfl, _, _, object, _⟩ := good.objects.list_ stands
    have items_are : itemsAt state.objects (.object place) = some items := by simp [itemsAt, object]
    rw [List.append_assoc, List.append_assoc] at h
    have h := enough_asked ready good right.1 items_are fetch h
    have room : enough (before_.length + after_.length) rest_ items.length = true → before_.length + after_.length ≤ items.length := fun yes => by
      unfold enough at yes; split at yes <;> simp at yes <;> omega
    obtain ⟨s1, locals1, yes1, quiet1, good1, same1, says1, h⟩ := asks_all_ends serves before_ firsts short ready good (values := items.take before_.length) (fun yes => by
      simpa using fetch.first_all good.objects items_are (at_ := 0) (by have := room yes; omega) (by omega)) h
    obtain ⟨s2, locals2, yes2, quiet2, good2, same2, says2, h⟩ := asks_all_ends serves after_ (yes := yes1) lasts short quiet1.later.1 good1 (values := items.drop (items.length - after_.length)) (fun yes => by
      have both : enough (before_.length + after_.length) rest_ items.length = true := by
        cases e : enough (before_.length + after_.length) rest_ items.length with
        | true => rfl
        | false => rw [e, yes] at says1; cases says1
      exact (fetch.last_all good.objects items_are (by have := room both; omega) (by omega)).from .same quiet1.later same1) h
    refine ⟨s2, locals2, yes2, quiet1.trans quiet2, good2, same1.trans same2, ?_, h⟩
    rw [← says2, Sieve.held, items_are]
    dsimp only
    cases fits : enough (before_.length + after_.length) rest_ items.length with
    | false => rw [fits] at says1; cases says1; rfl
    | true =>
      rw [fits] at says1
      simp only [ite_true] at says1 ⊢
      rw [says_and, says1, says_and]; cases yes1 <;> rfl
theorem asks_all_ends {places : Sieving} (serves : places.Serves heap m room) : ∀ (sieves : List Sieve) {parts kept used code used'} {values : List Value} {yes : Bool} {s : Memory} {locals : Locals} {d stack rest after outcome}, asks_all places slots size sieves parts kept used = some (code, used') → d ≤ 2 ^ 62 → heap.ready s →
    Good heap pins size slots state s locals → (yes = true → Fetched_all heap m kept state s locals parts values) → Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 yes)) :: stack)) (code ++ rest) after outcome →
    Asked heap pins size s m kept slots state locals (if yes then (Sieve.allHeld state.objects sieves values).says else some false) d stack rest after outcome
  | [], [], kept, used, code, used', values, yes, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    simp only [asks_all, Option.some.injEq, Prod.mk.injEq] at is
    obtain ⟨rfl, rfl⟩ := is
    refine ⟨s, locals, yes, .same ready, good, fun _ _ => rfl, ?_, h⟩
    cases yes with
    | false => rfl
    | true => cases values with
      | nil => simp [Sieve.allHeld, Fitting.says]
      | cons => exact (fetch rfl).elim
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _ => by simp [asks_all] at is
  | sieve :: sieves, (type, path) :: parts, kept, used, code, used', values, yes, s, locals, d, stack, rest, after, outcome, is, short, ready, good, fetch, h => by
    unfold asks_all at is
    split at is
    · next any =>
      obtain ⟨s1, locals1, yes1, quiet, good1, same, says, h⟩ := asks_all_ends serves sieves (values := values.drop 1) is short ready good (fun yes => by cases values with | nil => exact (fetch yes).elim | cons => exact (fetch yes).2) h
      refine ⟨s1, locals1, yes1, quiet, good1, same, ?_, h⟩
      rw [← says]
      cases yes with
      | false => rfl
      | true => cases values with
        | nil => exact (fetch rfl).elim
        | cons part values =>
          have fits : (sieve.held state.objects part).says = some true := by
            unfold Sieve.fits_any at any
            split at any <;> first | (rw [says_whole]; rfl) | cases any
          simp only [ite_true, Sieve.allHeld, says_and, fits, List.drop_succ_cons, List.drop_zero]
    · split at is <;> try cases is
      next test _ test_is =>
      split at is <;> cases is
      next more _ more_is =>
      obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
      cases yes with
      | false =>
        have body : Within d (s, ⟨locals, m⟩) (pushed []) ([.CONST (.I32 0)] ++ []) between inside := by simpa [boolToU32] using body
        obtain ⟨rfl, rfl⟩ := ends_done (straight_ends (stack' := [number (.I32 0)]) (locals' := locals) rfl body)
        cases leaves
        exact asks_all_ends serves sieves (values := []) (yes := false) more_is short ready good nofun (truths (by simpa [boolToU32] using h))
      | true => cases values with
        | nil => exact (fetch rfl).elim
        | cons part values =>
          have fetches := fetch rfl
          have body : Within d (s, ⟨locals, m⟩) (pushed []) (test ++ []) between inside := by simpa [boolToU32] using body
          obtain ⟨s1, locals1, yes1, quiet, good1, same, says, body⟩ := asks_ends serves sieve test_is short ready good fetches.1 body
          obtain ⟨rfl, rfl⟩ := ends_done body
          cases leaves
          obtain ⟨s2, locals2, yes2, quiet2, good2, same2, says2, h⟩ := asks_all_ends serves sieves (values := values) (yes := yes1) more_is short quiet.later.1 good1 (fun _ => fetches.2.from .same quiet.later same) (truths (by simpa using h))
          refine ⟨s2, locals2, yes2, quiet.trans quiet2, good2, same.trans same2, ?_, h⟩
          rw [← says2]
          simp only [ite_true, Sieve.allHeld, says_and, says]
          cases yes1 <;> rfl
end

/-! ### The names -/

theorem extended_take {state : State} : ∀ {taken : Taken}, Extended state (state.take key taken)
  | .value _ => ⟨⟨[], by simp [State.take, State.write]⟩, rfl, rfl⟩
  | .rest items => ⟨⟨[.list items], rfl⟩, rfl, rfl⟩
theorem extended_takes : ∀ {taken : List (String × Taken)} {state : State}, Extended state (state.takes taken)
  | [], _ => .same
  | (_, _) :: _, _ => extended_take.trans extended_takes
theorem takes_append {state : State} {one more : List (String × Taken)} : state.takes (one ++ more) = (state.takes one).takes more := by simp [State.takes]

/-- What the names of a sieve leave: each holds its part, no local written that is read from. -/
def Bound (heap : Heap functions) (pins : Pins) (size : Nat) (s : Memory) (m : moduleinst) (kept : List localidx) (slots : Slots) (state : State) (locals : Locals) (taken : List (String × Taken)) (d : Nat) (stack : List val) (rest : List instr) (after : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  ∃ (s' : Memory) (locals' : Locals), heap.Later s s' ∧ Good heap pins size slots (state.takes taken) s' locals' ∧ Unmoved kept locals locals' ∧ Within d (s', ⟨locals', m⟩) (pushed stack) rest after outcome

/-- What was said of a list still holds after more objects were made. -/
theorem itemsAt_more {objects more : List Object} (is : itemsAt objects value = some items) : itemsAt (objects ++ more) value = some items := by
  obtain ⟨_, rfl, there⟩ := itemsAt_is is
  simp [itemsAt, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there]

theorem binds_rest_ends {places : Sieving} (serves : places.Serves heap m room) {made : Listing} {rest_ : Option Pattern} (is : binds_rest places size path made item first last kept rest_ slots used = some (code, slots', used'))
    (ready : heap.ready s) (good : Good heap pins size slots state s locals) (fetch : Fetched heap m kept state s locals path (.list item) value) (items_are : itemsAt state.objects value = some items) (few : first + last < 2 ^ 32) (room_ : first + last ≤ items.length)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome) :
    Bound heap pins size s m kept slots' state locals (Pattern.rests rest_ ((items.drop first).take (items.length - (first + last)))) d stack rest after outcome := by
  unfold binds_rest at is
  split at is
  · next key place used =>
    split at is <;> try cases is
    next x sliced =>
    split at is <;> cases is
    next right =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
    have h := straight_ends (code := [.CONST (.I64 _)]) (locals' := locals) (stack' := int64 (UInt64.ofNat first) :: v :: stack) rfl h
    obtain ⟨count, count_is, h⟩ := fetch.from_end items_are few room_ .same (.same ready) good.objects (fun _ _ => rfl) h
    have h := looks_ends (code := [widen]) (locals' := locals) (stack' := int64 count.toUInt64 :: int64 (UInt64.ofNat first) :: v :: stack) (by looking []) h
    obtain ⟨address, at_address, does⟩ := serves.slices _ _ (List.mem_of_find?_eq_some sliced)
    have small_word : ∀ {w : u64} {n : Nat}, w.toNat = n → n < 2 ^ 32 → heap.holds s w n := fun {w n} same few => by
      have is : w.toBitVec.toInt = n := by
        rw [BitVec.toInt_eq_toNat_of_lt (by have : w.toBitVec.toNat = w.toNat := rfl; omega)]; exact congrArg _ same
      exact (heap.small ready (by rw [is]; unfold Small; omega)).mpr is
    have one := small_word (w := UInt64.ofNat first) (n := first) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]) (by omega)
    have two := small_word (w := count.toUInt64) (n := items.length - (first + last)) (by simpa using count_is) (by rw [← count_is]; exact count.toNat_lt)
    rw [show int64 count.toUInt64 :: int64 (UInt64.ofNat first) :: v :: stack = [int64 count.toUInt64, int64 (UInt64.ofNat first), v] ++ stack from rfl, pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨where_, rfl, there⟩ := itemsAt_is items_are
    have gives : state.operate "list_slice" [.object where_, .int first, .int ((items.length - (first + last) : Nat) : Int)] = state.made (.list ((items.drop first).take (items.length - (first + last)))) := by
      simp only [State.operate, State.items, there]
      rw [ite_eq_left (by omega)]; simp
    rcases does ready good.objects (.cons stands (.cons (.int one) (.cons (.int two) .nil))) h with no | ⟨s', later, held, ends⟩
    · simp [State.outgrown, gives, State.made] at no
    rw [gives] at held ends
    rcases ends with ⟨_, vs, same, stands', h⟩ | ⟨_, _, _, no, _⟩
    · cases same
      obtain ⟨w, rfl⟩ := stands'.single nofun
      have good' : Good heap pins size slots (state.made (.list ((items.drop first).take (items.length - (first + last))))).1 s' locals := ⟨good.size_is, held, good.holds_later later⟩
      rw [← pushed_append] at h
      have h := straight_ends (code := [.LOCAL_TEE place, .DROP]) (locals' := locals.set! place.toNat (some w)) (stack' := stack) (by simp [straight, good.size_is, right.2.2.1]) h
      exact ⟨s', _, later, good'.write right.2.1 right.2.2.1 stands', .set right.1, h⟩
    · cases no
  · cases is
  · next _ other =>
    cases is
    refine ⟨s, locals, .same ready, ?_, fun _ _ => rfl, h⟩
    have none : Pattern.rests rest_ ((items.drop first).take (items.length - (first + last))) = [] := by
      unfold Pattern.rests; split
      · cases used <;> simp_all
      · rfl
    rw [none]; exact good

mutual
theorem binds_ends {places : Sieving} (serves : places.Serves heap m room) : ∀ (sieve : Sieve) {type kept path slots used code slots' used' objects more taken} {value : Value} {state : State} {s : Memory} {locals : Locals} {d stack rest after outcome}, binds places size sieve type kept path slots used = some (code, slots', used') →
    state.objects = objects ++ more → sieve.held objects value = .fits taken → heap.ready s → Good heap pins size slots state s locals → Fetched heap m kept state s locals path type value → Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome →
    Bound heap pins size s m kept slots' state locals taken d stack rest after outcome
  | .whole pattern, type, kept, path, slots, used, code, slots', used', objects, more, taken, value, state, s, locals, d, stack, rest, after, outcome, is, grown, fits, ready, good, fetch, h => by
    obtain ⟨held, holds, rfl⟩ := Sieve.held_whole fits
    cases pattern with
    | name key =>
      cases used with
      | nil => simp [binds] at is
      | cons place used =>
        unfold binds at is
        split at is <;> cases is
        next right =>
        cases holds
        rw [List.append_assoc] at h
        obtain ⟨v, stands, h⟩ := fetch.reads .same (.same ready) good.objects (fun _ _ => rfl) h
        have h := straight_ends (code := [.LOCAL_TEE place, .DROP]) (locals' := locals.set! place.toNat (some v)) (stack' := stack) (by simp [straight, good.size_is, right.2.2.2.1]) h
        exact ⟨s, _, .same ready, good.write right.2.2.1 right.2.2.2.1 stands, .set right.2.1, h⟩
    | case => simp [binds] at is
    | _ =>
      simp only [binds, Option.some.injEq, Prod.mk.injEq] at is
      obtain ⟨rfl, rfl, rfl⟩ := is
      have none : held = [] := by cases value <;> simp_all [Pattern.held]
      subst none
      exact ⟨s, locals, .same ready, good, fun _ _ => rfl, h⟩
  | .case word inside parts, type, kept, path, slots, used, code, slots', used', objects, more, taken, value, state, s, locals, d, stack, rest, after, outcome, is, grown, fits, ready, good, fetch, h => by
    unfold binds at is
    split at is <;> try cases is
    next made known =>
    split at is <;> try cases is
    next its =>
    split at is <;> try cases is
    next looks =>
    split at is <;> cases is
    next names =>
    rw [serves.serves.cases] at known
    rw [List.append_assoc] at h
    obtain ⟨values, value_is, fits⟩ := Sieve.held_case fits
    obtain ⟨locals1, good1, same1, more1, fetch1, h⟩ := seen_ends serves.serves.cases serves.tagged serves.unwraps looks ready good its fetch h
    rw [value_is] at fetch1
    obtain ⟨v, stands⟩ := fetch1.stands
    have count : values.length = made.parts.length := by
      rcases stands.when_there its with ⟨no, _⟩ | there
      · cases no
      obtain ⟨_, _, _, _, _, _, same, _, known', _, _, _, count, _⟩ := there.of_case
      cases same; cases known.symm.trans known'; exact count
    obtain ⟨s2, locals2, later, good2, same2, h⟩ := binds_all_ends serves parts names grown fits ready good1 (fetch1.case_all serves.serves.typed its known count rfl rfl) h
    exact ⟨s2, locals2, later, good2, fun x among => (same2 x (more1 x among)).trans (same1 x among), h⟩
  | .list before_ rest_ after_, type, kept, path, slots, used, code, slots', used', objects, more, taken, value, state, s, locals, d, stack, rest, after, outcome, is, grown, fits, ready, good, fetch, h => by
    cases type <;> simp only [binds] at is <;> try cases is
    next item =>
    split at is <;> try cases is
    next made known =>
    split at is <;> try cases is
    next few =>
    split at is <;> try cases is
    next firsts =>
    split at is <;> try cases is
    next between =>
    split at is <;> cases is
    next lasts =>
    obtain ⟨items, one, two, items_are, room, fits1, fits2, rfl⟩ := Sieve.held_list fits
    have items_are : itemsAt state.objects value = some items := grown ▸ itemsAt_more items_are
    have room : before_.length + after_.length ≤ items.length := by unfold enough at room; split at room <;> simp at room <;> omega
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨s1, locals1, later1, good1, same1, h⟩ := binds_all_ends serves before_ firsts grown fits1 ready good (by simpa using fetch.first_all good.objects items_are (at_ := 0) (by omega) (by omega)) h
    have more1 : Extended state (state.takes one) := extended_takes
    obtain ⟨s2, locals2, later2, good2, same2, h⟩ := binds_rest_ends serves between later1.1 good1 (fetch.from more1 later1 same1) (more1.items_at items_are) few room h
    rw [← takes_append] at good2
    have more2 : Extended state (state.takes (one ++ Pattern.rests rest_ ((items.drop before_.length).take (items.length - (before_.length + after_.length))))) := extended_takes
    obtain ⟨last, last_is⟩ := more2.1
    obtain ⟨s3, locals3, later3, good3, same3, h⟩ := binds_all_ends serves after_ lasts (objects := objects) (more := more ++ last) (by rw [last_is, grown, List.append_assoc]) fits2 later2.1 good2
      ((fetch.from more2 (later1.trans later2) (same1.trans same2)).last_all good2.objects (more2.items_at items_are) (by omega) (by omega)) h
    rw [← takes_append, List.append_assoc] at good3
    exact ⟨s3, locals3, (later1.trans later2).trans later3, good3, (same1.trans same2).trans same3, h⟩
theorem binds_all_ends {places : Sieving} (serves : places.Serves heap m room) : ∀ (sieves : List Sieve) {parts kept slots used code slots' used' objects more taken} {values : List Value} {state : State} {s : Memory} {locals : Locals} {d stack rest after outcome}, binds_all places size sieves parts kept slots used = some (code, slots', used') →
    state.objects = objects ++ more → Sieve.allHeld objects sieves values = .fits taken → heap.ready s → Good heap pins size slots state s locals → Fetched_all heap m kept state s locals parts values → Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome →
    Bound heap pins size s m kept slots' state locals taken d stack rest after outcome
  | [], [], kept, slots, used, code, slots', used', objects, more, taken, values, state, s, locals, d, stack, rest, after, outcome, is, grown, fits, ready, good, fetch, h => by
    simp only [binds_all, Option.some.injEq, Prod.mk.injEq] at is
    obtain ⟨rfl, rfl, rfl⟩ := is
    cases values with
    | nil => cases fits; exact ⟨s, locals, .same ready, good, fun _ _ => rfl, h⟩
    | cons => exact fetch.elim
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _, _ => by simp [binds_all] at is
  | sieve :: sieves, (type, path) :: parts, kept, slots, used, code, slots', used', objects, more, taken, values, state, s, locals, d, stack, rest, after, outcome, is, grown, fits, ready, good, fetch, h => by
    unfold binds_all at is
    split at is <;> try cases is
    next one_is =>
    split at is <;> cases is
    next more_is =>
    cases values with
    | nil => exact fetch.elim
    | cons part values =>
      rw [Sieve.allHeld] at fits
      obtain ⟨one, two, fits1, fits2, rfl⟩ := Fitting.and_fits fits
      rw [List.append_assoc] at h
      obtain ⟨s1, locals1, later1, good1, same1, h⟩ := binds_ends serves sieve one_is grown fits1 ready good fetch.1 h
      have more1 : Extended state (state.takes one) := extended_takes
      obtain ⟨last, last_is⟩ := more1.1
      obtain ⟨s2, locals2, later2, good2, same2, h⟩ := binds_all_ends serves sieves more_is (objects := objects) (more := more ++ last) (by rw [last_is, grown, List.append_assoc]) fits2 later1.1 good1 (fetch.2.from more1 later1 same1) h
      rw [← takes_append] at good2
      exact ⟨s2, locals2, later1.trans later2, good2, same1.trans same2, h⟩
end
mutual
/-- The names known before are known after, each at its place. -/
theorem binds_grows {places : Sieving} : ∀ (sieve : Sieve) {type kept path slots used code slots' used'}, binds places size sieve type kept path slots used = some (code, slots', used') → ∀ {key entry}, slots.lookup key = some entry → slots'.lookup key = some entry
  | .whole pattern, type, kept, path, slots, used, code, slots', used', is => by
    cases pattern with
    | name =>
      cases used with
      | nil => simp [binds] at is
      | cons =>
        unfold binds at is
        split at is <;> cases is
        next right => exact lookup_grows right.2.2.2.2
    | case => simp [binds] at is
    | _ => simp only [binds, Option.some.injEq, Prod.mk.injEq] at is; obtain ⟨_, rfl, _⟩ := is; exact id
  | .case word inside parts, type, kept, path, slots, used, code, slots', used', is => by
    unfold binds at is
    split at is <;> try cases is
    split at is <;> try cases is
    split at is <;> try cases is
    split at is <;> cases is
    next names => exact binds_all_grows parts names
  | .list before_ rest_ after_, type, kept, path, slots, used, code, slots', used', is => by
    cases type <;> simp only [binds] at is <;> try cases is
    split at is <;> try cases is
    split at is <;> try cases is
    split at is <;> try cases is
    next firsts =>
    split at is <;> try cases is
    next between =>
    split at is <;> cases is
    next lasts =>
    refine fun known => binds_all_grows after_ lasts ?_
    have known := binds_all_grows before_ firsts known
    unfold binds_rest at between
    split at between
    · split at between <;> try cases between
      split at between <;> cases between
      next right => exact lookup_grows right.2.2.2 known
    · cases between
    · cases between; exact known
theorem binds_all_grows {places : Sieving} : ∀ (sieves : List Sieve) {parts kept slots used code slots' used'}, binds_all places size sieves parts kept slots used = some (code, slots', used') → ∀ {key entry}, slots.lookup key = some entry → slots'.lookup key = some entry
  | [], [], _, _, _, _, _, _, is => by simp only [binds_all, Option.some.injEq, Prod.mk.injEq] at is; obtain ⟨_, rfl, _⟩ := is; exact id
  | [], _ :: _, _, _, _, _, _, _, is | _ :: _, [], _, _, _, _, _, _, is => by simp [binds_all] at is
  | sieve :: sieves, (_, _) :: _, _, _, _, _, _, _, is => by
    unfold binds_all at is
    split at is <;> try cases is
    next one_is =>
    split at is <;> cases is
    next more_is => exact fun known => binds_all_grows sieves more_is (binds_grows sieve one_is known)
end
rests_on asks_ends
rests_on binds_ends

/-! ### Parts asked one by one -/

mutual
theorem sieved_held {objects : List Object} : ∀ (pattern : Pattern) {value : Value}, pattern.sieved.held objects value = (Sieve.whole pattern).held objects value
  | .any, _ | .name _, _ | .number _, _ | .truth _, _ | .text _, _ => rfl
  | .case word parts, value => by
    cases value with
    | case found values =>
      simp only [Pattern.sieved, Sieve.held, Value.within, Pattern.held]
      split
      · exact all_sieved_held parts
      · rfl
    | _ => simp [Pattern.sieved, Sieve.held, Value.within, Pattern.held]
theorem all_sieved_held {objects : List Object} : ∀ (patterns : List Pattern) {values : List Value}, Sieve.allHeld objects (Pattern.allSieved patterns) values = match Pattern.allHeld patterns values with
    | some held => .fits (held.map fun one => (one.1, .value one.2)) | none => .no
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by simp [Pattern.allSieved, Sieve.allHeld, Pattern.allHeld]
  | pattern :: patterns, value :: values => by
    simp only [Pattern.allSieved, Sieve.allHeld, Pattern.allHeld, sieved_held pattern, all_sieved_held patterns, Sieve.held]
    cases pattern.held value <;> cases Pattern.allHeld patterns values <;> simp [Fitting.and]
end
mutual
theorem apart_held {objects : List Object} : ∀ (sieve : Sieve) {value : Value}, sieve.apart.held objects value = sieve.held objects value
  | .whole pattern, _ => sieved_held pattern
  | .case word inside parts, value => by simp only [Sieve.apart, Sieve.held, all_apart_held parts]
  | .list before_ rest_ after_, value => by simp only [Sieve.apart, Sieve.held, all_apart_held before_, all_apart_held after_, all_apart_length]
theorem all_apart_held {objects : List Object} : ∀ (sieves : List Sieve) {values : List Value}, Sieve.allHeld objects (Sieve.allApart sieves) values = Sieve.allHeld objects sieves values
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => by simp [Sieve.allApart, Sieve.allHeld]
  | sieve :: sieves, _ :: _ => by simp only [Sieve.allApart, Sieve.allHeld, apart_held sieve, all_apart_held sieves]
theorem all_apart_length : ∀ {sieves : List Sieve}, (Sieve.allApart sieves).length = sieves.length
  | [] => rfl
  | _ :: _ => by simp [Sieve.allApart, all_apart_length]
end
theorem all_apart_mem : ∀ {sieves : List Sieve} {one : Sieve}, one ∈ Sieve.allApart sieves → ∃ sieve ∈ sieves, sieve.apart = one
  | sieve :: sieves, one, among => by
    rcases List.mem_cons.mp among with rfl | among
    · exact ⟨sieve, List.mem_cons_self, rfl⟩
    · obtain ⟨sieve, there, is⟩ := all_apart_mem among
      exact ⟨sieve, List.mem_cons_of_mem _ there, is⟩

/-! ### Every value fits one -/

/-- It takes every value of this case, looked at so. -/
def takes_case (word : String) (made : Shape) (inside : Option String) : Sieve → Bool
  | .case found around parts => found == word && around == inside && parts.length == made.parts.length && parts.all (·.fits_any)
  | _ => false
/-- It takes every list of this many items. -/
def takes_count (count : Nat) : Sieve → Bool
  | .list first none last => first.length + last.length == count && first.all (·.fits_any) && last.all (·.fits_any)
  | _ => false
/-- The cases around a value are of its own enum. -/
def wraps (cases : List (String × Shape)) (enum : String) : Option String → Bool
  | none => true
  | some around => match cases.lookup around with
    | some made => made.parts.head? = some (.enum enum) && made.enum == enum
    | none => false
/-- Every value of the type fits one of these. -/
def complete (cases : List (String × Shape)) (sieves : List Sieve) (type : Ty) : Bool := sieves.any (·.fits_any) || match type with
  | .enum name => sieves.any fun
    | .case _ inside _ => wraps cases name inside && cases.all fun entry => entry.2.enum != name || sieves.any (takes_case entry.1 entry.2 inside)
    | _ => false
  | .list _ => sieves.any fun
    | .list first (some _) last => first.all (·.fits_any) && last.all (·.fits_any) && (List.range (first.length + last.length)).all fun count => sieves.any (takes_count count)
    | _ => false
  | _ => false

theorem any_says {sieve : Sieve} {objects : List Object} (any : sieve.fits_any = true) : (sieve.held objects value).says = some true := by
  unfold Sieve.fits_any at any
  split at any <;> first | (rw [says_whole]; rfl) | cases any
theorem all_any_say {objects : List Object} : ∀ {sieves : List Sieve} {values : List Value}, sieves.all (·.fits_any) = true → sieves.length = values.length → (Sieve.allHeld objects sieves values).says = some true
  | [], [], _, _ => rfl
  | sieve :: sieves, _ :: _, any, count => by
    simp only [List.all_cons, Bool.and_eq_true] at any
    rw [Sieve.allHeld, says_and, any_says any.1]
    exact all_any_say any.2 (by simpa using count)
/-- What stands for a value of an enum stands for one still once it is taken out of the cases around it. -/
theorem Stands.unwrapped {made : Shape} (known : heap.cases.lookup around = some made) (inner : made.parts.head? = some (.enum made.enum)) : ∀ {value : Value} {v}, Stands heap s (.enum made.enum) value [v] → ∃ w, Stands heap s (.enum made.enum) (value.unwrapped around) [w]
  | .case found parts, v, stands => by
    by_cases other : found = around
    · subst other
      obtain ⟨_, _, _, _, _, vs, same, rfl, known', _, _, _, count, count', stand⟩ := stands.of_case
      cases same
      cases known.symm.trans known'
      have at_first := List.head?_eq_getElem? ▸ inner
      have some_part : 0 < made.parts.length := (List.getElem?_eq_some_iff.mp at_first).1
      match parts, count with
      | [], count => simp at count; omega
      | part :: parts, count =>
        have := stand 0 _ _ _ at_first rfl (List.getElem?_eq_getElem (by omega))
        obtain ⟨w, is⟩ := Stands.unwrapped known inner this
        exact ⟨w, by simpa [Value.unwrapped, Value.firstUnwrapped] using is⟩
    · rw [unwrapped_other other]; exact ⟨v, stands⟩
  | .int _, v, stands | .bare _, v, stands | .truth _, v, stands | .text _, v, stands | .nothing, v, stands | .object _, v, stands | .function .., v, stands => by
    exact ⟨v, stands⟩
theorem complete_fits {sieves : List Sieve} {type : Ty} {pins : Pins} (is : complete heap.cases sieves type = true) (stands : Stands heap s type value [v]) (good : Good heap pins size slots state s locals) :
    ∃ sieve ∈ sieves, (sieve.held state.objects value).says = some true := by
  unfold complete at is
  rcases Bool.or_eq_true _ _ ▸ is with any | is
  · obtain ⟨sieve, among, any⟩ := List.any_eq_true.mp any
    exact ⟨sieve, among, any_says any⟩
  split at is
  · next enum _ =>
    obtain ⟨sieve, _, is⟩ := List.any_eq_true.mp is
    split at is <;> try cases is
    next inside _ _ =>
    simp only [Bool.and_eq_true] at is
    have within : ∃ w, Stands heap s (.enum enum) (value.within inside) [w] := by
      have wraps_is := is.1
      unfold wraps at wraps_is
      split at wraps_is
      · exact ⟨v, stands⟩
      · split at wraps_is <;> try cases wraps_is
        next known =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at wraps_is
        obtain ⟨inner, rfl⟩ := wraps_is
        exact Stands.unwrapped known inner stands
    obtain ⟨w, inner⟩ := within
    obtain ⟨word, made, _, _, parts, _, value_is, _, known, rfl, _, _, count, _⟩ := inner.of_case
    have taken := List.all_eq_true.mp is.2 _ (lookup_mem known)
    simp only [bne_self_eq_false, Bool.false_or] at taken
    obtain ⟨sieve, among, takes⟩ := List.any_eq_true.mp taken
    refine ⟨sieve, among, ?_⟩
    unfold takes_case at takes
    split at takes <;> try cases takes
    simp only [Bool.and_eq_true, beq_iff_eq] at takes
    obtain ⟨⟨⟨rfl, rfl⟩, same⟩, all⟩ := takes
    rw [Sieve.held, value_is]
    simp only [ite_true]
    exact all_any_say all (by omega)
  · obtain ⟨sieve, among, is⟩ := List.any_eq_true.mp is
    split at is <;> try cases is
    next first one last =>
    simp only [Bool.and_eq_true] at is
    obtain ⟨place, _, _, _, _, items, rfl, _, _, object, _⟩ := good.objects.list_ stands
    have items_are : itemsAt state.objects (.object place) = some items := by simp [itemsAt, object]
    have says : ∀ {first last : List Sieve} {rest_ : Option Pattern}, first.all (·.fits_any) = true → last.all (·.fits_any) = true → enough (first.length + last.length) rest_ items.length = true → ((Sieve.list first rest_ last).held state.objects (.object place)).says = some true := by
      intro first last rest_ one two fits
      have room : first.length + last.length ≤ items.length := by unfold enough at fits; split at fits <;> simp at fits <;> omega
      rw [Sieve.held, items_are]
      simp only [fits, ite_true, says_and, all_any_say one (values := items.take first.length) (by simp; omega), all_any_say two (values := items.drop (items.length - last.length)) (by simp; omega)]
      rfl
    by_cases few : items.length < first.length + last.length
    · obtain ⟨sieve, among, takes⟩ := List.any_eq_true.mp (List.all_eq_true.mp is.2 items.length (List.mem_range.mpr few))
      refine ⟨sieve, among, ?_⟩
      unfold takes_count at takes
      split at takes <;> try cases takes
      simp only [Bool.and_eq_true, beq_iff_eq] at takes
      exact says takes.1.2 takes.2 (by simp [enough, takes.1.1])
    · exact ⟨_, among, says is.1.1 is.1.2 (by simp [enough]; omega)⟩
  · cases is
rests_on complete_fits
