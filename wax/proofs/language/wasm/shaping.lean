/- What a module's written types say of the structs and arrays its program stands in, read off the types themselves. -/
import types
import layout
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

/-- A field that holds a value as it is. -/
def valued : fieldtype → Bool | .mk _ (.valtype _) => true | _ => false
/-- The struct written at this place, looked up by the function, has so many fields, each of a value. -/
def struct_shown (at_ : Nat → Option subtype) (x : typeidx) (size : Nat) : Bool := match at_ x.toNat with
  | some (.SUB _ _ (.STRUCT fields)) => decide (fields.length = size) && fields.all valued
  | _ => false
/-- The array written at this place holds bytes. -/
def bytes_shown (at_ : Nat → Option subtype) (x : typeidx) : Bool := match at_ x.toNat with
  | some (.SUB _ _ (.ARRAY (.mk _ (.packtype .I8)))) => true
  | _ => false
/-- The array written at this place holds values, and there is one for a place nothing was put in. -/
def items_shown (at_ : Nat → Option subtype) (x : typeidx) : Bool := match at_ x.toNat with
  | some (.SUB _ _ (.ARRAY (.mk _ (.valtype held)))) => (default_val held).isSome
  | _ => false
/-- Each type the places name is written as the values that stand in it need it. -/
def shapes_shown (at_ : Nat → Option subtype) (count : Nat) (places : Places) : Bool :=
  places.spelling.all (fun made => bytes_shown at_ made.items && struct_shown at_ made.place 4) &&
  places.cases.items.all (fun (_, made) => struct_shown at_ made.place (made.parts.length + 1) && decide (made.parts.length + 1 < 2 ^ 32)) &&
  places.classes.items.all (fun (_, made) => struct_shown at_ made.place (made.parts.length + made.front.length) && decide (made.parts.length + made.front.length < 2 ^ 32)) &&
  places.lists.all (fun (_, made) => struct_shown at_ made.place 4 && items_shown at_ made.items) &&
  places.closing.all (struct_shown at_ · 2) &&
  places.closures.items.all (fun (_, made) => made.kept.all (struct_shown at_ · made.captured.length)) &&
  places.kinds.items.all (fun (_, kind) => decide (kind.place.toNat < count)) &&
  places.boxes.all (fun (_, place) => struct_shown at_ place 1)
/-- The same of types in a list. -/
abbrev struct_written (sources : List subtype) := struct_shown (sources[·]?)
abbrev bytes_written (sources : List subtype) := bytes_shown (sources[·]?)
abbrev items_written (sources : List subtype) := items_shown (sources[·]?)
def shapes_written (sources : List subtype) (places : Places) : Bool := shapes_shown (sources[·]?) sources.length places

variable {sources : List subtype} {m : moduleinst} {x : typeidx} {size : Nat}

theorem struct_is (loaded : Loaded sources m.TYPES.toList) (check : struct_written sources x size = true) :
    ∃ type fields, m.TYPES[x.toNat]? = some type ∧ Deftype_ok {} type ∧ expanddt type = some (.STRUCT fields) ∧ fields.length = size ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held := by
  dsimp only [struct_written, struct_shown] at check
  split at check <;> try cases check
  next final supers fields written =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at check
  obtain ⟨type, known, valid, _⟩ := loaded.each _ _ written
  refine ⟨type, _, by simpa using known, valid, loaded.expands written known, by simpa using check.1, ?_⟩
  intro field member
  obtain ⟨first, inside, rfl⟩ := List.mem_map.mp member
  have := check.2 first inside
  unfold valued at this
  split at this <;> try cases this
  exact ⟨_, rfl⟩
theorem array_is (loaded : Loaded sources m.TYPES.toList) (written : sources[x.toNat]? = some (.SUB final supers (.ARRAY field))) :
    ∃ type, m.TYPES[x.toNat]? = some type ∧ expanddt type = some (.ARRAY (field_put (known_type m.TYPES.toList) field)) := by
  obtain ⟨type, known, _⟩ := loaded.each _ _ written
  exact ⟨type, by simpa using known, loaded.expands written known⟩
theorem bytes_are (loaded : Loaded sources m.TYPES.toList) (check : bytes_written sources x = true) : ∃ type, m.TYPES[x.toNat]? = some type ∧ Bytes m x type := by
  dsimp only [bytes_written, bytes_shown] at check
  split at check <;> try cases check
  next written =>
  obtain ⟨type, known, is⟩ := array_is loaded written
  exact ⟨type, known, known, _, is, rfl⟩
theorem default_put {f : typeuse → typeuse} {held : valtype} (some_ : (default_val held).isSome = true) : ∃ blank, default_val (val_put f held) = some blank := by
  rcases held with ((_ | _) | (_ | _)) | ⟨⟨⟩⟩ | ⟨null | ⟨⟨⟩⟩, heap⟩ | _
  all_goals first | exact ⟨_, rfl⟩ | cases some_
theorem items_are (loaded : Loaded sources m.TYPES.toList) (check : items_written sources x = true) : ∃ type blank, Holds m x type blank := by
  dsimp only [items_written, items_shown] at check
  split at check <;> try cases check
  next held written =>
  obtain ⟨type, known, is⟩ := array_is loaded written
  obtain ⟨blank, is_blank⟩ := default_put (f := known_type m.TYPES.toList) check
  exact ⟨type, blank, known, _, _, is, rfl, is_blank⟩

theorem holds_known {p : α → Bool} {o : Option α} (check : o.all p = true) (is : o = some a) : p a = true := by subst is; exact check

/-- The types written rightly are what the values of a half stand in. -/
theorem Layout.shaped {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} (numbers : layout.Numbers mine other functions first) {places : Places}
    (named : (layout.heap numbers).Named m places) (types : layout.types = fun x => m.TYPES[x.toNat]?) (loaded : Loaded sources m.TYPES.toList) (check : shapes_written sources places = true) : (layout.heap numbers).Shaped m places := by
  simp only [shapes_written, shapes_shown, Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨spelling, cases⟩, classes⟩, lists⟩, closing⟩, closures⟩, kinds⟩, boxes⟩ := check
  have typed {x : typeidx} : (layout.heap numbers).types x = m.TYPES[x.toNat]? := congrFun types x
  have closed {place size} (h : struct_written sources place size = true) : (layout.heap numbers).Closed m place size := by
    obtain ⟨type, fields, known, valid, is, more⟩ := struct_is loaded h
    exact ⟨type, fields, typed.trans known, known, valid, is, more⟩
  have shape {made : Shape} {before : Nat} (h : struct_written sources made.place (made.parts.length + before) = true ∧ decide (made.parts.length + before < 2 ^ 32) = true) : ∃ type, (layout.heap numbers).types made.place = some type ∧ m.TYPES[made.place.toNat]? = some type ∧ Deftype_ok {} type ∧ made.parts.length + before < 2 ^ 32 ∧
      ∃ fields, expanddt type = some (.STRUCT fields) ∧ fields.length = made.parts.length + before ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held := by
    obtain ⟨type, fields, known, valid, is, more⟩ := struct_is loaded h.1
    exact ⟨type, typed.trans known, known, valid, of_decide_eq_true h.2, fields, is, more⟩
  constructor
  · intro made is
    obtain ⟨bytes, struct⟩ := Bool.and_eq_true_iff.mp (holds_known spelling (named.spelling.trans is) :)
    obtain ⟨items, known, is_bytes⟩ := bytes_are loaded bytes
    obtain ⟨place, fields, at_place, valid, expands, more⟩ := struct_is loaded struct
    exact ⟨items, place, typed.trans known, typed.trans at_place, is_bytes, ⟨at_place, fields, expands, more⟩, valid⟩
  · intro word made front is
    rcases is with ⟨is, rfl⟩ | ⟨one, is, rfl, rfl⟩
    · rw [← named.cases] at is
      exact shape (cases _ (Table.mem is))
    · rw [← named.classes] at is
      exact shape (classes _ (Table.mem is))
  · intro item made is
    rw [← named.lists] at is
    obtain ⟨struct, items⟩ := lists _ (lookup_mem is)
    obtain ⟨type, fields, known, _, expands, more⟩ := struct_is loaded struct
    exact ⟨⟨type, fields, typed.trans known, known, expands, more⟩, items_are loaded items⟩
  · intro place is
    exact closed (holds_known closing (named.closing.trans is) :)
  · intro key made place is kept
    rw [← named.closures] at is
    exact closed (holds_known (closures _ (Table.mem is)) kept :)
  · intro name kind is
    have inside := of_decide_eq_true (kinds _ (Table.mem is))
    obtain ⟨type, known, valid, _⟩ := loaded.each _ _ (List.getElem?_eq_getElem inside)
    exact ⟨type, by simpa using known, valid⟩
  · intro item place is
    rw [← named.boxes] at is
    exact closed (boxes _ (lookup_mem is))
rests_on Layout.shaped
end Language.Wasm
