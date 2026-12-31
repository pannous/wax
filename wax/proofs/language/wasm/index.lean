/- What stands under a key, found by a tree over numbers that the keys give: the kernel takes as long to compare two texts as
   for a thousand steps on numbers, so a program of many functions is read through this tree, which finds what a search through them all does. What stands at a place of
   a long list is found by the same tree, and whether numbers stand in a list by the bits of one number. -/
import Std.Data.HashMap
namespace Language.Wasm

/-- A text as a number below `KEY_NUMBERS`: a prime so large that two keys of a program hardly ever have one number, so nearly every text that is compared is the one looked for. -/
def KEY_NUMBERS : Nat := 2 ^ 61 - 1
def key_number (key : String) : Nat := number key.toByteArray.data.toList % KEY_NUMBERS
where number : List UInt8 → Nat | [] => 0 | byte :: rest => 256 * number rest + byte.toNat

inductive Index (α : Type) where | leaf (items : List (Nat × α)) | fork (bit : Nat) (unset set : Index α)
namespace Index
/- These are said by the recursors and by operations on numbers alone: what the kernel makes of a recursive definition's equations takes it many times as long. -/
/-- What a number's bit says. -/
def bit_of (number bit : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight number bit) 1) 1
/-- The items whose numbers have this bit so. -/
noncomputable def half (bit : Nat) (set : Bool) (items : List (Nat × α)) : List (Nat × α) :=
  items.rec [] fun one _ rest => cond (bit_of one.1 bit) (cond set (one :: rest) rest) (cond set rest (one :: rest))
/-- The tree of numbered items, forked by so many of their bits. -/
noncomputable def among (items : List (Nat × α)) (bits : Nat) : Index α :=
  Nat.rec (motive := fun _ => List (Nat × α) → Index α) .leaf (fun bit inside items => .fork bit (inside (half bit false items)) (inside (half bit true items))) bits items
/-- The few items that may have this number. -/
noncomputable def near (index : Index α) (number : Nat) : List (Nat × α) := index.rec (fun items => items) fun bit _ _ unset set => cond (bit_of number bit) set unset

theorem half_is (bit : Nat) (set : Bool) : ∀ items : List (Nat × α), half bit set items = items.filter fun one => bit_of one.1 bit == set
  | [] => rfl
  | one :: rest => by
    show cond _ (cond set (one :: half bit set rest) (half bit set rest)) (cond set (half bit set rest) (one :: half bit set rest)) = _
    rw [half_is bit set rest, List.filter_cons]
    cases bit_of one.1 bit <;> cases set <;> rfl
theorem near_among (fits : Nat × α → Bool) : ∀ {items : List (Nat × α)} {bits}, (∀ one ∈ items, fits one = true → one.1 = number) → ((among items bits).near number).filter fits = items.filter fits
  | _, 0, _ => rfl
  | items, bit + 1, only => by
    show (cond (bit_of number bit) ((among (half bit true items) bit).near number) ((among (half bit false items) bit).near number)).filter fits = _
    have here (set : Bool) (is : bit_of number bit = set) : ((among (half bit set items) bit).near number).filter fits = items.filter fits := by
      rw [half_is, near_among fits fun one member => only one (List.mem_filter.mp member).1, List.filter_filter]
      exact List.filter_congr fun one member => by cases fit : fits one <;> simp [fit, only one member, is]
    cases is : bit_of number bit
    · exact here false is
    · exact here true is
end Index

/-- Items with their numbers. -/
def by_numbers {α : Type} (number_of : α → Nat) (items : List α) : List (Nat × α) := items.map fun one => (number_of one, one)
theorem by_numbers_cons {α : Type} {number_of : α → Nat} {one : α} {items : List α} {numbered : List (Nat × α)} {number : Nat} (first : number_of one = number) (rest : by_numbers number_of items = numbered) :
    by_numbers number_of (one :: items) = (number, one) :: numbered := by rw [by_numbers, List.map_cons, first]; exact congrArg _ rest
/-- Items with the numbers of their keys. -/
abbrev by_keys {α : Type} (key_of : α → String) : List α → List (Nat × α) := by_numbers fun one => key_number (key_of one)
/-- The items of this number; `index` is of the items with their numbers. -/
noncomputable def Index.numbered (index : Index α) (number : Nat) : List α := ((index.near number).filter (·.1 == number)).map (·.2)
theorem Index.numbered_is {items : List α} {number_of : α → Nat} {index : Index α} (bits : Nat) (right : Index.among (by_numbers number_of items) bits = index) :
    index.numbered = fun number => items.filter (number_of · == number) := by
  funext number
  subst right
  rw [Index.numbered, Index.near_among _ fun one _ is => beq_iff_eq.mp is, by_numbers, List.filter_map, List.map_map]
  exact List.map_id' _
theorem Index.among_numbered {α : Type} {bits : Nat} {items numbered : List (Nat × α)} {index : Index α} (are : items = numbered) (is : among numbered bits = index) : among items bits = index := are ▸ is
/-- The items under this key; `index` is of the items with the numbers of their keys. -/
noncomputable def Index.under (index : Index α) (key_of : α → String) (key : String) : List α :=
  ((index.near (key_number key)).filter fun one => one.1 == key_number key && key_of one.2 == key).map (·.2)
theorem Index.under_is {items : List α} {key_of : α → String} {index : Index α} (bits : Nat) (right : Index.among (by_keys key_of items) bits = index) :
    index.under key_of = fun key => items.filter (key_of · == key) := by
  funext key
  subst right
  rw [Index.under, Index.near_among _ fun one _ is => beq_iff_eq.mp (Bool.and_eq_true_iff.mp is).1, by_keys, by_numbers, List.filter_map, List.map_map]
  refine (List.map_id' _).trans (List.filter_congr fun one _ => ?_)
  cases is : key_of one == key
  · simp [is]
  · simp [beq_iff_eq.mp is]

/-- What stands under each key of a list, however it is found: `under` gives what a search through the whole list does. -/
structure Table (α : Type) where
  items : List (String × α)
  under : String → List α
  right : under = fun key => (items.filter (·.1 == key)).map (·.2)
namespace Table
/-- What runs in the place of `of`: a search by hashes, made once, at the first question. The kernel, and so every theorem, knows `of` alone. -/
unsafe def hashed (items : List (String × α)) : Table α :=
  let found := Thunk.mk fun _ => items.foldr (init := ({} : Std.HashMap String (List α))) fun (key, one) there => there.insert key (one :: there.getD key [])
  ⟨items, fun key => found.get.getD key [], lcProof⟩
@[implemented_by hashed] def of (items : List (String × α)) : Table α := ⟨items, _, rfl⟩
/-- With nothing under this key. -/
def without (table : Table α) (key : String) : Table α where
  items := table.items.filter (·.1 ≠ key)
  under other := if other = key then [] else table.under other
  right := by
    funext other
    rw [List.filter_filter]
    by_cases same : other = key
    · rw [ite_eq_left same, List.filter_eq_nil_iff.mpr fun one _ => by simp [same], List.map_nil]
    · rw [ite_eq_right same, table.right]
      exact congrArg _ (List.filter_congr fun one _ => by by_cases is : one.1 = other <;> simp [is, same])
/-- With one more under this key, before what stands there. -/
def put (table : Table α) (key : String) (one : α) : Table α where
  items := (key, one) :: table.items
  under other := if other = key then one :: table.under other else table.under other
  right := by
    funext other
    by_cases same : other = key
    · subst same; simp [table.right]
    · simp [same, table.right, show (key == other) = false from beq_false_of_ne (Ne.symm same)]
def filter (table : Table α) (keeps : String × α → Bool) : Table α := of (table.items.filter keeps)
instance : Inhabited (Table α) := ⟨of []⟩
noncomputable def indexed (index : Index (String × α)) (key : String) : List α := (index.under (·.1) key).map (·.2)
theorem indexed_is {items : List (String × α)} {index : Index (String × α)} (bits : Nat) (right : Index.among (by_keys (·.1) items) bits = index) : indexed index = fun key => (items.filter (·.1 == key)).map (·.2) := by
  funext key; rw [indexed, Index.under_is bits right]
/-- The first thing under a key. -/
def lookup (table : Table α) (key : String) : Option α := (table.under key).head?
theorem lookup_is (table : Table α) : table.lookup key = table.items.lookup key := by
  rw [lookup, table.right]
  show ((table.items.filter (·.1 == key)).map (·.2)).head? = _
  induction table.items with
  | nil => rfl
  | cons one rest ih =>
    rw [List.lookup_cons, List.filter_cons, show (key == one.1) = (one.1 == key) from Bool.beq_comm]
    cases one.1 == key
    · exact ih
    · rfl
theorem mem_under {table : Table α} (h : one ∈ table.under key) : (key, one) ∈ table.items := by
  simp only [table.right, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨_, ⟨member, rfl⟩, rfl⟩ := h
  exact member
theorem mem {table : Table α} (h : table.lookup key = some one) : (key, one) ∈ table.items := mem_under (List.mem_of_head? h)
end Table

/-! ### Items by their places, and which numbers a list has -/

/-- Items with their places, by_places from one on. -/
def by_places {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | place, one :: rest => (place, one) :: by_places (place + 1) rest
/-- The item at a place, found in the tree of the by_places items. -/
noncomputable def Index.at_ (index : Index α) (place : Nat) : Option α := ((index.near place).filter (·.1 == place)).head?.map (·.2)
theorem by_places_at (place : Nat) : ∀ (items : List α) (first : Nat), ((by_places first items).filter (·.1 == first + place)).head?.map (·.2) = items[place]? := by
  induction place with
  | zero => intro items first; cases items <;> simp [by_places]
  | succ place ih =>
    intro items first
    cases items with
    | nil => rfl
    | cons one rest => simpa [by_places, Nat.add_assoc, Nat.add_comm 1] using ih rest (first + 1)
theorem Index.at_is (items : List α) (bits : Nat) : (Index.among (by_places 0 items) bits).at_ = (items[·]?) := by
  funext place
  rw [Index.at_, Index.near_among _ fun one _ is => beq_iff_eq.mp is]
  simpa using by_places_at place items 0
/-- What stands at each place of a list, however it is found. -/
structure Shelf (α : Type) where
  items : List α
  at_ : Nat → Option α
  right : at_ = (items[·]?)
namespace Shelf
/-- What runs in the place of `of`, as of a table's. -/
unsafe def arrayed (items : List α) : Shelf α := let all := items.toArray; ⟨items, (all[·]?), lcProof⟩
@[implemented_by arrayed] def of (items : List α) : Shelf α := ⟨items, _, rfl⟩
instance : Inhabited (Shelf α) := ⟨of []⟩
theorem indexed_is {α : Type} {items : List α} {index : Index α} (bits : Nat) (right : Index.among (by_places 0 items) bits = index) : index.at_ = (items[·]?) := right ▸ Index.at_is items bits
theorem is {shelf : Shelf α} (h : shelf.at_ place = some one) : shelf.items[place]? = some one := by rwa [shelf.right] at h
end Shelf

/-- The numbers of a list as the bits of one. -/
def marked : List Nat → Nat
  | [] => 0
  | one :: rest => marked rest ||| 1 <<< one
theorem marked_is (one : Nat) : ∀ numbers, (marked numbers).testBit one = decide (one ∈ numbers)
  | [] => by simp [marked]
  | first :: rest => by
    rw [marked, Nat.testBit_or, marked_is one rest, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [List.mem_cons, Bool.decide_or, Bool.or_comm, eq_comm]
/-- No number stands twice. -/
def distinct : List Nat → Bool
  | [] => true
  | one :: rest => !(marked rest).testBit one && distinct rest
theorem distinct_is : ∀ {numbers}, distinct numbers = true → numbers.Nodup
  | [], _ => .nil
  | one :: rest, is => by
    simp only [distinct, Bool.and_eq_true, marked_is, Bool.not_eq_true', decide_eq_false_iff_not] at is
    exact List.nodup_cons.mpr ⟨is.1, distinct_is is.2⟩
end Language.Wasm
