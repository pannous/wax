/- What stands under a key, found by a tree over numbers that the keys give: the kernel takes as long to compare two texts as
   for a thousand steps on numbers, so a program of many functions is read through this tree, which finds what a search through them all does. What stands at a place of
   a long list is found by the same tree, and whether numbers stand in a list by the bits of one number. -/
namespace Language.Wasm

/-- A text as a number below `KEY_NUMBERS`: a prime, so that keys that begin or end alike stand far apart. -/
def KEY_NUMBERS : Nat := 2039
/-- So many bits hold every number below it. -/
def KEY_BITS : Nat := 11
def key_number (key : String) : Nat := number key.toByteArray.data.toList % KEY_NUMBERS
where number : List UInt8 → Nat | [] => 0 | byte :: rest => 256 * number rest + byte.toNat

inductive Index (α : Type) where | leaf (items : List (Nat × α)) | fork (bit : Nat) (unset set : Index α)
namespace Index
/-- The tree of numbered items, forked by so many of their bits. -/
def among (items : List (Nat × α)) : Nat → Index α
  | 0 => .leaf items
  | bit + 1 => .fork bit (among (items.filter fun one => !one.1.testBit bit) bit) (among (items.filter fun one => one.1.testBit bit) bit)
/-- The few items that may have this number. -/
def near : Index α → Nat → List (Nat × α)
  | leaf items, _ => items
  | fork bit unset set, number => if number.testBit bit then set.near number else unset.near number

theorem near_among (fits : Nat × α → Bool) : ∀ {items : List (Nat × α)} {bits}, (∀ one ∈ items, fits one = true → one.1 = number) → ((among items bits).near number).filter fits = items.filter fits
  | _, 0, _ => rfl
  | items, bit + 1, only => by
    have kept : ∀ passes : Nat × α → Bool, (∀ one ∈ items, fits one = true → passes one = true) → (items.filter passes).filter fits = items.filter fits := fun passes all => by
      rw [List.filter_filter]
      exact List.filter_congr fun one member => by cases is : fits one <;> simp [all one member, is]
    simp only [among, near]
    split
    · next set => rw [near_among fits fun one member => only one (List.mem_filter.mp member).1]; exact kept _ fun one member is => by rw [only one member is]; exact set
    · next unset => rw [near_among fits fun one member => only one (List.mem_filter.mp member).1]; exact kept _ fun one member is => by rw [only one member is]; simpa using unset
end Index

/-- The items under this key; `index` is of the items with the numbers of their keys. -/
def Index.under (index : Index α) (key_of : α → String) (key : String) : List α := ((index.near (key_number key)).filter fun one => key_of one.2 == key).map (·.2)
theorem Index.under_is {items : List α} {key_of : α → String} {numbers : List Nat} (right : items.map (fun one => key_number (key_of one)) = numbers) (bits : Nat) :
    (Index.among (numbers.zip items) bits).under key_of = fun key => items.filter (key_of · == key) := by
  funext key
  subst right
  have paired : ∀ items : List α, (items.map fun one => key_number (key_of one)).zip items = items.map fun one => (key_number (key_of one), one) := fun items => by
    induction items with
    | nil => rfl
    | cons one items ih => simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [Index.under, Index.near_among _ fun one member is => ?_, paired, List.filter_map, List.map_map]
  · exact List.map_id' _
  · rw [paired] at member
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
    rw [← beq_iff_eq.mp is]

/-! ### Items by their places, and which numbers a list has -/

/-- Items with their places, by_places from one on. -/
def by_places : Nat → List α → List (Nat × α)
  | _, [] => []
  | place, one :: rest => (place, one) :: by_places (place + 1) rest
/-- The item at a place, found in the tree of the by_places items. -/
def Index.at_ (index : Index α) (place : Nat) : Option α := ((index.near place).filter (·.1 == place)).head?.map (·.2)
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
