/- The library's big sizes in room for numbers of any length: their sum, their difference and the literal of a count. -/
import joined_lists
import worths
import fitting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- New objects and nothing else, among them this. -/
abbrev Grows (state : State) (holds : List Object → Value → Prop) : Post := Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ holds after.objects value
/-- The size of this number, in new objects: found again whatever the objects before hold. -/
abbrev Sizes (state : State) (n : Nat) : Post := Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∀ before : List Object, before.length = state.objects.length → Whole (before ++ more) n value
theorem Joined.anew {state after : State} {items : List Value} {value : Value} (h : Joined state items value after) : ∃ more list, after = { state with objects := state.objects ++ more } ∧ value = .object list ∧
    list < (state.objects ++ more).length ∧ ∀ before : List Object, before.length = state.objects.length → (before ++ more)[list]? = some (.list items) := by
  obtain ⟨more, list, rfl, rfl, past, listed⟩ := h
  refine ⟨more, list, rfl, rfl, (List.getElem?_eq_some_iff.mp listed).1, fun before long => ?_⟩
  rw [List.getElem?_append_right (by omega)] at listed ⊢
  rw [long]; exact listed
theorem a_billion : Gives exported (key% "LIMB () -> int") [] (.int 1000000000) := by word_does []
theorem placed_from (index : Int) (low : 0 ≤ index) : Gives exported (key% "position_of_index (int) -> int") [.int index] (.int (index + 1)) := by word_does [↓(below _ _).calls, ↓(added _ _).calls]; omega
theorem magnitude_makes (list : Value) (state : State) (post : Post) : Calls exported (key% "Magnitude (list<int>) -> Magnitude") [list] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Magnitude" [("limbs", list)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

/-- The first items of a list, as a new one. -/
theorem int_list_taken {items : List Value} {address : Nat} (state : State) (there : state.objects[address]? = some (.list items)) {n : Nat} (within : n ≤ items.length) :
    Calls exported (key% "take (list<int>, int) -> list<int>") [.object address, .int n] state (Right fun value after => Joined state (items.take n) value after) := by
  have ends (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (n - 1))])) (post : Post) :
      Calls exported (key% "slice_end (list<int>, Range) -> int") [.object address, .object range] now post ↔ post (.value (.int n)) now := by
    have counts := fun locals post => int_list_count (State.mk locals now.globals now.objects now.world) at_ post
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [part_is is, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls, List.lookup]
    omega
  have slices (now : State) (range : Nat) (at_ : now.objects[address]? = some (.list items)) (is : now.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (n - 1))])) :
      Calls exported (key% "excerpt (list<int>, Range) -> list<int>") [.object address, .object range] now (Right fun value after => value = .object now.objects.length ∧ after = { now with objects := now.objects ++ [.list (items.take n)] }) := by
    have ends := fun locals post => ends (State.mk locals now.globals now.objects now.world) range at_ is post
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is is, List.lookup, ↓ends, ↓(subtracted _ _).calls, slice_operates at_ (Int.natCast_nonneg _) (Int.ofNat_le.mpr within)]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(subtracted _ _).calls]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.ends_so (slices _ _ (by exact Language.Kernel.kept _ there) (by simp)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, _, by simp only [List.append_assoc]; rfl, rfl, by simp, by simp⟩

/-- The number of a list of limbs, without the zeros on top. -/
theorem trimmed_makes {limbs : List Nat} {address : Nat} (state : State) (there : Listed state.objects limbs address) (bounded : Bounded limbs) :
    Calls exported (key% "trimmed (list<int>) -> Magnitude") [.object address] state (Sizes state (worth limbs)) := by
  have there' : state.objects[address]? = some (.list (digits limbs)) := there
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there' post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓counts, digits_count]
  refine Meets.loop (fun rest now => rest ≤ limbs.length ∧ now.read (variable% "count" ∈ "trimmed (list<int>) -> Magnitude") = some (.int rest) ∧ now.read (variable% "limbs" ∈ "trimmed (list<int>) -> Magnitude") = some (.object address) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ∧ worth (limbs.take rest) = worth limbs) ?_ limbs.length _ ⟨Nat.le_refl _, by reads, by reads, rfl, rfl, rfl, by simp⟩
  rintro rest ⟨locals, _, _, _⟩ ⟨within, counted, held, rfl, rfl, rfl, same⟩
  have takes (n : Nat) (inside : n ≤ limbs.length) := fun locals => int_list_taken (State.mk locals state.globals state.objects state.world) there' (n := n) (by rw [digits_count]; exact inside)
  cases rest with
  | zero =>
    turning [counted, held, ↓(above _ _).calls]
    onward takes 0 (by omega) _
    rintro _ _ joined
    obtain ⟨more, list, rfl, rfl, -, listed⟩ := joined.anew
    turning []
    refine (magnitude_makes _ _ _).mpr ?_
    turning []
    exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => ⟨limbs.take 0, ⟨_, list, rfl, by simp [← long, ← List.append_assoc], by unfold Listed; rw [← digits_taken, ← List.append_assoc]; exact Language.Kernel.kept _ (listed before long), trivial⟩, same, bounded.take 0, by simp [Topped]⟩⟩
  | succ rest =>
    have here : limbs[rest]? = some limbs[rest] := List.getElem?_eq_getElem (by omega)
    turning [counted, held, ↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(placed_from _ (Int.natCast_nonneg rest)).calls]
    onward int_list_item (rest + 1) (State.mk _ _ _ _) (by exact there')
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((rest : Int) + 1 - 1).toNat = rest by omega, digits_at here] at item_at
    cases item_at
    turning [counted, held, ↓(same_ints _ _).calls, ↓(subtracted _ _).calls]
    refine ⟨fun zero => ⟨rest, by omega, by omega, rfl, by rw [← same, worth_zero (by rw [here, zero])]⟩, fun some_limb => ?_⟩
    onward takes (rest + 1) (by omega) _
    rintro _ _ joined
    obtain ⟨more, list, rfl, rfl, -, listed⟩ := joined.anew
    turning []
    refine (magnitude_makes _ _ _).mpr ?_
    turning []
    exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => ⟨limbs.take (rest + 1), ⟨_, list, rfl, by simp [← long, ← List.append_assoc], by unfold Listed; rw [← digits_taken, ← List.append_assoc]; exact Language.Kernel.kept _ (listed before long), trivial⟩, same, bounded.take _, topped_taken here (by omega)⟩⟩

theorem limb_is {limbs : List Nat} {value : Value} (index : Nat) (state : State) (sized : Sized state.objects limbs value) :
    Calls exported (key% "limb (Magnitude, int) -> int") [value, .int index] state (Right fun value after => after = state ∧ value = .int (limbs.getD index 0 : Nat)) := by
  obtain ⟨address, list, rfl, record, there, -⟩ := sized
  have there' : state.objects[list]? = some (.list (digits limbs)) := there
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there' post
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is record, List.lookup, ↓counts, digits_count, ↓(below _ _).calls, ↓(placed_from _ (Int.natCast_nonneg index)).calls]
  refine ⟨fun within => ?_, fun past => ?_⟩
  · refine Calls.ends_so (int_list_item (index + 1) (State.mk _ _ _ _) (by exact there')) ?_
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((index : Int) + 1 - 1).toNat = index by omega, digits_at (List.getElem?_eq_getElem within)] at item_at
    cases item_at
    simp [List.getElem?_eq_getElem within]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt (by omega : ¬ index < limbs.length))]

/-- The difference of two sizes, the second no larger, limb by limb with what is borrowed. -/
theorem difference_makes {x y : Nat} {one two : Value} (state : State) (first : Whole state.objects x one) (second : Whole state.objects y two) (less : y ≤ x) :
    Calls exported (key% "difference (Magnitude, Magnitude) -> Magnitude") [one, two] state (Sizes state (x - y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  have yfew := longer ytopped xbounded less
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  have arecord' := Language.Kernel.kept [.list []] arecord
  have ahere' : (state.objects ++ [.list []])[as]? = some (.list (digits xs)) := Language.Kernel.kept [.list []] ahere
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is arecord', List.lookup]
  refine (int_list_count _ (by exact ahere') _).mpr ?_
  straight [↓(subtracted _ _).calls, ↓(added _ _).calls, digits_count]
  refine Meets.each (Taking xs ys a b state) xs.length (by omega) ?_ ?_ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨low, borrow, length, bounded, small_borrow, same, a_is, b_is, limbs_is, borrow_is, first_is, rfl, rfl, rfl⟩
    have u := limb_below xbounded done
    have v := limb_below ybounded done
    have xnext := worth_next xs done
    have ynext := worth_next ys done
    have record := Language.Kernel.kept [.list (digits low)] arecord
    have read : (state.objects ++ [.list (digits low)])[as]? = some (.list (digits xs)) := Language.Kernel.kept _ ahere
    simp only [List.getD_eq_getElem?_getD] at u v xnext ynext
    rw [List.getElem?_eq_getElem within, Option.getD_some] at u xnext
    turning [read_made, write_made, a_is, b_is, limbs_is, borrow_is, first_is, part_is record, List.lookup, ↓(added _ _).calls, ↓(subtracted _ _).calls, ↓(placed_from _ (Int.natCast_nonneg done)).calls]
    onward int_list_item (done + 1) (State.mk _ _ _ _) (by exact read)
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, digits_at (List.getElem?_eq_getElem within)] at item_at
    cases item_at
    turning [read_made, write_made, b_is, borrow_is]
    onward limb_is done (State.mk _ _ _ _) (by exact ysized.later _)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, limbs_is, borrow_is, ↓(subtracted _ _).calls, ↓(below _ _).calls, ↓(added _ _).calls, ↓(multiplied _ _).calls, ↓a_billion.calls]
    generalize xs[done] = u' at *
    generalize ys[done]?.getD 0 = v' at *
    have step (n next : Nat) (is : n + v' + borrow = u' + 1000000000 * next) : worth (low ++ [n]) + worth (ys.take (done + 1)) = worth (xs.take (done + 1)) + 1000000000 ^ (done + 1) * next := by
      have whole := congrArg (1000000000 ^ done * ·) is
      simp only [Nat.mul_add] at whole
      rw [worth_more, length, xnext, ynext, Nat.pow_succ, Nat.mul_assoc]; simp only [worth, Nat.mul_zero, Nat.add_zero]
      omega
    have new : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low)) := by simp
    refine ⟨fun less => ?_, fun enough => ?_⟩
    · onward int_list_add _ (State.mk _ _ _ _) (by exact new)
      rintro _ _ rfl
      turning [read_made, write_made, State.listed]
      refine ⟨⟨low ++ [u' + 1000000000 - v' - borrow], 1, by simp [length], Bounded.more bounded (by omega), by omega, step _ _ (by omega),
        by simpa [State.read, lookup_replaced] using a_is, by simpa [State.read, lookup_replaced] using b_is, by simpa [State.read, lookup_replaced] using limbs_is, by simp [State.read, lookup_replaced], by simpa [State.read, lookup_replaced] using first_is, rfl, rfl, by simp [digits]; omega⟩, by simp [State.read, lookup_replaced, limitOf]⟩
    · onward int_list_add _ (State.mk _ _ _ _) (by exact new)
      rintro _ _ rfl
      turning [read_made, write_made, State.listed]
      refine ⟨⟨low ++ [u' - v' - borrow], 0, by simp [length], Bounded.more bounded (by omega), by omega, step _ _ (by omega),
        by simpa [State.read, lookup_replaced] using a_is, by simpa [State.read, lookup_replaced] using b_is, by simpa [State.read, lookup_replaced] using limbs_is, by simp [State.read, lookup_replaced], by simpa [State.read, lookup_replaced] using first_is, rfl, rfl, by simp [digits]; omega⟩, by simp [State.read, lookup_replaced, limitOf]⟩
  · exact ⟨[], 0, rfl, by simp [Bounded], by omega, by simp [worth], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨low, borrow, length, bounded, small_borrow, same, a_is, b_is, limbs_is, borrow_is, first_is, rfl, rfl, rfl⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same
    have below := worth_below bounded
    rw [length] at below
    have none : borrow = 0 := by
      apply Nat.eq_zero_of_not_pos; intro some_borrow
      rw [show borrow = 1 by omega] at same; omega
    turning [limbs_is]
    onward trimmed_makes (limbs := low) (address := state.objects.length) (State.mk _ _ (state.objects ++ [Object.list (digits low)]) _) (by unfold Listed; simp) bounded
    rintro value _ ⟨more, rfl, whole⟩
    rw [none, Nat.mul_zero] at same
    turning []
    exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => by rw [show worth xs - worth ys = worth low by omega, ← List.append_assoc]; exact whole (before ++ [Object.list (digits low)]) (by simp [long])⟩
rests_on difference_makes
end Language.Kernel
