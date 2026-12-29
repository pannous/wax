/- Sums and differences of the library's big sizes (wax/kernel/magnitude.wax), in the machine's words alone. -/
import counts
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
/-- What stands before each round of a sum: the limbs made so far and the carry are the sum of the limbs read. -/
def Adding (xs ys : List Nat) (a b : Nat) (state : State) (done : Nat) (now : State) : Prop :=
  ∃ (low : List Nat) (carry : Nat), low.length = done ∧ Bounded low ∧ carry ≤ 1 ∧
      worth low + 1000000000 ^ done * carry = worth (xs.take done) + worth (ys.take done) ∧
      now.read (variable% "a" ∈ "sum (Magnitude, Magnitude) -> Magnitude") = some (.object a) ∧ now.read (variable% "b" ∈ "sum (Magnitude, Magnitude) -> Magnitude") = some (.object b) ∧
      now.read (variable% "limbs" ∈ "sum (Magnitude, Magnitude) -> Magnitude") = some (.object state.objects.length) ∧ now.read (variable% "carry" ∈ "sum (Magnitude, Magnitude) -> Magnitude") = some (.int carry) ∧
      now.read (variable% "first·" ∈ "sum (Magnitude, Magnitude) -> Magnitude") = some (.int 0) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list (digits low)]
set_option maxHeartbeats 1000000 in
/-- The sum of two sizes, limb by limb with a carry. -/
theorem sum_is {x y : Nat} {one two : Value} {state : State} (first : Whole state.objects x one) (second : Whole state.objects y two) (xfits : Fits x) (yfits : Fits y) :
    Calls inWords (key% "sum (Magnitude, Magnitude) -> Magnitude") [one, two] state (Gets state (x + y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  have xfew := fits_few xtopped xfits
  have yfew := fits_few ytopped yfits
  have xshort : xs.length < 2 ^ 31 := by omega
  have yshort : ys.length < 2 ^ 31 := by omega
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  have arecord' := kept [.list []] arecord
  have brecord' := kept [.list []] brecord
  have ahere' := kept [.list []] ahere
  have bhere' := kept [.list []] bhere
  limbs_do [State.part, Object.fields, arecord', brecord', ahere', bhere', ↓limbs_count xs xshort, ↓limbs_count ys yshort, ↓most_does]
  refine Meets.count (Adding xs ys a b state) (max xs.length ys.length) (by omega) (by omega) ?_ ?_ ?_
  · rintro done now less ⟨low, carry, length, bounded, small_carry, same, a_is, b_is, limbs_is, carry_is, first_is, globals, world, objects⟩
    have u := limb_below xbounded done
    have v := limb_below ybounded done
    have xnext := worth_next xs done
    have ynext := worth_next ys done
    have xs_now : Sized now.objects xs (.object a) := by rw [objects]; exact xsized.later _
    have ys_now : Sized now.objects ys (.object b) := by rw [objects]; exact ysized.later _
    have there : now.objects[state.objects.length]? = some (.list (digits low)) := by rw [objects]; simp
    have short : (digits low).length < 2 ^ 30 := by rw [digits_count]; omega
    have added := fun item before there post => add_words (address := state.objects.length) (items := digits low) short item before there post
    simp only [List.getD_eq_getElem?_getD] at u v xnext ynext
    limbs_do [a_is, b_is, limbs_is, carry_is, first_is, ↓limb_of xs xbounded xshort xs_now, ↓limb_of ys ybounded yshort ys_now, ↓added, there]
    generalize xs[done]?.getD 0 = u' at *
    generalize ys[done]?.getD 0 = v' at *
    refine ⟨⟨low ++ [(u' + v' + carry) % 1000000000], (u' + v' + carry) / 1000000000, by simp [length], Bounded.more bounded (Nat.mod_lt _ (by decide)), by omega, ?_, ?_⟩, by reads, by reads⟩
    · have whole := congrArg (1000000000 ^ done * ·) (Nat.mod_add_div (u' + v' + carry) 1000000000)
      simp only [Nat.mul_add] at whole
      rw [worth_more, length, xnext, ynext, Nat.pow_succ, Nat.mul_assoc]; simp only [worth, Nat.mul_zero, Nat.add_zero]
      omega
    · refine ⟨by reads [a_is], by reads [b_is], by reads [limbs_is], by reads, by reads [first_is], globals, world, ?_⟩
      rw [write_objects, objects, List.set_append_right _ _ (Nat.le_refl _)]; simp [digits]
  · exact ⟨[], 0, rfl, by simp [Bounded], by omega, by simp [worth], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl, rfl⟩
  · rintro now ⟨low, carry, length, bounded, small_carry, same, a_is, b_is, limbs_is, carry_is, first_is, globals, world, objects⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same
    have there : (now.objects ++ [.list [.int carry]])[state.objects.length]? = some (.list (digits low)) := by rw [objects]; simp
    limbs_do [limbs_is, carry_is]
    refine (joined there (second := [.int carry]) (two := now.objects.length) (by simp) (by simp [digits_count]; omega) (by simp; exact small)).new ?_
    rintro _ more ⟨list, rfl, after, items⟩
    refine (trimmed_is (limbs := low ++ [carry]) (address := list) (by unfold Listed; rw [items]; simp [digits]) (Bounded.more bounded (by omega)) (by simp; omega)).new ?_
    rintro _ rest whole
    refine ⟨nofun, _, .list (digits low) :: ([.list [.int carry]] ++ more ++ rest), rfl, by simp [objects, globals, world], ?_⟩
    rw [worth_more, length] at whole
    simpa [worth, same, last] using whole.among (other := (state.objects.length ≤ ·)) fun _ _ after => by simp [objects] at after; omega
theorem worth_least {limbs : List Nat} (topped : Topped limbs) (some_limb : limbs ≠ []) : 1000000000 ^ (limbs.length - 1) ≤ worth limbs := by
  rcases List.eq_nil_or_concat limbs with rfl | ⟨init, last, rfl⟩
  · exact absurd rfl some_limb
  · have not_zero : last ≠ 0 := topped last (by simp)
    rw [List.concat_eq_append, worth_more]; simp only [worth, Nat.mul_zero, Nat.add_zero, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left _ _)
/-- The larger number has no fewer limbs. -/
theorem longer {low high : List Nat} (topped : Topped low) (bounded : Bounded high) (less : worth low ≤ worth high) : low.length ≤ high.length := by
  apply Nat.le_of_not_lt; intro more
  have least := worth_least topped (by intro none; simp [none] at more)
  have := Nat.pow_le_pow_right (show 0 < 1000000000 by decide) (show high.length ≤ low.length - 1 by omega)
  have := worth_below bounded
  omega
/-- What stands before each round of a difference: with the limbs made and those taken away, the limbs read and what is borrowed. -/
def Taking (xs ys : List Nat) (a b : Nat) (state : State) (done : Nat) (now : State) : Prop :=
  ∃ (low : List Nat) (borrow : Nat), low.length = done ∧ Bounded low ∧ borrow ≤ 1 ∧
      worth low + worth (ys.take done) = worth (xs.take done) + 1000000000 ^ done * borrow ∧
      now.read (variable% "a" ∈ "difference (Magnitude, Magnitude) -> Magnitude") = some (.object a) ∧ now.read (variable% "b" ∈ "difference (Magnitude, Magnitude) -> Magnitude") = some (.object b) ∧
      now.read (variable% "limbs" ∈ "difference (Magnitude, Magnitude) -> Magnitude") = some (.object state.objects.length) ∧ now.read (variable% "borrow" ∈ "difference (Magnitude, Magnitude) -> Magnitude") = some (.int borrow) ∧
      now.read (variable% "first·" ∈ "difference (Magnitude, Magnitude) -> Magnitude") = some (.int 0) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list (digits low)]
set_option maxHeartbeats 1000000 in
/-- The difference of two sizes, the second no larger, limb by limb with what is borrowed. -/
theorem difference_is {x y : Nat} {one two : Value} {state : State} (first : Whole state.objects x one) (second : Whole state.objects y two) (xfits : Fits x) (less : y ≤ x) :
    Calls inWords (key% "difference (Magnitude, Magnitude) -> Magnitude") [one, two] state (Gets state (x - y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  have xfew := fits_few xtopped xfits
  have yfew := longer ytopped xbounded less
  have xshort : xs.length < 2 ^ 31 := by omega
  have yshort : ys.length < 2 ^ 31 := by omega
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  have arecord' := kept [.list []] arecord
  have ahere' := kept [.list []] ahere
  limbs_do [State.part, Object.fields, arecord', ahere', ↓limbs_count xs xshort]
  refine Meets.count (Taking xs ys a b state) xs.length (by omega) (by omega) ?_ ?_ ?_
  · rintro done now within ⟨low, borrow, length, bounded, small_borrow, same, a_is, b_is, limbs_is, borrow_is, first_is, globals, world, objects⟩
    have u := limb_below xbounded done
    have v := limb_below ybounded done
    have xnext := worth_next xs done
    have ynext := worth_next ys done
    have record : now.objects[a]? = some (.record "Magnitude" [("limbs", .object as)]) := by rw [objects]; exact kept _ arecord
    have read : now.objects[as]? = some (.list (digits xs)) := by rw [objects]; exact kept _ ahere
    have ys_now : Sized now.objects ys (.object b) := by rw [objects]; exact ysized.later _
    have there : now.objects[state.objects.length]? = some (.list (digits low)) := by rw [objects]; simp
    have short : (digits low).length < 2 ^ 30 := by rw [digits_count]; omega
    have added := fun item before there post => add_words (address := state.objects.length) (items := digits low) short item before there post
    simp only [List.getD_eq_getElem?_getD] at u v xnext ynext
    rw [List.getElem?_eq_getElem within, Option.getD_some] at u xnext
    limbs_do [State.part, Object.fields, record, read, a_is, b_is, limbs_is, borrow_is, first_is, ↓limb_does xs xbounded xshort, ↓limb_of ys ybounded yshort ys_now, ↓added, there]
    generalize xs[done] = u' at *
    generalize ys[done]?.getD 0 = v' at *
    have step (n next : Nat) (is : n + v' + borrow = u' + 1000000000 * next) : worth (low ++ [n]) + worth (ys.take (done + 1)) = worth (xs.take (done + 1)) + 1000000000 ^ (done + 1) * next := by
      have whole := congrArg (1000000000 ^ done * ·) is
      simp only [Nat.mul_add] at whole
      rw [worth_more, length, xnext, ynext, Nat.pow_succ, Nat.mul_assoc]; simp only [worth, Nat.mul_zero, Nat.add_zero]
      omega
    refine ⟨fun less => ?_, fun enough => ?_⟩
    · refine ⟨⟨low ++ [u' + 1000000000 - v' - borrow], 1, by simp [length], Bounded.more bounded (by omega), by omega, step _ _ (by omega),
        by reads [a_is], by reads [b_is], by reads [limbs_is], by reads, by reads [first_is], globals, world, ?_⟩, by reads, by reads⟩
      rw [objects, List.set_append_right _ _ (Nat.le_refl _)]; simp [digits]; omega
    · refine ⟨⟨low ++ [u' - v' - borrow], 0, by simp [length], Bounded.more bounded (by omega), by omega, step _ _ (by omega),
        by reads [a_is], by reads [b_is], by reads [limbs_is], by reads, by reads [first_is], globals, world, ?_⟩, by reads, by reads⟩
      rw [objects, List.set_append_right _ _ (Nat.le_refl _)]; simp [digits]; omega
  · exact ⟨[], 0, rfl, by simp [Bounded], by omega, by simp [worth], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl, rfl⟩
  · rintro now ⟨low, borrow, length, bounded, small_borrow, same, a_is, b_is, limbs_is, borrow_is, first_is, globals, world, objects⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same
    have below := worth_below bounded
    rw [length] at below
    have none : borrow = 0 := by
      apply Nat.eq_zero_of_not_pos; intro some_borrow
      rw [show borrow = 1 by omega] at same; omega
    limbs_do [limbs_is]
    refine (trimmed_is (limbs := low) (address := state.objects.length) (by unfold Listed; rw [objects]; simp) bounded (by omega)).new ?_
    rintro _ rest whole
    refine ⟨nofun, _, .list (digits low) :: rest, rfl, by simp [objects, globals, world], ?_⟩
    rw [none, Nat.mul_zero] at same
    rw [show worth xs - worth ys = worth low by omega]
    simpa [last] using whole.among (other := (state.objects.length ≤ ·)) fun _ _ after => by simp [objects] at after; omega
rests_on sum_is
rests_on difference_is
end Language.Kernel.Runtime
