/- The library's product of two big sizes: each limb of the first times the second, added in its place. -/
import adding
import literals
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "multiplying% " name:str : term => `(variable% $name ∈ "product (Magnitude, Magnitude) -> Magnitude")
macro "multiplying% " name:str place:num : term => `(variable% $name $place ∈ "product (Magnitude, Magnitude) -> Magnitude")

/-! ### What a list of limbs is worth when one of them is put anew -/

theorem worth_put : ∀ (limbs : List Nat) (place limb : Nat), place < limbs.length → worth (limbs.set place limb) + 1000000000 ^ place * limbs.getD place 0 = worth limbs + 1000000000 ^ place * limb
  | [], _, _, within => by simp at within
  | first :: rest, 0, limb, _ => by simp [worth]; omega
  | first :: rest, place + 1, limb, within => by
    have := congrArg (1000000000 * ·) (worth_put rest place limb (by simpa using within))
    simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ'] at this
    simp only [Nat.succ_eq_add_one] at this
    simp only [List.set_cons_succ, worth, List.getD_cons_succ]
    omega
theorem Bounded.set {limbs : List Nat} (h : Bounded limbs) (place : Nat) {limb : Nat} (low : limb < 1000000000) : Bounded (limbs.set place limb) := by
  intro l is; rcases List.mem_or_eq_of_mem_set is with is | rfl
  · exact h l is
  · exact low
theorem digits_set {limbs : List Nat} {place limb : Nat} : (digits limbs).set place (.int limb) = digits (limbs.set place limb) := by simp [digits, List.map_set]
theorem worth_zeros (count : Nat) : worth (List.replicate count 0) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, worth, ih]
/-- Two limbs multiplied, with a third added and what was carried: less than a limb is carried on. -/
theorem carried_small {a b c d : Nat} (ha : a < 1000000000) (hb : b < 1000000000) (hc : c < 1000000000) (hd : d < 1000000000) : (a * b + c + d) / 1000000000 < 1000000000 := by
  have := Nat.mul_le_mul (show a ≤ 999999999 by omega) (show b ≤ 999999999 by omega)
  omega

/-- A limb of a list that stands, put anew. -/
theorem limb_set {limbs : List Nat} {address place limb : Nat} (state : State) (there : state.objects[address]? = some (.list (digits limbs))) (within : place < limbs.length) :
    Calls exported (key% "set (int, list<int>, int) -> ø") [.int limb, .object address, .int (place + 1)] state (Right fun _ after => after = state.listed address (digits (limbs.set place limb))) := by
  refine (int_list_set _ _ state there).then fun outcome after is => ?_
  cases outcome <;> first | trivial | exact is.elim | skip
  obtain ⟨_, is, rfl⟩ := is
  show _ = _
  rw [is (by omega), show ((place : Int) + 1 - 1).toNat = place by omega, digits_set]

macro "carried " is:term : tactic => `(tactic| simpa [State.read, State.write, State.counting, lookup_replaced, limitOf] using $is)
/-- What stands in both loops of a product: its numbers and the list it writes. -/
def Multiplying (n : Nat) (one two : Value) (base : State) (out : Nat) (limbs : List Nat) (now : State) : Prop :=
  limbs.length = n ∧ Bounded limbs ∧ now.read (multiplying% "a") = some one ∧ now.read (multiplying% "b") = some two ∧ now.read (multiplying% "limbs") = some (.object out) ∧ now.read (multiplying% "first·" 1) = some (.int 0) ∧
    now.globals = base.globals ∧ now.world = base.world ∧ now.objects = base.objects.set out (.list (digits limbs))
/-- After so many limbs of the first number. -/
def Rows (xs ys : List Nat) (one two : Value) (base : State) (out : Nat) (done : Nat) (now : State) : Prop :=
  ∃ limbs, Multiplying (xs.length + ys.length) one two base out limbs now ∧ worth limbs = worth (xs.take done) * worth ys ∧ ∀ place, done + ys.length ≤ place → limbs.getD place 0 = 0
/-- After so many limbs of the second number in the row of one limb of the first. -/
def Row (xs ys : List Nat) (one two : Value) (base outer : State) (out row : Nat) (done : Nat) (now : State) : Prop :=
  ∃ (limbs : List Nat) (carry : Nat), Multiplying (xs.length + ys.length) one two base out limbs now ∧ carry < 1000000000 ∧
    worth limbs + 1000000000 ^ (row + done) * carry = worth (xs.take row) * worth ys + 1000000000 ^ row * (xs.getD row 0 * worth (ys.take done)) ∧ (∀ place, row + ys.length ≤ place → limbs.getD place 0 = 0) ∧
    now.read (multiplying% "i") = some (.int row) ∧ now.read (multiplying% "carry") = some (.int carry) ∧ now.read (multiplying% "first·" 2) = some (.int 0) ∧
    now.read (multiplying% "at·" 1) = some (.int (row + 1)) ∧ now.read (limitOf (multiplying% "at·" 1)) = outer.read (limitOf (multiplying% "at·" 1))

theorem product_makes {x y : Nat} {one two : Value} (state : State) (first : Whole state.objects x one) (second : Whole state.objects y two) :
    Calls exported (key% "product (Magnitude, Magnitude) -> Magnitude") [one, two] state (Sizes state (x * y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  have ahere' : state.objects[as]? = some (.list (digits xs)) := ahere
  have bhere' : state.objects[bs]? = some (.list (digits ys)) := bhere
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is arecord, List.lookup]
  refine (int_list_count _ (by exact ahere') _).mpr ?_
  straight [part_is brecord, List.lookup]
  refine (int_list_count _ (by exact bhere') _).mpr ?_
  straight [↓(subtracted _ _).calls, ↓(added _ _).calls, digits_count]
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  onward (range_list 0 (xs.length + ys.length - 1) (xs.length + ys.length) (by omega) (State.mk _ _ _ _) state.objects.length (by unfold Ranges; simp)).fresh
  rintro _ _ ⟨more, rfl, list, rfl, there⟩
  straight []
  have zeroed (place : Nat) (item : Value) (is : (ints 0 (xs.length + ys.length))[place]? = some item) (now : State) : Calls exported (key% "λ (fn λ, int) -> int" ∈ "product (Magnitude, Magnitude) -> Magnitude") [item] now
      (Right fun value after => after = now ∧ (digits (List.replicate (xs.length + ys.length) 0))[place]? = some value) [] := by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    have := (List.getElem?_eq_some_iff.mp is).1
    simp [ints] at this
    simp [digits, List.getElem?_replicate, this]
  have mapped := fun locals => ints_from_ints (state := State.mk locals state.globals _ state.world) (results := digits (List.replicate (xs.length + ys.length) 0)) (by simp [digits, ints]) there fun place item is _ now _ => zeroed place item is now
  onward mapped _
  rintro _ _ ⟨others, out, after, rfl, past, listed⟩
  subst after
  straight []
  simp only [List.append_assoc] at listed ⊢ past
  generalize [Object.record "Range" [("from", .int 0), ("last", .int ((xs.length : Int) + ys.length - 1))]] ++ (more ++ others) = all at listed past ⊢
  have size : (digits xs).length = xs.length := digits_count
  have a_low := (List.getElem?_eq_some_iff.mp arecord).1
  have b_low := (List.getElem?_eq_some_iff.mp brecord).1
  have as_low := (List.getElem?_eq_some_iff.mp ahere').1
  have bs_low := (List.getElem?_eq_some_iff.mp bhere').1
  have high : state.objects.length ≤ out := by simp at past; omega
  have still {place : Nat} {it : Object} (there : state.objects[place]? = some it) (low : place < state.objects.length) (new : Object) : ((state.objects ++ all).set out new)[place]? = some it := by
    rw [List.getElem?_set_ne (by omega)]; exact Language.Kernel.kept _ there
  have out_low := (List.getElem?_eq_some_iff.mp listed).1
  have here (new : Object) : ((state.objects ++ all).set out new)[out]? = some new := List.getElem?_set_self out_low
  have unchanged : (state.objects ++ all) = (state.objects ++ all).set out (.list (digits (List.replicate (xs.length + ys.length) 0))) := by
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp listed
    have same := List.set_getElem_self (as := state.objects ++ all) low
    rw [is] at same; exact same.symm
  rw [unchanged]
  straight [part_is (still arecord a_low (.list (digits (List.replicate (xs.length + ys.length) 0)))), List.lookup]
  refine (int_list_count (State.mk _ _ _ _) (by exact still ahere' as_low _) _).mpr ?_
  straight [↓(subtracted _ _).calls, ↓(added _ _).calls, digits_count]
  refine Meets.each (Rows xs ys (.object a) (.object b) (State.mk [] state.globals (state.objects ++ all) state.world) out) xs.length (by omega) ?_ ?_ ?_
  · rintro row ⟨locals, _, _, _⟩ within ⟨limbs, ⟨long, bounded, a_is, b_is, limbs_is, first_is, rfl, rfl, rfl⟩, same, zeros⟩
    turning [read_made, write_made, a_is, b_is, limbs_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls, part_is (still brecord b_low (.list (digits limbs))), List.lookup]
    refine (int_list_count (State.mk _ _ _ _) (by exact still bhere' bs_low _) _).mpr ?_
    turning [read_made, write_made, locals_read, first_is, ↓(subtracted _ _).calls, ↓(added _ _).calls, digits_count]
    refine Meets.each (Row xs ys (.object a) (.object b) (State.mk [] state.globals (state.objects ++ all) state.world) (State.mk locals state.globals (state.objects ++ all) state.world) out row) ys.length (by omega) ?_ ?_ ?_
    · rintro done ⟨inner, _, _, _⟩ low ⟨limbs, carry, ⟨long, bounded, a_is, b_is, limbs_is, first_is, rfl, rfl, rfl⟩, slight, same, zeros, i_is, carry_is, second_is, at_is, limit_is⟩
      have x_low := limb_below xbounded row
      have y_low := limb_below ybounded done
      have l_low := limb_below bounded (row + done)
      have x_at : xs.getD row 0 = xs[row] := by simp [List.getD, List.getElem?_eq_getElem within]
      have y_at : ys.getD done 0 = ys[done] := by simp [List.getD, List.getElem?_eq_getElem low]
      have l_in : row + done < limbs.length := by omega
      have l_at : limbs.getD (row + done) 0 = limbs[row + done] := by simp [List.getD, List.getElem?_eq_getElem l_in]
      have put := worth_put limbs (row + done) ((xs[row] * ys[done] + limbs[row + done] + carry) % 1000000000) l_in
      have ynext := worth_next ys done
      have least := carried_small (x_at ▸ x_low) (y_at ▸ y_low) (l_at ▸ l_low) slight
      rw [x_at] at same; rw [y_at] at ynext; rw [l_at] at put
      turning [read_made, write_made, locals_read, a_is, b_is, limbs_is, first_is, i_is, carry_is, second_is, ↓(added _ _).calls, ↓(subtracted _ _).calls, part_is (still arecord a_low (.list (digits limbs))), List.lookup, ↓(placed_from row (by omega)).calls]
      refine (limb_read (State.mk _ _ _ _) (by exact still ahere' as_low _) within _).mpr ?_
      turning [read_made, write_made, locals_read, b_is, part_is (still brecord b_low (.list (digits limbs))), List.lookup, ↓(placed_from done (by omega)).calls]
      refine (limb_read (State.mk _ _ _ _) (by exact still bhere' bs_low _) low _).mpr ?_
      turning [read_made, write_made, locals_read, limbs_is, i_is, ↓(multiplied _ _).calls, ↓(added _ _).calls, ↓(placed_from (row + done) (by omega)).calls]
      have here_place : ((row : Int) + done + 1) = ((row + done : Nat) : Int) + 1 := by omega
      rw [here_place]
      refine (limb_read (State.mk _ _ _ _) (by exact here _) l_in _).mpr ?_
      turning [read_made, write_made, locals_read, carry_is, ↓(added _ _).calls, ↓a_billion.calls]
      generalize xs[row] = u at *
      generalize ys[done] = v at *
      generalize limbs[row + done] = w at *
      have total : ((u : Int) * v + w + carry) = (u * v + w + carry : Nat) := by simp
      rw [total, show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
      have parted := parted_is (u * v + w + carry) 1000000000 (by decide)
      refine (parted.1.calls _ _).mpr ?_
      turning [read_made, write_made, locals_read, limbs_is, i_is, ↓(added _ _).calls, ↓(placed_from (row + done) (by omega)).calls]
      rw [show ((u : Int) * v + w + carry) % 1000000000 = ((u * v + w + carry) % 1000000000 : Nat) by simp, here_place]
      onward limb_set (State.mk _ _ _ _) (by exact here _) l_in
      rintro _ _ rfl
      turning [read_made, write_made, locals_read, State.listed, List.set_set, ↓a_billion.calls]
      rw [total, show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
      refine (parted.2.calls _ _).mpr ?_
      turning [read_made, write_made, locals_read]
      refine ⟨⟨limbs.set (row + done) ((u * v + w + carry) % 1000000000), (u * v + w + carry) / 1000000000, ⟨by simpa using long, bounded.set _ (by omega), by carried a_is, by carried b_is, by carried limbs_is, by carried first_is, rfl, rfl, rfl⟩, least, ?_, fun place past => ?_, by carried i_is, by simp [State.read, State.write, lookup_replaced], by carried second_is, by carried at_is, by carried limit_is⟩, by simp [limitOf, State.read]⟩
      · have whole := congrArg (1000000000 ^ (row + done) * ·) (Nat.mod_add_div (u * v + w + carry) 1000000000)
        have apart : 1000000000 ^ row * (u * (worth (ys.take done) + 1000000000 ^ done * v)) = 1000000000 ^ row * (u * worth (ys.take done)) + 1000000000 ^ (row + done) * (u * v) := by
          rw [Nat.pow_add]; simp only [Nat.mul_add]; congr 1; ac_rfl
        simp only [Nat.mul_add] at whole
        rw [ynext, x_at, apart, ← Nat.add_assoc row, Nat.pow_succ, Nat.mul_assoc]
        omega
      · have := zeros place past
        simpa [List.getD, List.getElem?_set, show row + done ≠ place by omega] using this
    · refine ⟨limbs, 0, ⟨long, bounded, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩, by omega, by simpa [worth] using same, fun place past => zeros place past, ?_⟩
      · carried a_is
      · carried b_is
      · carried limbs_is
      · carried first_is
      · simp [State.read, State.write, State.counting, lookup_replaced, limitOf]
    · rintro ⟨inner, _, _, _⟩ ⟨limbs, carry, ⟨long, bounded, a_is, b_is, limbs_is, first_is, rfl, rfl, rfl⟩, slight, same, zeros, i_is, carry_is, second_is, at_is, limit_is⟩
      turning [read_made, write_made, locals_read, b_is, limbs_is, i_is, carry_is, part_is (still brecord b_low (.list (digits limbs))), List.lookup]
      refine (int_list_count (State.mk _ _ _ _) (by exact still bhere' bs_low _) _).mpr ?_
      turning [↓(added _ _).calls, digits_count]
      turning [↓(placed_from (row + ys.length) (by omega)).calls]
      have here_place : ((row : Int) + ys.length + 1) = ((row + ys.length : Nat) : Int) + 1 := by omega
      rw [here_place]
      onward limb_set (State.mk _ _ _ _) (by exact here _) (by omega)
      rintro _ _ rfl
      turning []
      have last_zero := zeros (row + ys.length) (Nat.le_refl _)
      have put := worth_put limbs (row + ys.length) carry (by omega)
      refine ⟨⟨limbs.set (row + ys.length) carry, ⟨by simpa using long, bounded.set _ slight, a_is, b_is, limbs_is, first_is, rfl, rfl, by simp [State.listed]⟩, ?_, fun place past => ?_⟩, at_is, limit_is⟩
      · rw [last_zero] at put
        rw [List.take_length] at same
        rw [worth_next, Nat.add_mul, Nat.mul_assoc]
        omega
      · have := zeros place (by omega)
        simpa [List.getD, List.getElem?_set, show row + ys.length ≠ place by omega] using this
  · refine ⟨List.replicate (xs.length + ys.length) 0, ⟨by simp, by intro l is; simp [List.mem_replicate] at is; omega, by reads, by reads, by reads, by reads, rfl, rfl, rfl⟩, by simp [worth_zeros, worth], fun place _ => by simp [List.getD, List.getElem?_replicate]; split <;> rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨limbs, ⟨long, bounded, a_is, b_is, limbs_is, first_is, rfl, rfl, rfl⟩, same, zeros⟩
    rw [List.take_length] at same
    turning [limbs_is]
    onward trimmed_makes (limbs := limbs) (address := out) (State.mk _ _ _ _) (by exact here _) bounded
    rintro value _ ⟨others, rfl, whole⟩
    turning []
    refine ⟨all.set (out - state.objects.length) (.list (digits limbs)) ++ others, by rw [List.set_append_right _ _ high, List.append_assoc], fun before long => ?_⟩
    rw [← List.append_assoc, ← same]
    exact whole _ (by simp [long])
rests_on product_makes
end Language.Kernel
