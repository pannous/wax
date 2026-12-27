/- A big size as the literal of a count. -/
import big_sizes
import heading
import compared
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "transforming% " name:str : term => `(variable% $name ∈ "map (list<int>, (int) -> int) -> list<int>")
/-- A list of what a function gives of each int of another. -/
theorem ints_from_ints {items results : List Value} {list : Nat} {state : State} {key : String} {held : List (String × Value)} (long : results.length = items.length) (there : state.objects[list]? = some (.list items))
    (each : ∀ (place : Nat) item, items[place]? = some item → ∀ more now, now.objects = state.objects ++ more → Calls exported key [item] now (Right fun value after => after = now ∧ results[place]? = some value) held) :
    Calls exported (key% "map (list<int>, (int) -> int) -> list<int>") [.object list, .function key held] state (Right fun value after => Joined state results value after) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (int_list_count _ (by exact Language.Kernel.kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (transforming% "held·") = some (.object list) ∧ now.read (transforming% "f") = some (.function key held) ∧ now.read (transforming% "out") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects ++ [.list (results.take done)]) items.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, by simp [State.counting, write_objects]⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, f_is, out_is, rfl, rfl, rfl⟩
    generalize ends : Post.onValue _ _ = post
    turning [held_is, f_is, out_is]
    subst ends
    onward int_list_item _ _ (by exact Language.Kernel.kept _ there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
    turning [held_is, f_is, out_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward each done item is _ _ (by rfl)
    rintro value _ ⟨rfl, is'⟩
    turning [held_is, f_is, out_is]
    onward int_list_add _ _ (List.getElem?_concat_length ..)
    rintro _ _ rfl
    turning [read_made, write_made, State.listed]
    exact ⟨⟨held_is, f_is, out_is, by rw [List.take_add_one, is']; rfl⟩, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, out_is, rfl, rfl, rfl⟩
    turning [out_is]
    rw [← long, List.take_length]; exact .new _

theorem int_list_reversed {items : List Value} {list : Nat} (state : State) (there : state.objects[list]? = some (.list items)) :
    Calls exported (key% "reverse (list<int>) -> list<int>") [.object list] state (Right fun value after => Joined state items.reverse value after) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (int_list_count _ (by exact there) _).mpr ?_
  straight []
  refine (range_makes _ _ _ _).mpr ?_
  straight []
  refine Calls.new (range_list 1 items.length items.length (by omega) _ _ (by simp [Ranges])) ?_
  rintro _ more ⟨ints_at, rfl, ints_there⟩
  straight []
  refine (ints_from_ints (items := ints 1 items.length) (results := items.reverse) (by simp [ints]) (by exact ints_there) ?_).ends_so ?_
  · intro place item is more now same
    obtain ⟨within, rfl⟩ : place < items.length ∧ item = .int (1 + place) := by
      have := List.getElem?_eq_some_iff.mp is; obtain ⟨low, is⟩ := this; exact ⟨by simpa [ints] using low, by rw [← is]; simp [ints]⟩
    have there' : now.objects[list]? = some (.list items) := by rw [same]; simp only [List.append_assoc]; exact Language.Kernel.kept _ there
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight []
    refine (int_list_count _ (by exact there') _).mpr ?_
    straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
    refine (int_list_item _ _ (by exact there')).ends_so ?_
    rintro value _ ⟨rfl, -, is⟩
    refine ⟨rfl, ?_⟩
    rw [List.getElem?_reverse within]
    rw [← is (by omega)]; congr 1; omega
  · rintro value _ ⟨more', address, rfl, rfl, high, there'⟩
    exact ⟨_, _, by simp only [List.append_assoc]; rfl, rfl, by simp at high; omega, there'⟩

macro "summing% " name:str : term => `(variable% $name ∈ "fold (list<int>, int, (int, int) -> int) -> int")
/-- A list of ints folded by a function that changes nothing: `sums done` is what stands after so many items. -/
theorem int_list_folded {items : List Int} {list : Nat} {state : State} {key : String} {held : List (String × Value)} (sums : Nat → Int) (there : state.objects[list]? = some (.list (items.map .int)))
    (each : ∀ (done : Nat) item, items[done]? = some item → ∀ now, now.objects = state.objects → Calls exported key [.int (sums done), .int item] now (Right fun value after => after = now ∧ value = .int (sums (done + 1))) held) :
    Calls exported (key% "fold (list<int>, int, (int, int) -> int) -> int") [.object list, .int (sums 0), .function key held] state (Right fun value after => after = state ∧ value = .int (sums items.length)) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (int_list_count _ (by exact there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (summing% "held·") = some (.object list) ∧ now.read (summing% "combined") = some (.function key held) ∧ now.read (summing% "value") = some (.int (sums done)) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects) items.length (by simp) ?_ ⟨by reads, by reads, by reads, rfl, rfl, rfl⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, f_is, value_is, rfl, rfl, rfl⟩
    generalize ends : Post.onValue _ _ = post
    turning [held_is, f_is, value_is]
    subst ends
    onward int_list_item (done + 1) (State.mk _ _ _ _) (by exact there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, List.getElem?_map, List.getElem?_eq_getElem within] at is
    cases is
    turning [read_made, write_made, held_is, f_is, value_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    onward each done _ (List.getElem?_eq_getElem within) (State.mk _ _ _ _) (by rfl)
    rintro value _ ⟨rfl, rfl⟩
    turning [read_made, write_made, held_is, f_is, limitOf]
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, value_is, rfl, rfl, rfl⟩
    turning [value_is]
/-- A magnitude as an int. -/
theorem whole_is {n : Nat} {value : Value} (state : State) (is : Whole state.objects n value) :
    Calls exported (key% "whole (Magnitude) -> int") [value] state (Grows state fun _ result => result = .int n) := by
  obtain ⟨limbs, ⟨address, list, rfl, record, there, -⟩, rfl, -, -⟩ := is
  have there' : state.objects[list]? = some (.list (digits limbs)) := there
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is record, List.lookup]
  onward int_list_reversed (State.mk _ _ _ _) (by exact there')
  rintro _ _ ⟨more, turned, rfl, rfl, -, there⟩
  straight []
  have listed : (digits limbs).reverse = (limbs.reverse.map Int.ofNat).map Value.int := by simp [digits]
  rw [listed] at there
  have folded := fun locals => int_list_folded (state := State.mk locals state.globals (state.objects ++ more) state.world) (key := key% "λ (fn λ, int, int) -> int" ∈ "whole (Magnitude) -> int") (held := []) (fun done => ((worth (limbs.drop (limbs.length - done)) : Nat) : Int)) (by exact there) ?_
  · simp only [Nat.sub_zero, List.drop_length, worth, List.length_map, List.length_reverse, Nat.sub_self, List.drop_zero] at folded
    refine (folded _).ends_so ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨more, rfl, rfl⟩
  · intro done item is now _
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [↓a_billion.calls, ↓(multiplied _ _).calls, ↓(added _ _).calls]
    rw [List.getElem?_map, Option.map_eq_some_iff] at is
    obtain ⟨limb, is, rfl⟩ := is
    have within : done < limbs.length := by simpa using (List.getElem?_eq_some_iff.mp is).1
    rw [List.getElem?_reverse within] at is
    obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp is
    rw [show limbs.length - done = limbs.length - (done + 1) + 1 by omega, List.drop_eq_getElem_cons (i := limbs.length - (done + 1)) (by omega)]
    simp only [worth, show limbs.length - (done + 1) = limbs.length - 1 - done by omega, is]
    simp; omega
/-- What stands before each round of a comparison: the limbs from a place on are the same. -/
def Alike (xs ys : List Nat) (a b : Nat) (state : State) (rest : Nat) (now : State) : Prop :=
  rest ≤ xs.length ∧ xs.drop rest = ys.drop rest ∧ now.read (variable% "i" ∈ "compared (Magnitude, Magnitude) -> int") = some (.int (rest - 1)) ∧
      now.read (variable% "a" ∈ "compared (Magnitude, Magnitude) -> int") = some (.object a) ∧ now.read (variable% "b" ∈ "compared (Magnitude, Magnitude) -> int") = some (.object b) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects
theorem unlike_ints (a b : Int) : Gives exported (key% "!= (int, int) -> bool") [.int a, .int b] (.truth (a ≠ b)) := by word_does []
/-- A limb of a list that stands. -/
theorem limb_read {limbs : List Nat} {address place : Nat} (state : State) (there : state.objects[address]? = some (.list (digits limbs))) (within : place < limbs.length) (post : Post) :
    Calls exported (key% "# (list<int>, int) -> int") [.object address, .int (place + 1)] state post ↔ post (.value (.int limbs[place])) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  straight [↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓counts, item_operates there]
  refine ⟨fun low => by omega, fun _ => ?_⟩
  simp [show ¬ (place : Int) < 0 by omega, called, digits, List.getElem?_eq_getElem within]
/-- How two sizes stand. -/
theorem sizes_compared {x y : Nat} {one two : Value} (state : State) (first : Whole state.objects x one) (second : Whole state.objects y two) :
    Calls exported (key% "compared (Magnitude, Magnitude) -> int") [one, two] state (Right fun value after => after = state ∧ value = .int (standing x y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  unfold Listed at ahere bhere
  have xcounts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) ahere post
  have ycounts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) bhere post
  have shorter : xs.length < ys.length → standing (worth xs) (worth ys) = -1 := fun less => by
    have : ¬ worth ys ≤ worth xs := fun more => by have := longer ytopped xbounded more; omega
    unfold standing; rw [ite_eq_left (by omega)]
  have shorter' : ys.length < xs.length → standing (worth xs) (worth ys) = 1 := fun less => by
    have : ¬ worth xs ≤ worth ys := fun more => by have := longer xtopped ybounded more; omega
    unfold standing; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is arecord, part_is brecord, List.lookup, ↓xcounts, ↓ycounts, digits_count, ↓(unlike_ints _ _).calls, ↓(below _ _).calls, ↓(subtracted _ _).calls]
  refine ⟨fun differ => ⟨fun less => (shorter less).symm, fun more => (shorter' (by omega)).symm⟩, fun same => ?_⟩
  refine Meets.loop (fun rest now => Alike xs ys a b state rest now) ?_ xs.length _ ⟨Nat.le_refl _, by rw [List.drop_length, List.drop_of_length_le (by omega)], by reads, by reads, by reads, rfl, rfl, rfl⟩
  rintro rest ⟨locals, _, _, _⟩ ⟨within, above, i_is, a_is, b_is, rfl, rfl, rfl⟩
  cases rest with
  | zero =>
    turning [i_is, ↓(at_least _ _).calls]
    simp only [List.drop_zero] at above
    simp [above, standing]
  | succ place =>
    have xin : place < xs.length := by omega
    have yin : place < ys.length := by omega
    rw [show ((place + 1 : Nat) : Int) - 1 = place by omega] at i_is
    have xread := fun locals post => limb_read (State.mk locals state.globals state.objects state.world) ahere xin post
    have yread := fun locals post => limb_read (State.mk locals state.globals state.objects state.world) bhere yin post
    turning [i_is, a_is, b_is, ↓(at_least _ _).calls, part_is arecord, part_is brecord, List.lookup, ↓(placed_from _ (Int.natCast_nonneg place)).calls, ↓xread, ↓yread, ↓(unlike_ints _ _).calls, ↓(below _ _).calls, ↓(subtracted _ _).calls]
    refine ⟨fun differ => ⟨fun less => ?_, fun more => ?_⟩, fun alike => ?_⟩
    · have := decides xbounded xin yin above less
      unfold standing; rw [ite_eq_left this]
    · have := decides ybounded yin xin above.symm (show ys[place] < xs[place] by omega)
      unfold standing; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · exact ⟨place, by omega, by omega, by rw [List.drop_eq_getElem_cons xin, List.drop_eq_getElem_cons yin, above, show xs[place] = ys[place] by omega], by reads, by reads [a_is], by reads [b_is], rfl, rfl, rfl⟩
rests_on whole_is
rests_on sizes_compared
theorem numeral_made (value : Int) (state : State) : Makes (key% "numeral (int) -> Term") [.int value] state (.numeral value) := by
  have tag : Gives exported (key% "NUMERAL_HASH () -> int") [] (.int 19) := by word_does []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls]
  makes made (.numeral value) rfl rfl rfl rfl
end Language.Kernel
