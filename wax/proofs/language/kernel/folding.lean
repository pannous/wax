/- A list of small ints folded, and the first item found (wax's lists), in the machine's words alone. -/
import keeping
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
theorem walked_does {address : Nat} {state : State} {post : Post} : Calls inWords (key% "walked (list<int>) -> list<int>") [.object address] state post ↔ post (.value (.object address)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
/-- The one variable of `fold` with this name. -/
macro "folding% " name:str : term => `(variable% $name ∈ "fold (list<int>, int, (int, int) -> int) -> int")
/-- A list folded by a function that changes nothing: `sums done` is what stands after so many items. -/
theorem folded {items : List Int} {address : Nat} {state : State} {key : String} {held : List (String × Value)} (sums : Nat → Int) (there : state.objects[address]? = some (.list (numbers items)))
    (few : items.length < 2 ^ 30) (said : ∀ item ∈ items, inWord item = true)
    (gives : ∀ done (within : done < items.length) now post, now.objects = state.objects → (Calls inWords key [.int (sums done), .int items[done]] now post held ↔ post (.value (.int (sums (done + 1)))) now)) (post : Post) :
    Calls inWords (key% "fold (list<int>, int, (int, int) -> int) -> int") [.object address, .int (sums 0), .function key held] state post ↔ post (.value (.int (sums items.length))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have length : (numbers items).length = items.length := by simp [numbers]
  limbs_do [↓walked_does, ↓count_words (items := numbers items) (by omega), there]
  refine Meets.count (fun done now => (now.read (folding% "held·") = some (.object address) ∧ now.read (folding% "combined") = some (.function key held) ∧ now.read (folding% "value") = some (.int (sums done))) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) items.length (by simp [length]) (by omega) ?_ ?_ ?_
  · rintro done now within ⟨⟨held_is, combined_is, value_is⟩, globals, world, objects⟩
    have read : now.objects[address]? = some (.list (numbers items)) := by rw [objects]; exact there
    have here : (numbers items)[done]? = some (.int items[done]) := by simp [numbers, List.getElem?_eq_getElem within]
    have item := fun now there post => item_words (address := address) here (by omega) (said _ (List.getElem_mem within)) now there post
    limbs_do [held_is, combined_is, value_is, ↓item, read]
    refine ⟨key, held, ⟨rfl, rfl⟩, (gives done within _ _ (by simp [written_objects, objects])).mpr ?_⟩
    limbs_do []
    exact ⟨⟨⟨by reads [held_is], by reads [combined_is], by reads⟩, globals, world, objects⟩, by reads, by reads⟩
  · exact ⟨⟨by reads [State.counting], by reads [State.counting], by reads [State.counting]⟩, rfl, rfl, rfl⟩
  · rintro now ⟨⟨held_is, combined_is, value_is⟩, globals, world, objects⟩
    limbs_do [value_is, globals, world, objects]
/-- The one variable of `index_where` with this name. -/
macro "where% " name:str : term => `(variable% $name ∈ "index_where (list<int>, (int) -> bool) -> position")
/-- The position of the first item that fits, counted from 1, or 0. -/
def position (fits : Int → Bool) (items : List Int) : Nat := ((items.findIdx? fits).map (· + 1)).getD 0
section
variable {items : List Int} {address : Nat} {state : State} {key : String} {held : List (String × Value)} (fits : Int → Bool) (there : state.objects[address]? = some (.list (numbers items)))
    (few : items.length < 2 ^ 30) (said : ∀ item ∈ items, inWord item = true)
    (gives : ∀ item ∈ items, ∀ now post, now.objects = state.objects → now.globals = state.globals → (Calls inWords key [.int item] now post held ↔ post (.value (.truth (fits item))) now)) (post : Post)
include there few said gives
theorem place_found : Calls inWords (key% "index_where (list<int>, (int) -> bool) -> position") [.object address, .function key held] state post ↔ post (.value (.int (position fits items))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have length : (numbers items).length = items.length := by simp [numbers]
  have counted := count_words (address := address) (items := numbers items) (by omega)
  limbs_do []
  generalize ends_is : (Post.onValue _ _ : Post) = ends
  refine Meets.loop (fun rest now => ∃ done, rest + done = items.length ∧ (∀ place (less : place < done) (within : place < items.length), fits items[place] = false) ∧
    now.read (where% "xs") = some (.object address) ∧ now.read (where% "fits") = some (.function key held) ∧ now.read (where% "at") = some (.int done) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) ?_ items.length _ ⟨0, by omega, by omega, by reads, by reads, by reads, rfl, rfl, rfl⟩
  rintro rest now ⟨done, all, before, xs_is, fits_is, at_is, globals, world, objects⟩
  have read : now.objects[address]? = some (.list (numbers items)) := by rw [objects]; exact there
  by_cases last : done = items.length
  · limbs_do [xs_is, at_is, ↓counted, read, length, last]
    subst ends_is
    limbs_do []
    have none : position fits items = 0 := by
      have : items.findIdx? fits = none := by
        rw [List.findIdx?_eq_none_iff]; intro item is
        obtain ⟨place, within, rfl⟩ := List.getElem_of_mem is
        exact before place (by omega) within
      simp [position, this]
    rw [none, globals, world, objects]; exact ⟨rfl, rfl⟩
  · have within : done < items.length := by omega
    have here : (numbers items)[done]? = some (.int items[done]) := by simp [numbers, List.getElem?_eq_getElem within]
    have item := fun now there post => item_words (address := address) here (by omega) (said _ (List.getElem_mem within)) now there post
    limbs_do [xs_is, fits_is, at_is, ↓counted, read, length, within, ↓item]
    refine ⟨key, held, ⟨rfl, rfl⟩, (gives _ (List.getElem_mem within) _ _ (by simp [written_objects, objects]) (by exact globals)).mpr ?_⟩
    by_cases fit : fits items[done] = true
    · limbs_do [fit]
      subst ends_is
      have first : position fits items = done + 1 := by
        have : items.findIdx? fits = some done := by
          rw [List.findIdx?_eq_some_iff_getElem]
          exact ⟨within, fit, fun place less => by simp [before place less (by omega)]⟩
        simp [position, this]
      limbs_do [first, globals, world, objects]
    · limbs_do [fit]
      refine ⟨rest - 1, by omega, done + 1, by omega, fun place less within' => ?_, xs_is, fits_is, by omega, globals, world, objects⟩
      by_cases same : place = done
      · subst same; simpa using fit
      · exact before place (by omega) within'
/-- The first item that fits, or nothing. -/
theorem found : Calls inWords (key% "find (list<int>, (int) -> bool) -> int?") [.object address, .function key held] state post ↔ post (.value (((items.find? fits).map Value.int).getD .nothing)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
  refine (place_found fits (by exact there) few said (by exact gives) _).mpr ?_
  cases is : items.findIdx? fits with
  | none =>
    have none : items.find? fits = none := by rw [List.find?_eq_none]; simpa using List.findIdx?_eq_none_iff.mp is
    rw [show position fits items = 0 by simp [position, is], none]
    limbs_do []
  | some place =>
    obtain ⟨within, fit, before⟩ := List.findIdx?_eq_some_iff_getElem.mp is
    have first : items.find? fits = some items[place] := List.find?_eq_some_iff_getElem.mpr ⟨fit, place, within, rfl, fun earlier less => by simpa using before earlier less⟩
    have here : (numbers items)[place]? = some (.int items[place]) := by simp [numbers, List.getElem?_eq_getElem within]
    have small_item := said _ (List.getElem_mem within)
    have length : (numbers items).length = items.length := by simp [numbers]
    have item := fun now there post => item_words (address := address) here (by omega) small_item now there post
    have low : items[place].natAbs.log2 < leastUnsaidBits := by simpa using word_said small_item
    have box (state : State) : inWords.operate state "box" [.int items[place]] = (state, .value (.int items[place])) := by word_computes [small_item, low]
    rw [show position fits items = place + 1 by simp [position, is], first]
    limbs_do [↓item, there, box]
end
rests_on folded
rests_on found
end Language.Kernel.Runtime
