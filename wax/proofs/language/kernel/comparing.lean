/- The order of the library's big sizes, and the size of an int (wax/kernel/magnitude.wax), in the machine's words alone. -/
import addition
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
theorem worth_split (limbs : List Nat) (place : Nat) (within : place ≤ limbs.length) : worth limbs = worth (limbs.take place) + 1000000000 ^ place * worth (limbs.drop place) := by
  have := worth_more (limbs.take place) (limbs.drop place)
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left within] at this
/-- Two sizes of one length, alike above a place, stand in the order of their limbs there. -/
theorem decides {xs ys : List Nat} (xbounded : Bounded xs) {place : Nat} (xin : place < xs.length) (yin : place < ys.length) (above : xs.drop (place + 1) = ys.drop (place + 1)) (less : xs[place] < ys[place]) : worth xs < worth ys := by
  have low := worth_below (Bounded.take xbounded place)
  rw [List.length_take, Nat.min_eq_left (by omega)] at low
  have gap := Nat.mul_le_mul_left (1000000000 ^ place) (show xs[place] + 1 ≤ ys[place] from less)
  rw [worth_split xs (place + 1) xin, worth_split ys (place + 1) yin, worth_next, worth_next, above, Nat.mul_add] at *
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem xin, List.getElem?_eq_getElem yin, Option.getD_some]
  omega
/-- The int that says how two numbers stand: -1, 0 or 1. -/
def standing (x y : Nat) : Int := if x < y then -1 else if x = y then 0 else 1
/-- A limb of a list that stands. -/
theorem limb_there {limbs : List Nat} (bounded : Bounded limbs) (few : limbs.length < 2 ^ 31) {objects : List Object} {address : Nat} (there : objects[address]? = some (.list (digits limbs))) {place : Nat} (within : place < limbs.length)
    {state : State} (same : state.objects = objects) {post : Post} : Calls inWords (key% "# (list<int>, int) -> int") [.object address, .int (place + 1)] state post ↔ post (.value (.int limbs[place])) state := by
  subst same
  rw [limb_does limbs bounded few there (by omega)]
  simp [List.getElem?_eq_getElem within]
/-- What stands before each round of a comparison: the limbs from a place on are the same. -/
def Alike (xs ys : List Nat) (a b : Nat) (state : State) (rest : Nat) (now : State) : Prop :=
  rest ≤ xs.length ∧ xs.drop rest = ys.drop rest ∧ now.read (variable% "i" ∈ "compared (Magnitude, Magnitude) -> int") = some (.int (rest - 1)) ∧
      now.read (variable% "a" ∈ "compared (Magnitude, Magnitude) -> int") = some (.object a) ∧ now.read (variable% "b" ∈ "compared (Magnitude, Magnitude) -> int") = some (.object b) ∧
      now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects
set_option maxHeartbeats 1000000 in
/-- How two sizes stand. -/
theorem sizes_compared {x y : Nat} {one two : Value} {state : State} (first : Whole state.objects x one) (second : Whole state.objects y two) (xfits : Fits x) (yfits : Fits y) (post : Post) :
    Calls inWords (key% "compared (Magnitude, Magnitude) -> int") [one, two] state post ↔ post (.value (.int (standing x y))) state := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  have xfew := fits_few xtopped xfits
  have yfew := fits_few ytopped yfits
  have xshort : xs.length < 2 ^ 31 := by omega
  have yshort : ys.length < 2 ^ 31 := by omega
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  unfold Listed at ahere bhere
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [State.part, Object.fields, arecord, brecord, ahere, bhere, ↓limbs_count xs xshort, ↓limbs_count ys yshort]
  have shorter : xs.length < ys.length → standing (worth xs) (worth ys) = -1 := fun less => by
    have : ¬ worth ys ≤ worth xs := fun more => by have := longer ytopped xbounded more; omega
    unfold standing; rw [ite_eq_left (by omega)]
  have shorter' : ys.length < xs.length → standing (worth xs) (worth ys) = 1 := fun less => by
    have : ¬ worth xs ≤ worth ys := fun more => by have := longer xtopped ybounded more; omega
    unfold standing; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun differ => ⟨fun less => (shorter less).symm, fun more => (shorter' (by omega)).symm⟩, fun same => ?_⟩
  have same : xs.length = ys.length := by omega
  generalize ends_is : (Post.onValue _ _ : Post) = ends
  refine Meets.loop (fun rest now => Alike xs ys a b state rest now) ?_ xs.length _ ?_
  · rintro rest now ⟨within, above, i_is, a_is, b_is, globals, world, objects⟩
    cases rest with
    | zero =>
      limbs_do [i_is]
      subst ends_is
      simp only [List.drop_zero] at above
      rw [above]; exact ⟨nofun, by simp [standing, last, called_value], by rw [globals, world, objects]⟩
    | succ place =>
      have xin : place < xs.length := by omega
      have yin : place < ys.length := by omega
      rw [show ((place + 1 : Nat) : Int) - 1 = place by omega] at i_is
      have u := xbounded _ (List.getElem_mem xin)
      have v := ybounded _ (List.getElem_mem yin)
      limbs_do [i_is, a_is, b_is, objects, arecord, brecord, ahere, bhere, State.part, Object.fields, ↓limb_there xbounded xshort ahere xin, ↓limb_there ybounded yshort bhere yin]
      have out (sign : Int) (is : sign = standing (worth xs) (worth ys)) : ends (.given (.int sign)) now := by
        subst ends_is; exact ⟨nofun, by rw [is]; rfl, by rw [globals, world, objects]⟩
      refine ⟨fun differ => ⟨fun less => ?_, fun more => ?_⟩, fun alike => ?_⟩
      · have := decides xbounded xin yin above less
        exact out _ (by unfold standing; rw [ite_eq_left this])
      · have := decides ybounded yin xin above.symm (show ys[place] < xs[place] by omega)
        exact out _ (by unfold standing; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      · exact ⟨place, by omega, by omega, by rw [List.drop_eq_getElem_cons xin, List.drop_eq_getElem_cons yin, above, show xs[place] = ys[place] by omega], by reads, by reads [a_is], by reads [b_is], globals, world, objects⟩
  · exact ⟨Nat.le_refl _, by simp [same], by reads, by reads, by reads, rfl, rfl, rfl⟩
rests_on sizes_compared
end Language.Kernel.Runtime
