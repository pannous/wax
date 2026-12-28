/- What lists of limbs are worth, place by place. -/
import limbs
namespace Language.Kernel
open Language.Forms
theorem Bounded.more {limbs : List Nat} (h : Bounded limbs) {limb : Nat} (low : limb < 1000000000) : Bounded (limbs ++ [limb]) := by
  intro l is; rcases List.mem_append.mp is with is | is
  · exact h l is
  · simp at is; omega

theorem worth_next (limbs : List Nat) (place : Nat) : worth (limbs.take (place + 1)) = worth (limbs.take place) + 1000000000 ^ place * limbs.getD place 0 := by
  by_cases within : place < limbs.length
  · rw [List.take_add_one, worth_more, List.length_take, Nat.min_eq_left (Nat.le_of_lt within)]; simp [List.getD, List.getElem?_eq_getElem within, worth]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt within)]

theorem limb_below {limbs : List Nat} (bounded : Bounded limbs) (place : Nat) : limbs.getD place 0 < 1000000000 := by
  by_cases within : place < limbs.length
  · have := bounded _ (List.getElem_mem within); simpa [List.getD, List.getElem?_eq_getElem within] using this
  · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt within)]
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
end Language.Kernel
