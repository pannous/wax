/- The int of a sign and a size, a big one kept once (wax/types/big.wax), in the machine's words alone. -/
import folding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
section
variable {a b : Int} {state : State} {post : Post}
/-- A sum of small ints that is small, by the machine's own row. -/
theorem word_sum_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ -2 ^ 62 ≤ a + b ∧ a + b < 2 ^ 62) : Calls inWords (key% "word_sum (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a + b))) state := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  have both : inWord (a + b) = true := small
  have low : (a + b).natAbs.log2 < leastUnsaidBits := by simpa using word_said both
  have whole : (a + b).bmod 18446744073709551616 = a + b := by have := in_word_is.mp both; rw [Int.bmod_def]; split <;> omega
  have added (state : State) : inWords.operate state "i64.add" [.int a, .int b] = (state, .value (.int (a + b))) := by word_computes [one, two, whole, both, low]
  have read (state : State) : inWords.operate state "int.reinterpret_i64" [.int (a + b)] = (state, .value (.int (a + b))) := by word_computes [both, low]
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does [added, read]
theorem word_product_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ -2 ^ 62 ≤ a * b ∧ a * b < 2 ^ 62) : Calls inWords (key% "word_product (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a * b))) state := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  have both : inWord (a * b) = true := in_word_is.mpr h.2.2.2.2
  have low : (a * b).natAbs.log2 < leastUnsaidBits := by simpa using word_said both
  have whole : (a * b).bmod 18446744073709551616 = a * b := by have := in_word_is.mp both; rw [Int.bmod_def]; split <;> omega
  have multiplied (state : State) : inWords.operate state "i64.mul" [.int a, .int b] = (state, .value (.int (a * b))) := by word_computes [one, two, whole, both, ← Int.natAbs_mul, low]
  have read (state : State) : inWords.operate state "int.reinterpret_i64" [.int (a * b)] = (state, .value (.int (a * b))) := by word_computes [both, ← Int.natAbs_mul, low]
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does [multiplied, read]
theorem word_before : Calls inWords (key% "word_difference (int, int) -> int") [.bare 4611686018427387904, .int 1] state post ↔ post (.value (.int 4611686018427387903)) state := by
  have said : ¬ leastUnsaidBits ≤ Nat.log2 4611686018427387903 := word_said (n := 4611686018427387903) (by decide)
  have take (state : State) : inWords.operate state "i64.sub" [.bare 4611686018427387904, .int 1] = (state, .value (.int 4611686018427387903)) := by words_compute
  have number (state : State) : inWords.operate state "int.reinterpret_i64" [.int 4611686018427387903] = (state, .value (.int 4611686018427387903)) := by words_compute
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does [take, number]
end
theorem fits_word {n : Nat} (low : n ≤ 4611686018427387904) : Fits n := by
  intro k is
  apply Nat.lt_of_not_le; intro many
  have := Nat.pow_le_pow_right (show 0 < 1000000000 by decide) (show 3 ≤ k by omega)
  omega
theorem one_is {state : State} : Calls inWords (key% "ONE () -> Magnitude") [] state (Gets state 1) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  limbs_do [↓sized_in]
  refine New.grown (by simp) ⟨[1], ⟨_, state.objects.length, rfl, by simp, ?_, Nat.le_refl _⟩, by simp [worth], by simp [Bounded], by simp [Topped]⟩
  simp [Listed, digits]
/-- The size of the smallest int past the small ones. -/
theorem small_size_is {state : State} : Calls inWords (key% "SMALL_SIZE () -> Magnitude") [] state (Gets state 4611686018427387904) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  limbs_do [↓small_word_is.calls, ↓word_before]
  refine Calls.new (magnitude_is (n := 4611686018427387903) (by decide)) ?_
  rintro _ m1 below
  limbs_do []
  refine Calls.new one_is ?_
  rintro _ m2 one
  limbs_do []
  refine Calls.new (sum_is (x := 4611686018427387903) (y := 1) (by exact below.anywhere.later _) one.anywhere (fits_word (by decide)) (fits_limb (by decide))) ?_
  rintro _ m3 whole
  refine ⟨nofun, New.grown (by simp) (whole.among fun _ _ late => ?_)⟩
  simp at late ⊢; omega
/-- What the limbs from the top down are worth so far, with a sign. -/
theorem worth_drop (limbs : List Nat) (place : Nat) : worth (limbs.drop place) ≤ worth limbs := by
  induction limbs generalizing place with
  | nil => simp
  | cons limb limbs ih => cases place with
    | zero => simp
    | succ place => simp only [List.drop_succ_cons, worth]; have := ih place; omega
def fromTop (negative : Bool) (limbs : List Nat) (done : Nat) : Int := signed negative (worth (limbs.drop (limbs.length - done)))
/-- The int of a sign and a size that is small, from its limbs. -/
theorem small_int_is {negative : Bool} {limbs : List Nat} {b m turned : Nat} {state : State} (record : state.objects[b]? = some (.record "Big" [("negative", .truth negative), ("magnitude", .object m)]))
    (there : state.objects[turned]? = some (.list (digits limbs.reverse))) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 30) (low : inWord (signed negative (worth limbs)) = true) (post : Post) :
    Calls inWords (key% "fold (list<int>, int, (int, int) -> int) -> int") [.object turned, .int 0, .function (key% "λ (fn λ<Big>, int, int) -> int") [(variable% "b" ∈ "int_of (Big) -> int", .object b)]] state post ↔ post (.value (.int (signed negative (worth limbs)))) state := by
  have start : fromTop negative limbs 0 = 0 := by cases negative <;> simp [fromTop, signed, worth]
  have full : fromTop negative limbs limbs.length = signed negative (worth limbs) := by simp [fromTop]
  have length : (limbs.reverse.map fun limb : Nat => (limb : Int)).length = limbs.length := by simp
  have numbers_are : numbers (limbs.reverse.map fun limb : Nat => (limb : Int)) = digits limbs.reverse := by simp [numbers, digits]
  have := folded (fromTop negative limbs) (numbers_are ▸ there) (by omega) (fun item is => by
      obtain ⟨limb, held, rfl⟩ := List.mem_map.mp is
      exact limb_small (bounded _ (List.mem_reverse.mp held))) (fun done within now post same => ?_) post
    (key := key% "λ (fn λ<Big>, int, int) -> int") (held := [(variable% "b" ∈ "int_of (Big) -> int", .object b)])
  · rw [start, length, full] at this; exact this
  rw [length] at within
  obtain ⟨place, place_is⟩ : ∃ place, limbs.length - (done + 1) = place := ⟨_, rfl⟩
  have inside : place < limbs.length := by omega
  have item_is : (limbs.reverse.map fun limb : Nat => (limb : Int))[done] = limbs[place] := by simp [show limbs.length - 1 - done = place by omega]
  have step : worth (limbs.drop place) = limbs[place] + 1000000000 * worth (limbs.drop (place + 1)) := by rw [List.drop_eq_getElem_cons inside]; rfl
  have most := worth_drop limbs place
  have limb_low := bounded _ (List.getElem_mem inside)
  rw [item_is]
  simp only [fromTop, place_is, show limbs.length - done = place + 1 by omega, step] at most ⊢
  generalize limbs[place] = limb at *
  generalize worth (limbs.drop (place + 1)) = high at *
  generalize worth limbs = whole at *
  have low := in_word_is.mp low
  have record' : now.objects[b]? = _ := same ▸ record
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  cases negative <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true] at low ⊢
  all_goals limbs_do [State.part, Object.fields, record', ↓negated_does, ↓word_product_does, ↓word_sum_does]
  all_goals omega
rests_on small_int_is
rests_on small_size_is
end Language.Kernel
