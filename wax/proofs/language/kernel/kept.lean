/- The int of a sign and a size, a big one kept once (wax/types/big.wax), in the machine's words alone. -/
import folding
namespace Language.Kernel.Runtime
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
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [added, read]
theorem word_product_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ -2 ^ 62 ≤ a * b ∧ a * b < 2 ^ 62) : Calls inWords (key% "word_product (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a * b))) state := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  have both : inWord (a * b) = true := in_word_is.mpr h.2.2.2.2
  have low : (a * b).natAbs.log2 < leastUnsaidBits := by simpa using word_said both
  have whole : (a * b).bmod 18446744073709551616 = a * b := by have := in_word_is.mp both; rw [Int.bmod_def]; split <;> omega
  have multiplied (state : State) : inWords.operate state "i64.mul" [.int a, .int b] = (state, .value (.int (a * b))) := by word_computes [one, two, whole, both, ← Int.natAbs_mul, low]
  have read (state : State) : inWords.operate state "int.reinterpret_i64" [.int (a * b)] = (state, .value (.int (a * b))) := by word_computes [both, ← Int.natAbs_mul, low]
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [multiplied, read]
theorem word_before : Calls inWords (key% "word_difference (int, int) -> int") [.bare 4611686018427387904, .int 1] state post ↔ post (.value (.int 4611686018427387903)) state := by
  have said : ¬ leastUnsaidBits ≤ Nat.log2 4611686018427387903 := word_said (n := 4611686018427387903) (by decide)
  have take (state : State) : inWords.operate state "i64.sub" [.bare 4611686018427387904, .int 1] = (state, .value (.int 4611686018427387903)) := by words_compute
  have number (state : State) : inWords.operate state "int.reinterpret_i64" [.int 4611686018427387903] = (state, .value (.int 4611686018427387903)) := by words_compute
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [take, number]
end
theorem fits_word {n : Nat} (low : n ≤ 4611686018427387904) : Fits n := by
  intro k is
  apply Nat.lt_of_not_le; intro many
  have := Nat.pow_le_pow_right (show 0 < 1000000000 by decide) (show 3 ≤ k by omega)
  omega
/-- The sizes the program keeps from their first use on, 1 and 2^62, where it has them. -/
structure Sizes (state : State) (among : Nat → Prop) : Prop where
  one : ∀ value, state.globals.lookup (key% "ONE () -> Magnitude") = some value → Whole state.objects 1 value among
  past : ∀ value, state.globals.lookup (key% "SMALL_SIZE () -> Magnitude") = some value → Whole state.objects 4611686018427387904 value among
/-- All that is shared but these sizes is as it was. -/
def Shares (before after : State) : Prop := ∀ key, key ≠ key% "ONE () -> Magnitude" → key ≠ key% "SMALL_SIZE () -> Magnitude" → after.globals.lookup key = before.globals.lookup key
theorem Shares.same {before after : State} (same : after.globals = before.globals) : Shares before after := fun _ _ _ => by rw [same]
theorem Shares.trans {first second third : State} (one : Shares first second) (two : Shares second third) : Shares first third := fun key a b => (two key a b).trans (one key a b)
theorem Sizes.grown {state now : State} {among : Nat → Prop} (sizes : Sizes state among) (more : state.objects <+: now.objects) (globals : now.globals = state.globals) : Sizes now among := by
  obtain ⟨more, is⟩ := more
  exact ⟨fun value there => is ▸ (sizes.one value (globals ▸ there)).later more, fun value there => is ▸ (sizes.past value (globals ▸ there)).later more⟩
/-- What the first use of such a size leaves, and each later one. -/
def SizeKept (state : State) (among : Nat → Prop) (n : Nat) : Post := fun outcome after =>
  ∃ value more, outcome = .value value ∧ after.locals = state.locals ∧ after.objects = state.objects ++ more ∧ after.world = state.world ∧ Shares state after ∧ Sizes after among ∧ Whole after.objects n value among
theorem one_is {state : State} {among : Nat → Prop} (sizes : Sizes state among) (new : ∀ list, state.objects.length ≤ list → among list) : Calls inWords (key% "ONE () -> Magnitude") [] state (SizeKept state among 1) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  cases there : state.globals.lookup (key% "ONE () -> Magnitude") with
  | some value =>
    limbs_do [there]
    exact ⟨value, [], rfl, rfl, by simp, rfl, .same rfl, sizes.grown (List.prefix_refl _) rfl, sizes.one value there⟩
  | none =>
    limbs_do [there, ↓sized_in]
    have made : Whole (state.objects ++ [.list [.int 1]] ++ [.record "Magnitude" [("limbs", .object state.objects.length)]]) 1 (.object (state.objects.length + 1)) among :=
      ⟨[1], ⟨_, state.objects.length, rfl, by simp, by simp [Listed, digits], new _ (Nat.le_refl _)⟩, by simp [worth], by simp [Bounded], by simp [Topped]⟩
    refine ⟨_, _, rfl, rfl, List.append_assoc .., rfl, fun key one _ => ?_, ⟨fun value is => ?_, fun value is => ?_⟩, made⟩
    · simp [State.share, lookup_replaced, one]
    · simp only [State.share, lookup_replaced, ite_true, Option.some.injEq] at is; exact is ▸ made
    · simp only [State.share, lookup_replaced] at is; exact ((sizes.past value (by simpa using is)).later _).later _
/-- The size of the smallest int past the small ones. -/
theorem small_size_is {state : State} {among : Nat → Prop} (sizes : Sizes state among) (new : ∀ list, state.objects.length ≤ list → among list) :
    Calls inWords (key% "SMALL_SIZE () -> Magnitude") [] state (SizeKept state among 4611686018427387904) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  cases there : state.globals.lookup (key% "SMALL_SIZE () -> Magnitude") with
  | some value =>
    limbs_do [there]
    exact ⟨value, [], rfl, rfl, by simp, rfl, .same rfl, sizes.grown (List.prefix_refl _) rfl, sizes.past value there⟩
  | none =>
  limbs_do [there, ↓small_word_is.calls, ↓word_before]
  refine Calls.new (magnitude_is (n := 4611686018427387903) (by decide)) ?_
  rintro _ m1 below
  limbs_do []
  refine (one_is (among := among) (sizes.grown (by exact ⟨m1, rfl⟩) (by rfl)) (by intro list late; exact new list (by simp at late; omega))).then ?_
  rintro _ ⟨locals, globals, objects, world⟩ ⟨one, m2, rfl, locals_is, objects_is, output_is, shares, sizes, one_there⟩
  dsimp only at locals_is objects_is output_is
  subst locals_is objects_is output_is
  limbs_do []
  refine Calls.new (sum_is (x := 4611686018427387903) (y := 1) (by exact below.anywhere.later _) one_there.anywhere (fits_word (by decide)) (fits_limb (by decide))) ?_
  rintro _ m3 whole
  limbs_do []
  have whole := whole.among (other := among) fun _ _ late => new _ (by simp at late ⊢; omega)
  refine ⟨_, m1 ++ (m2 ++ m3), rfl, rfl, by simp [State.share], rfl, fun key one two => ?_, ⟨fun value is => ?_, fun value is => ?_⟩, whole⟩
  · simp [State.share, lookup_replaced, two]; exact shares key one two
  · simp only [State.share, lookup_replaced] at is; exact (sizes.one value (by simpa using is)).later m3
  · simp only [State.share, lookup_replaced, ite_true, Option.some.injEq] at is; exact is ▸ whole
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
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  cases negative <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true] at low ⊢
  all_goals limbs_do [State.part, Object.fields, record', ↓negated_does, ↓word_product_does, ↓word_sum_does]
  all_goals omega
rests_on small_int_is
rests_on small_size_is
end Language.Kernel.Runtime
