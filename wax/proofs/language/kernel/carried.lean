/- The ints of any size, added, subtracted, multiplied and divided by the words that carry them past one machine word (wax/types/numbers.wax). -/
import handles
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
/-- The ints the program keeps. -/
def Numbering (state : State) (bigs : List Int) : Prop := ∃ list places values buckets, Keeping state bigs list places values buckets
/-- What a word on ints of any size leaves: the result, every int kept before in its place, at most one more. -/
def Computed (state : State) (bigs : List Int) (n : Int) : Post := fun outcome after => ∃ value more, outcome = .value value ∧ Numbering after (bigs ++ more) ∧ (∀ m ∈ more, m = n) ∧ Stands (bigs ++ more) n value ∧
  Shares state after ∧ after.world = state.world
section
variable {state now : State} {bigs : List Int} {n a b : Int} {va vb : Value}
theorem Numbering.grown (h : Numbering state bigs) (more : state.objects <+: now.objects) (globals : now.globals = state.globals) : Numbering now bigs := by
  obtain ⟨list, places, values, buckets, keeping⟩ := h
  exact ⟨list, places, values, buckets, keeping.grown more globals⟩
theorem Numbering.holds (h : Numbering state bigs) (few : bigs.length < 2 ^ 29) (stands : Stands bigs n va) : Holds state n va := by
  obtain ⟨list, _, values, _, keeping⟩ := h
  refine stands.imp id fun ⟨place, is, there⟩ => ?_
  obtain ⟨big, here, _, signed⟩ := keeping.each place n there
  have count_is := keeping.length
  exact ⟨place, is, list, _, big, keeping.list_is, keeping.values_there, by simp; omega, by simp [here], signed.among fun _ _ _ => trivial⟩
/-- An int just computed is kept, or is its own word. -/
theorem computed {value : Value} (numbering : Numbering state bigs) (few : bigs.length < 2 ^ 29) (more : state.objects <+: now.objects) (globals : now.globals = state.globals) (world : now.world = state.world)
    {fresh : Nat} (later : state.objects.length ≤ fresh) (is : Counted now.objects n value (fresh ≤ ·)) (fits : Fits n.natAbs) (locals : List (String × Value)) :
    Calls inWords (key% "int_of (Big) -> int") [value] now fun outcome after => called outcome ≠ .deeper ∧ Computed state bigs n (called outcome) { after with locals := locals } := by
  obtain ⟨list, places, values, buckets, keeping⟩ := numbering
  obtain ⟨negative, size, signed, size_is⟩ := is
  obtain ⟨b, _, rfl, _, _⟩ := id signed
  have own := keeping.own
  have grown := keeping.grown more globals
  refine (int_of_is grown few (signed.among fun list _ late held => by have := (own _ held).1; omega) size_is (by rw [← size_is, size_of] at fits; exact fits)).then ?_
  rintro outcome after ⟨word, extra, values', buckets', rfl, keeping', few', stands, globals', world', stays, old⟩
  exact ⟨nofun, word, extra, rfl, ⟨list, places, values', buckets', keeping'.grown (List.prefix_refl _) rfl⟩, few', stands, (Shares.same globals).trans globals', world'.trans world⟩
theorem Signed.counted {objects : List Object} {value : Value} (h : Signed objects (n < 0) n.natAbs value) : Counted objects n value := ⟨_, _, h, by simp only [signed, decide_eq_true_eq]; split <;> omega⟩
set_option hygiene false in
/-- Reads both operands of a word on two ints, in its body: their signs and sizes, `xs` and `ys`, beside the new objects `m1` and `m2`. -/
macro "both_read" : tactic => `(tactic| (
  refine Calls.new (big_is ((numbering.grown (by exact List.prefix_refl _) (by rfl)).holds few one)) ?_
  rintro x m1 xs
  limbs_do []
  refine Calls.new (big_is ((numbering.grown (by exact ⟨m1, rfl⟩) (by rfl)).holds few two)) ?_
  rintro y m2 ys
  limbs_do []))
set_option hygiene false in
/-- The same from the word's call on. -/
macro "reads_both" : tactic => `(tactic| (
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do []
  both_read))
/-- The other sign on the same size. -/
theorem negated_is {value : Value} (is : Counted state.objects n value) : Calls inWords (key% "negated (Big) -> Big") [value] state (New state (Counted · (-n))) := by
  obtain ⟨s, x, ⟨a, p, rfl, record, whole⟩, rfl⟩ := is
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [State.part, Object.fields, record, ↓truth_not, ↓big_made]
  exact New.grown (by simp) (Counted.made whole (by cases s <;> simp [signed]))
theorem not_above_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) {post : Post} : Calls inWords (key% "<= (int, int) -> bool") [.int a, .int b] state post ↔ post (.value (.truth (a ≤ b))) state := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  have : Gives inWords (key% "<= (int, int) -> bool") [.int a, .int b] (.truth (a ≤ b)) := by small_does [one, two]
  exact this.calls _ _
/-- The last small int. -/
theorem last_small_does {post : Post} : Calls inWords (key% "LAST_INT () -> int") [] state post ↔ post (.value (.int 4611686018427387903)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [↓small_word_is.calls, ↓word_before]
theorem truncated_quotient_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ b ≠ 0 ∧ -2 ^ 62 ≤ a.tdiv b ∧ a.tdiv b < 2 ^ 62) {post : Post} :
    Calls inWords (key% "truncated_quotient (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a.tdiv b))) state := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  have both : inWord (a.tdiv b) = true := small
  have this : Gives inWords (key% "truncated_quotient (int, int) -> int") [.int a, .int b] (.int (a.tdiv b)) := by
    small_does [↓small_same.calls, h.2.2.2.2.1, one, two, both, Int.natAbs_tdiv a b ▸ word_said both]
  exact this.calls _ _
/-- A factor at most the last small int divided by the other makes a small product. -/
theorem product_near (near : a.natAbs ≤ ((4611686018427387903 : Int).tdiv b).natAbs) : (a * b).natAbs ≤ 4611686018427387903 := by
  rw [Int.natAbs_tdiv] at near
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ near) (Nat.div_mul_le_self ..)
variable (numbering : Numbering state bigs) (few : bigs.length < 2 ^ 29) (one : Stands bigs a va) (two : Stands bigs b vb)
include numbering few one two
theorem carried_sum_is (afits : Fits a.natAbs) (bfits : Fits b.natAbs) (fits : Fits (a + b).natAbs) : Calls inWords (key% "carried_sum (int, int) -> int") [va, vb] state (Computed state bigs (a + b)) := by
  reads_both
  refine Calls.new (added_is (n := a) (m := b) (by exact (xs.later m2).counted) (by exact ys.counted) afits bfits) ?_
  rintro sum m3 is
  limbs_do []
  refine computed numbering few ?_ (by rfl) (by rfl) ?_ (by exact is) fits _
  · exact ⟨m1 ++ m2 ++ m3, by simp⟩
  · simp
theorem carried_difference_is (afits : Fits a.natAbs) (bfits : Fits b.natAbs) (fits : Fits (a - b).natAbs) : Calls inWords (key% "carried_difference (int, int) -> int") [va, vb] state (Computed state bigs (a - b)) := by
  reads_both
  refine Calls.new (negated_is (n := b) (by exact ys.counted)) ?_
  rintro other m3 zs
  limbs_do []
  refine Calls.new (added_is (n := a) (m := -b) (by exact ((xs.later m2).later m3).counted) (by exact zs) afits (by simpa using bfits)) ?_
  rintro sum m4 is
  limbs_do []
  refine computed numbering few ?_ (by rfl) (by rfl) ?_ (by exact is) fits _
  · exact ⟨m1 ++ m2 ++ m3 ++ m4, by simp⟩
  · simp
set_option hygiene false in
/-- The product by the operands' signs and sizes, from where the machine's own was no small int. -/
macro "product_made" : tactic => `(tactic| (
  both_read
  refine Calls.new (multiplied_is (by exact (xs.later m2).counted) (by exact ys.counted) afits bfits) ?_
  rintro product m3 is
  limbs_do []
  refine (computed (now := ⟨_, state.globals, state.objects ++ m1 ++ m2 ++ m3, state.world⟩) numbering few ⟨m1 ++ m2 ++ m3, by simp⟩ rfl rfl (by simp) is fits state.locals).then ?_
  rintro outcome after ⟨_, value, more, given, rest⟩
  cases outcome <;> simp only [called, reduceCtorEq, Outcome.value.injEq] at given <;> subst given <;> limbs_do [] <;> exact ⟨_, more, rfl, by simpa using rest⟩))
theorem carried_product_is (afits : Fits a.natAbs) (bfits : Fits b.natAbs) (fits : Fits (a * b).natAbs) : Calls inWords (key% "carried_product (int, int) -> int") [va, vb] state (Computed state bigs (a * b)) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  rcases id one with ⟨a_small, rfl⟩ | ⟨_, rfl, _⟩
  · rcases id two with ⟨b_small, rfl⟩ | ⟨_, rfl, _⟩
    · have a_word := in_word_is.mp a_small
      have b_word := in_word_is.mp b_small
      by_cases zero : b = 0
      · subst zero
        limbs_do [↓small_does, a_small, b_small]
        product_made
      · have most : ((4611686018427387903 : Int).tdiv b).natAbs ≤ 4611686018427387903 := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self ..
        have near := product_near (a := a) (b := b)
        have quotient {state : State} {post : Post} := truncated_quotient_does (state := state) (post := post) (a := 4611686018427387903) (b := b) ⟨by decide, by decide, b_word.1, b_word.2, zero, by omega, by omega⟩
        generalize (4611686018427387903 : Int).tdiv b = q at most near quotient
        by_cases low : -(q.natAbs : Int) ≤ a
        · by_cases high : a ≤ (q.natAbs : Int)
          · have small_product := near (by omega)
            have word : -2 ^ 62 ≤ a * b ∧ a * b < 2 ^ 62 := by omega
            limbs_do [↓small_does, a_small, b_small, zero, ↓last_small_does, ↓quotient, ↓size_does, ↓negated_does, ↓not_above_does, low, high, ↓word_product_does, word]
            exact ⟨.int (a * b), [], rfl, by simpa using numbering.grown (List.prefix_refl _) rfl, by simp, .inl ⟨in_word_is.mpr word, rfl⟩, Shares.same rfl, rfl⟩
          · limbs_do [↓small_does, a_small, b_small, zero, ↓last_small_does, ↓quotient, ↓size_does, ↓negated_does, ↓not_above_does, low, high]
            product_made
        · limbs_do [↓small_does, a_small, b_small, zero, ↓last_small_does, ↓quotient, ↓size_does, ↓negated_does, ↓not_above_does, low]
          product_made
    · limbs_do [↓small_does, ↓past_small, a_small]
      product_made
  · limbs_do [↓past_small]
    product_made
/-- Compares both operands' signs and sizes, after `reads_both`: how the order stands to 0 is how the ints stand. -/
macro "compared_both" : tactic => `(tactic| (
  refine (order_is (n := $(Lean.mkIdent `a)) (m := $(Lean.mkIdent `b)) (by exact $(Lean.mkIdent `xs).later $(Lean.mkIdent `m2)) (by exact $(Lean.mkIdent `ys)) $(Lean.mkIdent `afits) $(Lean.mkIdent `bfits) _).mpr ?_
  obtain ⟨stand, stand_is, least, most, is⟩ : ∃ stand : Int, (if $(Lean.mkIdent `a) < $(Lean.mkIdent `b) then -1 else if $(Lean.mkIdent `a) = $(Lean.mkIdent `b) then 0 else 1) = stand ∧ -1 ≤ stand ∧ stand ≤ 1 ∧
      ((stand < 0 ↔ $(Lean.mkIdent `a) < $(Lean.mkIdent `b)) ∧ (stand ≤ 0 ↔ $(Lean.mkIdent `a) ≤ $(Lean.mkIdent `b)) ∧ (stand > 0 ↔ $(Lean.mkIdent `a) > $(Lean.mkIdent `b)) ∧ (stand ≥ 0 ↔ $(Lean.mkIdent `a) ≥ $(Lean.mkIdent `b))) :=
    ⟨_, rfl, by split <;> (try split) <;> omega⟩
  rw [stand_is]
  try (limbs_do []; refine (not_above_does (by omega)).mpr ?_)
  limbs_do [is]
  exact New.grown (by simp) rfl))
section
variable (afits : Fits a.natAbs) (bfits : Fits b.natAbs)
include afits bfits
theorem carried_below_is : Calls inWords (key% "carried_below (int, int) -> bool") [va, vb] state (New state fun _ value => value = .truth (a < b)) := by reads_both; compared_both
theorem carried_not_above_is : Calls inWords (key% "carried_not_above (int, int) -> bool") [va, vb] state (New state fun _ value => value = .truth (a ≤ b)) := by reads_both; compared_both
theorem carried_above_is : Calls inWords (key% "carried_above (int, int) -> bool") [va, vb] state (New state fun _ value => value = .truth (a > b)) := by reads_both; compared_both
theorem carried_not_below_is : Calls inWords (key% "carried_not_below (int, int) -> bool") [va, vb] state (New state fun _ value => value = .truth (a ≥ b)) := by reads_both; compared_both
end
variable (some_b : b ≠ 0) (afits : Fits (a.natAbs * 1000000000)) (bfits : Fits (b.natAbs * 1000000000 * 1000000000))
include some_b afits bfits
theorem carried_quotient_is : Calls inWords (key% "carried_quotient (int, int) -> int") [va, vb] state (Computed state bigs (a.tdiv b)) := by
  reads_both
  refine Calls.new (truncated_is (n := a) (m := b) (by exact (xs.later m2).counted) (by exact ys.counted) some_b afits bfits) ?_
  rintro _ m3 ⟨pair, quotient, rest, rfl, there, is, _⟩
  obtain ⟨_, _, ⟨_, _, rfl, _⟩, _⟩ := id is
  limbs_do []
  refine (big_there (place := 0) (by exact there) (by rfl) (by simp)).mpr ?_
  limbs_do []
  refine computed numbering few ?_ (by rfl) (by rfl) ?_ (by exact is) (afits.less (by rw [Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_self ..) (by omega))) _
  · exact ⟨m1 ++ m2 ++ m3, by simp⟩
  · simp
theorem carried_remainder_is : Calls inWords (key% "carried_remainder (int, int) -> int") [va, vb] state (Computed state bigs (a.tmod b)) := by
  reads_both
  refine Calls.new (truncated_is (n := a) (m := b) (by exact (xs.later m2).counted) (by exact ys.counted) some_b afits bfits) ?_
  rintro _ m3 ⟨pair, quotient, rest, rfl, there, _, is⟩
  obtain ⟨_, _, ⟨_, _, rfl, _⟩, _⟩ := id is
  limbs_do []
  refine (big_there (place := 1) (by exact there) (by rfl) (by simp)).mpr ?_
  limbs_do []
  refine computed numbering few ?_ (by rfl) (by rfl) ?_ (by exact is) (afits.less (by rw [Int.natAbs_tmod]; exact Nat.le_trans (Nat.mod_le ..) (by omega))) _
  · exact ⟨m1 ++ m2 ++ m3, by simp⟩
  · simp
end
rests_on carried_sum_is
rests_on carried_difference_is
rests_on carried_product_is
rests_on carried_quotient_is
rests_on carried_remainder_is
rests_on carried_below_is
rests_on carried_not_above_is
rests_on carried_above_is
rests_on carried_not_below_is
end Language.Kernel.Runtime
