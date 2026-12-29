/- The ints past the small ones, each kept once (wax/types/big.wax): what a kept int's word stands for, in the machine's words alone. -/
import bigs
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
/-- Computes an operation on words, the numbers in them left as they are. -/
macro "word_computes" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [operates_on, Program.outgrown, State.outgrown, State.operate, outside, operation, of_word, worded, wordRows, List.lookup, Value.inside, ofWord, inside, shifted, $more,*])
/-- The word 2^62, one past the small ints: `SMALL_WORD` of wax. -/
theorem small_word_is : Gives inWords (key% "SMALL_WORD () -> int") [] (.bare 4611686018427387904) := by
  have bits : Gives inWords (key% "SMALL_BITS () -> int") [] (.int 62) := by small_does []
  have shift (state : State) : inWords.operate state "i64.shl" [.int 1, .int 62] = (state, .value (.bare 4611686018427387904)) := by words_compute
  have word (state : State) : inWords.operate state "int.reinterpret_i64" [.bare 4611686018427387904] = (state, .value (.bare 4611686018427387904)) := by words_compute
  have shifted : Gives inWords (key% "word_shifted (int, int) -> int") [.int 1, .int 62] (.bare 4611686018427387904) := by
    intro state; refine Calls.of_does (function := _) (by known) (by rfl) ?_; body_does [shift, word]
  small_does [↓bits.calls, ↓shifted.calls]
section
variable {state : State} {post : Post}
theorem small_does {x : Int} : Calls inWords (key% "small (int) -> bool") [.int x] state post ↔ post (.value (.truth (inWord x))) state := by
  have prim (state : State) : inWords.operate state "int.small" [.int x] = (state, .value (.truth (inWord x))) := by word_computes []
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [prim]
theorem past_small {word : Int} : Calls inWords (key% "small (int) -> bool") [.bare word] state post ↔ post (.value (.truth false)) state := by
  have prim (state : State) : inWords.operate state "int.small" [.bare word] = (state, .value (.truth false)) := by word_computes []
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [prim]
theorem place_does {place : Nat} (few : place < 2 ^ 61) : Calls inWords (key% "word_difference (int, int) -> int") [.bare (4611686018427387904 + place), .bare 4611686018427387904] state post ↔ post (.value (.int place)) state := by
  have small_place : inWord place = true := small
  have said : place.log2 < leastUnsaidBits := by simpa using word_said small_place
  have less : (4611686018427387904 + (place : Int) - 4611686018427387904).bmod 18446744073709551616 = place := by rw [Int.bmod_def]; split <;> omega
  have take (state : State) : inWords.operate state "i64.sub" [.bare (4611686018427387904 + place), .bare 4611686018427387904] = (state, .value (.int place)) := by word_computes [less, small_place, said]
  have word (state : State) : inWords.operate state "int.reinterpret_i64" [.int place] = (state, .value (.int place)) := by word_computes [small_place, said]
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [take, word]
theorem bare_sum {start more sum : Int} (small_more : inWord more = true) (is : (start + more).bmod 18446744073709551616 = sum) (big : inWord sum = false) (state : State) :
    inWords.operate state "i64.add" [.bare start, .int more] = (state, .value (.bare sum)) := by word_computes [is, big, small_more]
theorem kept_added {place : Nat} (few : place < 2 ^ 61) : (state : State) → inWords.operate state "i64.add" [.bare 4611686018427387904, .int place] = (state, .value (.bare (4611686018427387904 + place))) := by
  refine bare_sum (small : inWord place = true) ?_ ?_
  · rw [Int.bmod_def]; split <;> omega
  · exact Bool.eq_false_iff.mpr fun is => by have := (in_word_is.mp is).2; omega
theorem kept_read {place : Nat} (state : State) : inWords.operate state "int.reinterpret_i64" [.bare (4611686018427387904 + place)] = (state, .value (.bare (4611686018427387904 + place))) := by
  have big : inWord (4611686018427387904 + (place : Int)) = false := Bool.eq_false_iff.mpr fun is => by have := (in_word_is.mp is).2; omega
  word_computes [big]
theorem kept_word {place : Nat} (few : place < 2 ^ 61) : Calls inWords (key% "word_sum (int, int) -> int") [.bare 4611686018427387904, .int place] state post ↔ post (.value (.bare (4611686018427387904 + place))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [kept_added few, kept_read]
/-- A Big by its position, counted from 1. -/
theorem big_there {items : List Value} {address place big : Nat} (there : state.objects[address]? = some (.list items)) (is : items[place]? = some (.object big)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "# (list<Big>, int) -> Big") [.object address, .int (place + 1)] state post ↔ post (.value (.object big)) state := by
  have within := (List.getElem?_eq_some_iff.mp is).1
  have a : ¬ (place : Int) + 1 < 0 := by omega
  have b : ¬ (place : Int) < 0 := by omega
  have place_small : inWord (place + 1) = true := small
  have zero_small : inWord 0 = true := small
  have one_small : inWord 1 = true := small
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, is, a, b,
    ↓(small_below place_small zero_small).calls, ↓(small_difference place_small one_small small).calls]
end
/-- The big int at a place among those kept is this int. -/
def Kept (state : State) (place : Nat) (n : Int) : Prop :=
  ∃ list items big, state.globals.lookup (shared% "kept_bigs") = some (.object list) ∧ state.objects[list]? = some (.list items) ∧ items.length < 2 ^ 31 ∧ items[place]? = some (.object big) ∧ Signed state.objects (n < 0) n.natAbs (.object big)
/-- What an int is held as: its own word where it is small, else 2^62 and its place among those kept. -/
def Holds (state : State) (n : Int) (value : Value) : Prop := (inWord n = true ∧ value = .int n) ∨ ∃ place : Nat, value = .bare (4611686018427387904 + place) ∧ Kept state place n
/-- An int's sign and size. -/
theorem big_is {n : Int} {value : Value} {state : State} (held : Holds state n value) : Calls inWords (key% "big (int) -> Big") [value] state (New state fun objects => Signed objects (n < 0) n.natAbs) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  rcases held with ⟨is, rfl⟩ | ⟨place, rfl, list, items, big, kept_is, there, few, here, signed⟩
  · have word := in_word_is.mp is
    limbs_do [↓small_does, is]
    refine Calls.new (magnitude_is (n := n) word) ?_
    rintro _ more whole
    limbs_do [↓big_made]
    refine New.grown (by simp) ⟨_, _, rfl, ?_, whole.anywhere.later _⟩
    simp
  · have within := (List.getElem?_eq_some_iff.mp here).1
    limbs_do [↓past_small, ↓small_word_is.calls, kept_is, ↓place_does (place := place) (by omega)]
    refine (big_there (by exact there) here few).mpr ⟨nofun, ?_⟩
    exact New.same (state := state) (holds := fun objects => Signed objects (n < 0) n.natAbs) signed
rests_on big_is
end Language.Kernel.Runtime
