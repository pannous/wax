/- Sums, differences and comparisons of the library's big sizes (wax/kernel/magnitude.wax), in the machine's words alone. -/
import limbs
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

section
variable {a b : Int} {state : State} {post : Post}
theorem most_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) : Calls inWords (key% "max (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (max a b))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  limbs_do []
  omega
/-- The limb at a place counted from 0, 0 past the last. -/
theorem limb_of (limbs : List Nat) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 31) {objects : List Object} {value : Value} (sized : Sized objects limbs value) (same : state.objects = objects) (h : 0 ≤ a ∧ a < 2 ^ 31) :
    Calls inWords (key% "limb (Magnitude, int) -> int") [value, .int a] state post ↔ post (.value (.int (limbs.getD a.toNat 0 : Nat))) state := by
  subst same
  obtain ⟨address, list, rfl, record, there, _⟩ := sized
  unfold Listed at there
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  limbs_do [State.part, Object.fields, record, there, ↓limbs_count limbs few, ↓limb_does limbs bounded few]
  refine ⟨fun less => ?_, fun past => ?_⟩
  · limbs_do [there, ↓limb_does limbs bounded few]
  · rw [List.getElem?_eq_none (by omega)]; rfl
end
/-- Computes an operation of the machine's words on numbers. -/
macro "words_compute" : tactic => `(tactic| simp_all [operates_on, Program.outgrown, State.outgrown, State.operate, outside, operation, of_word, worded, wordRows, List.lookup, Value.inside, inWord, ofWord, Int.bmod, inside, shifted])
/-- The last small int. -/
theorem last_int : Gives inWords (key% "LAST_INT () -> int") [] (.int 4611686018427387903) := by
  have bits : Gives inWords (key% "SMALL_BITS () -> int") [] (.int 62) := by small_does []
  have said : ¬ leastUnsaidBits ≤ Nat.log2 4611686018427387903 := word_said (n := 4611686018427387903) (by decide)
  have shift (state : State) : inWords.operate state "i64.shl" [.int 1, .int 62] = (state, .value (.bare 4611686018427387904)) := by words_compute
  have take (state : State) : inWords.operate state "i64.sub" [.bare 4611686018427387904, .int 1] = (state, .value (.int 4611686018427387903)) := by words_compute
  have number (state : State) : inWords.operate state "int.reinterpret_i64" [.int 4611686018427387903] = (state, .value (.int 4611686018427387903)) := by words_compute
  have word (state : State) : inWords.operate state "int.reinterpret_i64" [.bare 4611686018427387904] = (state, .value (.bare 4611686018427387904)) := by words_compute
  have shifted : Gives inWords (key% "word_shifted (int, int) -> int") [.int 1, .int 62] (.bare 4611686018427387904) := by
    intro state; refine Calls.of_does (function := _) (by rfl) (by rfl) ?_; body_does [shift, word]
  have whole : Gives inWords (key% "SMALL_WORD () -> int") [] (.bare 4611686018427387904) := by small_does [↓bits.calls, ↓shifted.calls]
  have less : Gives inWords (key% "word_difference (int, int) -> int") [.bare 4611686018427387904, .int 1] (.int 4611686018427387903) := by
    intro state; refine Calls.of_does (function := _) (by rfl) (by rfl) ?_; body_does [take, number]
  small_does [↓whole.calls, ↓less.calls]
theorem range_does {first last : Int} {state : State} {post : Post} : Calls inWords (key% "Range (int, int) -> Range") [.int first, .int last] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Range" [("from", .int first), ("last", .int last)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does
theorem set_same {objects : List Object} {place : Nat} {object : Object} (there : objects[place]? = some object) : objects.set place object = objects := by
  apply List.ext_getElem?; intro i
  by_cases same : place = i
  · subst same; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1, there]
  · rw [List.getElem?_set_ne same]
/-- A list made after so many objects. -/
def Fresh (base : Nat) (items : List Value) (objects : List Object) (value : Value) : Prop := ∃ address, value = .object address ∧ base ≤ address ∧ objects[address]? = some (.list items)
/-- A list copied. -/
theorem copied {items : List Value} {address : Nat} {state : State} (there : state.objects[address]? = some (.list items)) (few : items.length < 2 ^ 31) :
    Calls inWords (key% "copy (list<int>) -> list<int>") [.object address] state (New state (Fresh state.objects.length items)) := by
  have here := kept [.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)]] there
  have ended (state : State) (one : state.objects[address]? = some (.list items)) {range : Nat} (is : state.objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)])) (post : Post) :
      Calls inWords (key% "slice_end (list<int>, Range) -> int") [.object address, .object range] state post ↔ post (.value (.int items.length)) state := by
    refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
    limbs_do [State.part, Object.fields, is, ↓count_words few, one]
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  limbs_do [↓last_int.calls, ↓range_does]
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  have range : (state.objects ++ [.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)]])[state.objects.length]? = some (.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)]) := by simp
  body_does [State.part, Object.fields, range]
  refine (ended _ here range _).mpr ?_
  body_does [State.part, Object.fields, range, ↓(small_difference (a := items.length) (b := 0) small small small).calls, operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, here, State.made]
  exact ⟨_, [.record "Range" [("from", .int 0), ("last", .int 4611686018427387903)], .list items], rfl, by simp, _, rfl, by omega, by simp⟩
/-- A list's items, and then another's, as a new one. -/
theorem joined {first second : List Value} {one two : Nat} {state : State} (here : state.objects[one]? = some (.list first)) (there : state.objects[two]? = some (.list second)) (few : first.length + second.length < 2 ^ 30)
    (numbers : ∀ item ∈ second, ∃ n, item = .int n ∧ inWord n = true) :
    Calls inWords (key% "+ (list<int>, list<int>) -> list<int>") [.object one, .object two] state (New state (Fresh state.objects.length (first ++ second))) := by
  have walked (state : State) (post : Post) : Calls inWords (key% "walked (list<int>) -> list<int>") [.object two] state post ↔ post (.value (.object two)) state := by
    refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
    body_does
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  limbs_do []
  refine Calls.new (copied here (by omega)) ?_
  rintro _ more ⟨out, rfl, after, copy⟩
  have there' := kept more there
  change state.objects.length ≤ out at after
  change (state.objects ++ more)[out]? = _ at copy
  have within := (List.getElem?_eq_some_iff.mp copy).1
  have apart : out ≠ two := by have := (List.getElem?_eq_some_iff.mp there).1; omega
  limbs_do [↓walked, ↓count_words (items := second) (by omega), there']
  refine ⟨⟨by simp only [leastLimit]; omega, fun _ => small⟩, Meets.loop (fun rest now => ∃ done, rest + done = second.length ∧ now.read (variable% "at·" ∈ "+ (list<int>, list<int>) -> list<int>") = some (.int done) ∧
    now.read (limitOf (variable% "at·" ∈ "+ (list<int>, list<int>) -> list<int>")) = some (.int second.length) ∧ now.read (variable% "held·" ∈ "+ (list<int>, list<int>) -> list<int>") = some (.object two) ∧
    now.read (variable% "out" ∈ "+ (list<int>, list<int>) -> list<int>") = some (.object out) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = (state.objects ++ more).set out (.list (first ++ second.take done))) ?_ second.length _ ?_⟩
  · rintro rest now ⟨done, whole, at_, limit, held, out_is, globals, world, objects⟩
    simp only [limitOf, String.reduceAppend] at limit
    have grown : now.objects[out]? = some (.list (first ++ second.take done)) := by rw [objects]; exact List.getElem?_set_self within
    have other : now.objects[two]? = some (.list second) := by rw [objects, List.getElem?_set_ne apart]; exact there'
    limbs_do [at_, limit, limitOf, held, out_is]
    refine ⟨fun more => ?_, fun over => ?_⟩
    · have here : second[done]? = some second[done] := List.getElem?_eq_getElem (by omega)
      obtain ⟨n, is, small_n⟩ := numbers _ (List.getElem_mem (l := second) (n := done) (by omega))
      rw [is] at here
      limbs_do [↓item_words here (by omega) small_n, other, ↓add_words (items := first ++ second.take done) (by simp; omega), grown, limit, limitOf, held, out_is]
      exact ⟨rest - 1, by omega, done + 1, by omega, by simp, globals, world, by
        rw [objects, List.set_set, List.append_assoc, show second.take done ++ [.int n] = second.take (done + 1) by rw [List.take_add_one, here]; rfl, List.set_append_right _ _ after]⟩
    · have : done = second.length := by omega
      subst this
      rw [List.take_length] at grown objects
      rw [List.set_append_right _ _ after] at objects
      exact ⟨_, _, rfl, by rw [globals, world, objects], out, rfl, after, grown⟩
  · exact ⟨0, by simp, by simp [State.counting, State.write, replaced, limitOf, State.read, List.lookup, set_same copy]⟩
theorem worth_next (limbs : List Nat) (place : Nat) : worth (limbs.take (place + 1)) = worth (limbs.take place) + 1000000000 ^ place * limbs.getD place 0 := by
  by_cases within : place < limbs.length
  · rw [List.take_add_one, worth_more, List.length_take, Nat.min_eq_left (Nat.le_of_lt within)]; simp [List.getD, List.getElem?_eq_getElem within, worth]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt within)]

/-! ### Sums -/
theorem digits_numbers {limbs : List Nat} (bounded : Bounded limbs) : ∀ item ∈ digits limbs, ∃ n, item = .int n ∧ inWord n = true := by
  intro item is; obtain ⟨limb, there, rfl⟩ := List.mem_map.mp is; exact ⟨limb, rfl, limb_small (bounded _ there)⟩
theorem limb_below {limbs : List Nat} (bounded : Bounded limbs) (place : Nat) : limbs.getD place 0 < 1000000000 := by
  by_cases within : place < limbs.length
  · have := bounded _ (List.getElem_mem within); simpa [List.getD, List.getElem?_eq_getElem within] using this
  · simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt within)]
/-- A size a list of limbs has room for: no more than 2^28 limbs. The bound is of the limbs, for the number itself is past writing. -/
def Fits (n : Nat) : Prop := ∀ k, 1000000000 ^ k ≤ n → k < 268435456
theorem fits_few {limbs : List Nat} (topped : Topped limbs) (fits : Fits (worth limbs)) : limbs.length ≤ 268435456 := by
  rcases List.eq_nil_or_concat limbs with rfl | ⟨init, last, rfl⟩
  · simp
  · have some_limb : last ≠ 0 := topped last (by simp)
    have := fits init.length (by
      rw [List.concat_eq_append, worth_more]; simp only [worth, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left _ _))
    simp; omega
end Language.Kernel
