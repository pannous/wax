/- The library's big ints (wax/kernel/magnitude.wax), proven about the forms the compiler makes of them, in the machine's words alone:
   nothing here asks the words that compute past them, for these are what those words are made of. -/
import compared
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-! ### Words on small ints -/
abbrev inWords : Program := on .words
theorem in_word_is {n : Int} : inWord n = true ↔ -2 ^ 62 ≤ n ∧ n < 2 ^ 62 := by simp [inWord]
/-- A small int needs no more bits than are said. -/
theorem word_said {n : Int} (small : inWord n = true) : ¬ leastUnsaidBits ≤ n.natAbs.log2 := by
  have := in_word_is.mp small
  intro many
  have : n.natAbs.log2 < 63 := by
    by_cases zero : n.natAbs = 0
    · rw [zero]; decide
    · exact (Nat.log2_lt zero).mpr (by omega)
  unfold leastUnsaidBits at many; omega

/-- A short word that changes nothing, computed from its body in the machine's words. -/
macro "small_does" " [" more:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (intro state; refine Calls.of_does (function := _) (by known) (by rfl) ?_; body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, $more,*]))

section
variable {a b : Int}
theorem small_sum (one : inWord a = true) (two : inWord b = true) (both : inWord (a + b) = true) : Gives inWords (key% "+ (int, int) -> int") [.int a, .int b] (.int (a + b)) := by
  small_does [one, two, both, word_said both]
theorem small_difference (one : inWord a = true) (two : inWord b = true) (both : inWord (a - b) = true) : Gives inWords (key% "- (int, int) -> int") [.int a, .int b] (.int (a - b)) := by
  small_does [one, two, both, word_said both]
theorem small_below (one : inWord a = true) (two : inWord b = true) : Gives inWords (key% "< (int, int) -> bool") [.int a, .int b] (.truth (a < b)) := by small_does [one, two]
theorem small_above (one : inWord a = true) (two : inWord b = true) : Gives inWords (key% "> (int, int) -> bool") [.int a, .int b] (.truth (a > b)) := by small_does [one, two]
theorem small_not_below (one : inWord a = true) (two : inWord b = true) : Gives inWords (key% ">= (int, int) -> bool") [.int a, .int b] (.truth (a ≥ b)) := by small_does [one, two]
theorem small_same : Gives inWords (key% "== (int, int) -> bool") [.int a, .int b] (.truth (a = b)) := by small_does []
theorem small_differ : Gives inWords (key% "!= (int, int) -> bool") [.int a, .int b] (.truth (a ≠ b)) := by small_does []
theorem small_product (one : -2 ^ 30 ≤ a ∧ a < 2 ^ 30) (two : -2 ^ 30 ≤ b ∧ b < 2 ^ 30) (both : inWord (a * b) = true) : Gives inWords (key% "* (int, int) -> int") [.int a, .int b] (.int (a * b)) := by
  have fits : ¬ (-1073741824 ≤ a → a < 1073741824 → -1073741824 ≤ b → 1073741824 ≤ b) := by omega
  small_does [fits, word_said both]
end
/-- A small int, by its bounds. -/
macro "small" : term => `(term| in_word_is.mpr (by omega))

/-! ### Division by a positive number: the quotient rounded down, the remainder never negative -/
theorem euclidean_is {r b kept at_positive at_negative : Int} (one : inWord r = true) (positive : 0 < b) (two : inWord b = true) :
    Gives inWords (key% "euclidean (int, int, int, int, int) -> int") [.int r, .int b, .int kept, .int at_positive, .int at_negative] (.int (if 0 ≤ r then kept else at_positive)) := by
  small_does [↓(small_not_below one (in_word_is.mpr (by omega) : inWord 0 = true)).calls, ↓(small_above two (in_word_is.mpr (by omega) : inWord 0 = true)).calls, positive]
  exact ⟨by omega, by omega⟩
section
variable {a b : Int}
theorem remainder_is (one : inWord a = true) (positive : 0 < b) (two : b ≤ 2 ^ 61) : Gives inWords (key% "% (int, int) -> int") [.int a, .int b] (.int (a % b)) := by
  have low := Int.tmod_lt_of_pos a positive
  have high := Int.lt_tmod_of_pos a positive
  have size := in_word_is.mp one
  have r : inWord (a.tmod b) = true := small
  have b_small : inWord b = true := small
  have is : (if 0 ≤ a.tmod b then a.tmod b else a.tmod b + b) = a % b := by
    have whole := Int.tmod_add_mul_tdiv a b
    split
    · rw [show a % b = (a.tmod b + b * a.tdiv b) % b by rw [whole], Int.add_mul_emod_self_left]; exact (Int.emod_eq_of_lt (by assumption) low).symm
    · rw [show a % b = (a.tmod b + b * a.tdiv b) % b by rw [whole], Int.add_mul_emod_self_left, ← Int.add_emod_right]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  rw [← is]
  small_does [↓small_same.calls, show ¬ b = 0 by omega, one, b_small, Int.natAbs_tmod a b ▸ word_said r, ↓(small_sum r b_small small).calls, ↓(small_difference r b_small small).calls, ↓(euclidean_is r positive b_small).calls]
theorem quotient_is (one : inWord a = true) (positive : 2 ≤ b) (two : b ≤ 2 ^ 61) : Gives inWords (key% "÷ (int, int) -> int") [.int a, .int b] (.int (a / b)) := by
  have low := Int.tmod_lt_of_pos a (show 0 < b by omega)
  have high := Int.lt_tmod_of_pos a (show 0 < b by omega)
  have size := in_word_is.mp one
  have r : inWord (a.tmod b) = true := small
  have b_small : inWord b = true := small
  have half : (a.tdiv b).natAbs ≤ 2 ^ 61 := by rw [Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_div_left (show 2 ≤ b.natAbs by omega) (by decide)) (by omega)
  have q : inWord (a.tdiv b) = true := small
  have is : (if 0 ≤ a.tmod b then a.tdiv b else a.tdiv b - 1) = a / b := by
    have whole := Int.tmod_add_mul_tdiv a b
    split
    · exact (Int.ediv_eq_iff_of_pos (by omega)).mpr ⟨by rw [Int.mul_comm]; omega, by rw [Int.mul_comm]; omega⟩ |>.symm
    · exact (Int.ediv_eq_iff_of_pos (by omega)).mpr ⟨by rw [Int.sub_mul, Int.mul_comm]; omega, by rw [Int.sub_mul, Int.mul_comm]; omega⟩ |>.symm
  have one_small : inWord 1 = true := small
  rw [← is]
  small_does [↓small_same.calls, show ¬ b = 0 by omega, one, b_small, q, Int.natAbs_tmod a b ▸ word_said r, Int.natAbs_tdiv a b ▸ word_said q, ↓(small_sum q one_small small).calls, ↓(small_difference q one_small small).calls, ↓(euclidean_is r (by omega) b_small).calls]
end

/-! ### Lists of small ints -/
section
variable {address : Nat} {items : List Value} {objects : List Object}
theorem count_words (few : items.length < 2 ^ 31) (state : State) (there : state.objects[address]? = some (.list items)) (post : Post) :
    Calls inWords (key% "# (list<int>) -> int") [.object address] state post ↔ post (.value (.int items.length)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, Int.natAbs_natCast _ ▸ word_said (n := (items.length : Int)) small]
theorem add_words (few : items.length < 2 ^ 30) (item : Value) (state : State) (there : state.objects[address]? = some (.list items)) (post : Post) :
    Calls inWords (key% "add (list<int>, int) -> ø") [.object address, item] state post ↔ post (.value .nothing) ⟨state.locals, state.globals, state.objects.set address (.list (items ++ [item])), state.world⟩ := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, leastUnsaidLength, show ¬ 1073741824 ≤ items.length by omega]
theorem position_words {index : Int} (small_index : -2 ^ 62 ≤ index ∧ index < 2 ^ 61) : Gives inWords (key% "position_of_index (int) -> int") [.int index] (.int (if index < 0 then index else index + 1)) := by
  have index_small : inWord index = true := small
  have zero_small : inWord 0 = true := small
  have one_small : inWord 1 = true := small
  small_does [↓(small_below index_small zero_small).calls]
  constructor <;> intro h
  · omega
  · refine ((small_sum index_small one_small small).calls _ _).mpr ?_
    simp [show ¬ index < 0 by omega, called]
/-- An item by its position, counted from 1. -/
theorem item_words {place : Nat} {n : Int} (is : items[place]? = some (.int n)) (few : items.length < 2 ^ 31) (said : inWord n = true) (state : State) (there : state.objects[address]? = some (.list items)) (post : Post) :
    Calls inWords (key% "# (list<int>, int) -> int") [.object address, .int (place + 1)] state post ↔ post (.value (.int n)) state := by
  have within := (List.getElem?_eq_some_iff.mp is).1
  have a : ¬ (place : Int) + 1 < 0 := by omega
  have b : ¬ (place : Int) < 0 := by omega
  have place_small : inWord (place + 1) = true := small
  have zero_small : inWord 0 = true := small
  have one_small : inWord 1 = true := small
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, there, is, a, b, word_said said,
    ↓(small_below place_small zero_small).calls, ↓(small_difference place_small one_small small).calls]
end

/-! ### A size's limbs, the lowest first -/
/-- What a list of limbs is worth. -/
def worth : List Nat → Nat
  | [] => 0
  | limb :: limbs => limb + 1000000000 * worth limbs
def digits (limbs : List Nat) : List Value := limbs.map fun (limb : Nat) => .int limb
/-- Each limb is below a billion. -/
def Bounded (limbs : List Nat) : Prop := ∀ limb ∈ limbs, limb < 1000000000
/-- No zero on top. -/
def Topped (limbs : List Nat) : Prop := ∀ limb, limbs.getLast? = some limb → limb ≠ 0
def Listed (objects : List Object) (limbs : List Nat) (address : Nat) : Prop := objects[address]? = some (.list (digits limbs))
/-- A Magnitude of wax with these limbs, in a list whose address is as `among` says. -/
def Sized (objects : List Object) (limbs : List Nat) (value : Value) (among : Nat → Prop := fun _ => True) : Prop :=
  ∃ address list, value = .object address ∧ objects[address]? = some (.record "Magnitude" [("limbs", .object list)]) ∧ Listed objects limbs list ∧ among list
/-- The Magnitude of a whole number. -/
def Whole (objects : List Object) (n : Nat) (value : Value) (among : Nat → Prop := fun _ => True) : Prop := ∃ limbs, Sized objects limbs value among ∧ worth limbs = n ∧ Bounded limbs ∧ Topped limbs

theorem worth_more (limbs more : List Nat) : worth (limbs ++ more) = worth limbs + 1000000000 ^ limbs.length * worth more := by
  induction limbs with
  | nil => simp [worth]
  | cons limb limbs ih => simp only [List.cons_append, worth, ih, List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.add_assoc]; congr 2; ac_rfl
theorem worth_below {limbs : List Nat} (bounded : Bounded limbs) : worth limbs < 1000000000 ^ limbs.length := by
  induction limbs with
  | nil => simp [worth]
  | cons limb limbs ih =>
    have here := bounded limb (by simp)
    have rest := ih fun l is => bounded l (by simp [is])
    simp only [worth, List.length_cons, Nat.pow_succ]; omega
theorem digits_count {limbs : List Nat} : (digits limbs).length = limbs.length := by simp [digits]
theorem digits_at {limbs : List Nat} {place limb : Nat} (is : limbs[place]? = some limb) : (digits limbs)[place]? = some (.int limb) := by simp [digits, is]
theorem Listed.later {objects : List Object} {limbs : List Nat} {address : Nat} (more : List Object) (h : Listed objects limbs address) : Listed (objects ++ more) limbs address := kept more h
theorem Sized.later {objects : List Object} {limbs : List Nat} {value : Value} {among : Nat → Prop} (more : List Object) (h : Sized objects limbs value among) : Sized (objects ++ more) limbs value among := by
  obtain ⟨address, list, is, there, held, at_⟩ := h; exact ⟨address, list, is, kept more there, held.later more, at_⟩
theorem Whole.later {objects : List Object} {n : Nat} {value : Value} {among : Nat → Prop} (more : List Object) (h : Whole objects n value among) : Whole (objects ++ more) n value among := by
  obtain ⟨limbs, sized, is⟩ := h; exact ⟨limbs, sized.later more, is⟩
/-- What is said of the list's address, weakened by what stands there: a list the objects have. -/
theorem Whole.among {objects : List Object} {n : Nat} {value : Value} {among other : Nat → Prop} (h : Whole objects n value among) (weaker : ∀ list, list < objects.length → among list → other list) : Whole objects n value other := by
  obtain ⟨limbs, ⟨address, list, is, there, held, at_⟩, rest⟩ := h
  exact ⟨limbs, ⟨address, list, is, there, held, weaker list (List.getElem?_eq_some_iff.mp held).1 at_⟩, rest⟩
theorem Whole.anywhere {objects : List Object} {n : Nat} {value : Value} {among : Nat → Prop} (h : Whole objects n value among) : Whole objects n value := h.among fun _ _ _ => trivial
/-- A number stands whatever is written into another list. -/
theorem Whole.beside {objects : List Object} {n out : Nat} {value : Value} {items new : List Value} {among : Nat → Prop} (h : Whole objects n value among) (there : objects[out]? = some (.list items)) (apart : ∀ list, among list → list ≠ out) :
    Whole (objects.set out (.list new)) n value among := by
  obtain ⟨limbs, ⟨address, list, is, record, held, at_⟩, rest⟩ := h
  have other : out ≠ address := by intro same; subst same; rw [there] at record; simp at record
  exact ⟨limbs, ⟨address, list, is, by rw [List.getElem?_set_ne other]; exact record, by unfold Listed; rw [List.getElem?_set_ne (apart list at_).symm]; exact held, at_⟩, rest⟩
/-- What a computation of a number leaves: the number in a new list. -/
abbrev Gets (state : State) (n : Nat) : Post := New state fun objects value => Whole objects n value (state.objects.length ≤ ·)

theorem limb_small {limb : Nat} (h : limb < 1000000000) : inWord limb = true := small
theorem billion : Gives inWords (key% "LIMB () -> int") [] (.int 1000000000) := by small_does []

/-! ### The same words where a call stands, their conditions left to arithmetic -/
section
variable {a b : Int} {state : State} {post : Post}
theorem sum_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ -2 ^ 62 ≤ a + b ∧ a + b < 2 ^ 62) : Calls inWords (key% "+ (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a + b))) state := (small_sum small small small).calls _ _
theorem difference_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ -2 ^ 62 ≤ a - b ∧ a - b < 2 ^ 62) : Calls inWords (key% "- (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a - b))) state := (small_difference small small small).calls _ _
theorem below_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) : Calls inWords (key% "< (int, int) -> bool") [.int a, .int b] state post ↔ post (.value (.truth (a < b))) state := (small_below small small).calls _ _
theorem above_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) : Calls inWords (key% "> (int, int) -> bool") [.int a, .int b] state post ↔ post (.value (.truth (a > b))) state := (small_above small small).calls _ _
theorem not_below_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) : Calls inWords (key% ">= (int, int) -> bool") [.int a, .int b] state post ↔ post (.value (.truth (a ≥ b))) state := (small_not_below small small).calls _ _
theorem product_does (h : 0 ≤ a ∧ a ≤ 1000000000 ∧ 0 ≤ b ∧ b ≤ 1000000000) : Calls inWords (key% "* (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a * b))) state := by
  have most : a * b ≤ 1000000000 * 1000000000 := Int.mul_le_mul h.2.1 h.2.2.2 h.2.2.1 (by decide)
  have least : 0 ≤ a * b := Int.mul_nonneg h.1 h.2.2.1
  exact (small_product (by omega) (by omega) small).calls _ _
theorem remainder_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ 0 < b ∧ b ≤ 2 ^ 61) : Calls inWords (key% "% (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a % b))) state := (remainder_is small h.2.2.1 h.2.2.2).calls _ _
theorem quotient_does (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ 2 ≤ b ∧ b ≤ 2 ^ 61) : Calls inWords (key% "÷ (int, int) -> int") [.int a, .int b] state post ↔ post (.value (.int (a / b))) state := (quotient_is small h.2.2.1 h.2.2.2).calls _ _
theorem position_does (h : 0 ≤ a ∧ a < 2 ^ 61) : Calls inWords (key% "position_of_index (int) -> int") [.int a] state post ↔ post (.value (.int (a + 1))) state := by
  have := position_words (index := a) (by omega)
  rw [ite_eq_right (by omega)] at this; exact this.calls _ _
/-- The limb at a position of a list, counted from 1. -/
theorem limb_does (limbs : List Nat) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 31) {address : Nat} (there : state.objects[address]? = some (.list (digits limbs))) (h : 1 ≤ a ∧ a ≤ limbs.length) :
    Calls inWords (key% "# (list<int>, int) -> int") [.object address, .int a] state post ↔ post (.value (.int (limbs.getD (a - 1).toNat 0 : Nat))) state := by
  obtain ⟨place, rfl⟩ : ∃ place : Nat, a = place + 1 := ⟨(a - 1).toNat, by omega⟩
  have within : place < limbs.length := by omega
  have here : limbs[place]? = some (limbs.getD place 0) := by simp [List.getD, List.getElem?_eq_getElem within]
  rw [show ((place : Int) + 1 - 1).toNat = place by omega]
  have limb := bounded _ (List.mem_of_getElem? here)
  exact item_words (digits_at here) (by rw [digits_count]; omega) small _ there _
theorem limbs_count (limbs : List Nat) (few : limbs.length < 2 ^ 31) {address : Nat} (there : state.objects[address]? = some (.list (digits limbs))) :
    Calls inWords (key% "# (list<int>) -> int") [.object address] state post ↔ post (.value (.int limbs.length)) state := by
  have := count_words (items := digits limbs) (by rw [digits_count]; omega) state there post
  rwa [digits_count] at this
end
/-- A counted loop's own comparison and step. -/
theorem counted_below {a b : Int} {state : State} (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62) : inWords.operate state "int.lt" [.int a, .int b] = (state, .value (.truth (a < b))) := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  simp [operates_on, Program.outgrown, State.outgrown, State.operate, outside, operation, inside, one, two]
theorem counted_sum {a b : Int} {state : State} (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62 ∧ -2 ^ 62 ≤ b ∧ b < 2 ^ 62 ∧ -2 ^ 62 ≤ a + b ∧ a + b < 2 ^ 62) : inWords.operate state "int.add" [.int a, .int b] = (state, .value (.int (a + b))) := by
  have one : inWord a = true := small
  have two : inWord b = true := small
  have both : inWord (a + b) = true := small
  simp [operates_on, Program.outgrown, State.outgrown, State.operate, outside, operation, inside, one, two, both, word_said both]
/-- An int is no missing value. -/
theorem value_held {a : Int} {state : State} (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62) : inWords.operate state "optional_value" [.int a] = (state, .value (.int a)) := by
  have one : inWord a = true := small
  simp [operates_on, Program.outgrown, State.outgrown, State.operate, outside, operation, inside, word_said one]
theorem value_goes {a : Int} {state : State} {post : Post} (h : -2 ^ 62 ≤ a ∧ a < 2 ^ 62) :
    ((inWords.operate state "optional_value" [.int a]).2 ≠ .deeper ∧ post (inWords.operate state "optional_value" [.int a]).2 (inWords.operate state "optional_value" [.int a]).1) ↔ post (.value (.int a)) state := by simp [value_held h]
/-- A computation goes from the front: a call, a read or a choice is computed up to its values, and what comes after it is left until they are known. -/
theorem there_now {α : Type} {value : α} {next : α → Prop} : There (some value) next ↔ next value := .rfl
open Lean Meta Simp in
/-- Computes these arguments of what stands and leaves the others. -/
def front (places : List Nat) : Simproc := fun written => do
  let all := written.headBeta
  if all != written then return .visit { expr := all }
  let mut result : Result := { expr := all.getAppFn }
  let mut place := 0
  let mut changed := false
  for argument in all.getAppArgs do
    if places.contains place then
      let computed ← simp argument
      if computed.expr != argument then changed := true
      result ← mkCongr result computed
    else result ← mkCongrFun result argument
    place := place + 1
  return if changed then .visit result else .done { expr := all }
simproc_decl front_call (Calls _ _ _ _ _ _) := front [2, 3]
simproc_decl front_read (There _ _) := front [1]
open Lean Meta Simp in
/-- A choice by its value; where nothing decides it, both ways. -/
simproc_decl front_choice (Chooses _ _ _) := fun all => do
  match ← front [2] all with
  | .done result =>
    let #[yes, no, value] := result.expr.getAppArgs | return .done result
    let some #[truth] := (if value.isAppOfArity ``Value.truth 1 then some #[value.appArg!] else none) | return .done result
    let both ← mkAppOptM ``chooses #[truth, yes, no]
    let some (_, ways) := (← inferType both).iff? | return .done result
    return .visit { expr := ways, proof? := ← mkPropExt both }
  | step => return step
simproc_decl front_loop (Meets _ _ _ _) := front [2]
theorem chooses_true {yes no : Prop} : Chooses yes no (.truth true) ↔ yes := by simp [Chooses]
theorem chooses_false {yes no : Prop} : Chooses yes no (.truth false) ↔ no := by simp [Chooses]
/-- A choice that arithmetic decides takes its one way. -/
theorem chooses_yes {p : Prop} [Decidable p] {yes no : Prop} (h : p) : Chooses yes no (.truth p) ↔ yes := by simp [Chooses, h]
theorem chooses_no {p : Prop} [Decidable p] {yes no : Prop} (h : ¬ p) : Chooses yes no (.truth p) ↔ no := by simp [Chooses, h]
/-- `write_objects` for conditions: a proof by computation alone would not be taken for one. -/
theorem written_objects {state : State} {key : String} {value : Value} : (state.write key value).objects = state.objects := by cases state; rfl
/-- Computes what a body does, the words on small ints with it: their bounds are arithmetic, what a list holds is known by what is given. -/
syntax "limbs_do" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| limbs_do [$more,*]) => `(tactic| simp (maxSteps := 2000000) (disch := first | omega | simp only [written_objects, $more,*]) [if_does, ↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓on_rounds, ↓on_rounds_given, ↓on_rounds_raised, ↓there, ↓chooses_true, ↓chooses_false, ↓chooses_yes, ↓chooses_no, ↓does, ↓doesAll, read_write, write_objects, write_globals, write_output, hold_done, hold_next, State.operate, outside, operation, operates_all, refuses_none, refuses_never, Bool.false_eq_true, ↓reduceIte, held_case, held_name, held_any, all_held, none_held, last, ↓front_call, ↓front_read, ↓front_choice, ↓front_loop, called_value, called_given, called_raised, -List.append_assoc, ↓sum_does, ↓difference_does, ↓below_does, ↓above_does, ↓not_below_does, ↓product_does, ↓remainder_does, ↓quotient_does, ↓position_does, ↓small_same.calls, ↓small_differ.calls, ↓billion.calls, counted_below, counted_sum, ↓value_goes, read_objects, locals_read, List.lookup, $more,*])

/-- The first items of a list, as a new one. -/
theorem taken {items : List Value} {address : Nat} {state : State} (there : state.objects[address]? = some (.list items)) {n : Nat} (few : items.length < 2 ^ 31) (within : n ≤ items.length) :
    Calls inWords (key% "take (list<int>, int) -> list<int>") [.object address, .int n] state (New state fun objects value => ∃ list, value = .object list ∧ objects[list]? = some (.list (items.take n)) ∧ state.objects.length ≤ list) := by
  have n_small : inWord n = true := small
  have one_small : inWord 1 = true := small
  have last_small : inWord (n - 1) = true := small
  have count_small : inWord items.length = true := small
  have ranged (state : State) (post : Post) : Calls inWords (key% "Range (int, int) -> Range") [.int 0, .int (n - 1)] state post ↔
      post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Range" [("from", .int 0), ("last", .int (n - 1))]] } := by
    refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does
  have ended {locals globals : List (String × Value)} {objects : List Object} {world : Host.World} {range : Nat} (here : objects[address]? = some (.list items)) (is : objects[range]? = some (.record "Range" [("from", .int 0), ("last", .int (n - 1))])) (post : Post) :
      Calls inWords (key% "slice_end (list<int>, Range) -> int") [.object address, .object range] ⟨locals, globals, objects, world⟩ post ↔ post (.value (.int n)) ⟨locals, globals, objects, world⟩ := by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    body_does [State.part, Object.fields, is, ↓count_words few, here, ↓(small_below last_small count_small).calls, ↓(small_sum last_small one_small small).calls]
    omega
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓(small_difference n_small one_small last_small).calls, ↓ranged]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  have here := kept [.record "Range" [("from", .int 0), ("last", .int (n - 1))]] there
  body_does [State.part, Object.fields, ↓ended here (objects := state.objects ++ [.record "Range" [("from", .int 0), ("last", .int (n - 1))]]) (range := state.objects.length) (by simp), ↓(small_difference n_small (b := 0) small (by simpa using n_small)).calls, operates_on, Program.operate, Program.outgrown, State.outgrown, inside, State.items, here, within, State.made]
  exact ⟨_, [.record "Range" [("from", .int 0), ("last", .int (n - 1))], .list (items.take n)], rfl, by simp, _, rfl, by simp⟩

/-- An item by its place, counted from 0. -/
theorem place_words {place : Nat} (few : place < 2 ^ 31) : Gives inWords (key% "position_of_index (int) -> int") [.int place] (.int (place + 1)) := by
  have := position_words (index := place) (by omega)
  rwa [ite_eq_right (by omega)] at this
theorem sized_made {objects : List Object} {list : Value} {locals globals : List (String × Value)} {world : Host.World} {post : Post} :
    Calls inWords (key% "Magnitude (list<int>) -> Magnitude") [list] ⟨locals, globals, objects, world⟩ post ↔
      post (.value (.object objects.length)) ⟨locals, globals, objects ++ [.record "Magnitude" [("limbs", list)]], world⟩ := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

theorem digits_taken {limbs : List Nat} {n : Nat} : (digits limbs).take n = digits (limbs.take n) := by simp [digits, List.map_take]
theorem worth_zero {limbs : List Nat} {n : Nat} (zero : limbs[n]? = some 0) : worth (limbs.take (n + 1)) = worth (limbs.take n) := by
  rw [List.take_add_one, zero, worth_more]; simp [worth]
/-- The Magnitude of a list's first limbs, made of a new list. -/
theorem sized_taken {limbs : List Nat} {address n : Nat} {now : State} {first second : Post} (there : now.objects[address]? = some (.list (digits limbs))) (few : limbs.length < 2 ^ 31) (within : n ≤ limbs.length)
    (goes : ∀ made more, Sized (now.objects ++ more) (limbs.take n) made (now.objects.length ≤ ·) → first (.value made) { now with objects := now.objects ++ more }) :
    Calls inWords (key% "take (list<int>, int) -> list<int>") [.object address, .int n] now (.onValue (fun value state => Calls inWords (key% "Magnitude (list<int>) -> Magnitude") [value] state first) second) := by
  refine (taken there (by rw [digits_count]; omega) (by rw [digits_count]; omega)).new ?_
  rintro _ more ⟨list, rfl, items, after⟩
  refine sized_made.mpr ?_
  have := goes (.object (now.objects ++ more).length) (more ++ [.record "Magnitude" [("limbs", .object list)]]) ⟨_, list, rfl, by simp, by rw [← List.append_assoc]; exact kept _ (by rw [items, digits_taken]), after⟩
  simpa using this
theorem topped_taken {limbs : List Nat} {n : Nat} (here : limbs[n]? = some limb) (some_limb : limb ≠ 0) : Topped (limbs.take (n + 1)) := by
  intro last is
  rw [List.take_add_one, here] at is
  simp at is; omega
theorem Bounded.take {limbs : List Nat} (h : Bounded limbs) (n : Nat) : Bounded (limbs.take n) := fun limb is => h limb (List.mem_of_mem_take is)
set_option maxHeartbeats 1000000 in
/-- The number of a list of limbs, without the zeros on top. -/
theorem trimmed_is {limbs : List Nat} {address : Nat} {state : State} (there : Listed state.objects limbs address) (bounded : Bounded limbs) (few : limbs.length < 2 ^ 31) :
    Calls inWords (key% "trimmed (list<int>) -> Magnitude") [.object address] state (Gets state (worth limbs)) := by
  have count := digits_count (limbs := limbs)
  have there' : state.objects[address]? = some (.list (digits limbs)) := there
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [↓limbs_count limbs few, there']
  refine Meets.loop (fun rest now => rest ≤ limbs.length ∧ now.read (variable% "count" ∈ "trimmed (list<int>) -> Magnitude") = some (.int rest) ∧ now.read (variable% "limbs" ∈ "trimmed (list<int>) -> Magnitude") = some (.object address) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ∧ worth (limbs.take rest) = worth limbs) ?_ limbs.length _ ?_
  · rintro rest now ⟨within, counted, held, globals, world, objects, same⟩
    cases rest with
    | zero =>
      limbs_do [counted, held]
      refine sized_taken (n := 0) (by rw [objects]; exact there') few (by omega) fun made more is => ?_
      body_does
      exact ⟨made, more, rfl, by simp [globals, world, objects], _, by simpa [objects] using is, same, bounded.take 0, by simp [Topped]⟩
    | succ rest =>
      have here : limbs[rest]? = some limbs[rest] := List.getElem?_eq_getElem (by omega)
      limbs_do [counted, held, ↓limb_does limbs bounded few, objects, there']
      refine ⟨fun zero => ⟨rest, by omega, by omega, rfl, globals, world, by rw [← same, worth_zero (zero ▸ here)]⟩, fun some_limb => ?_⟩
      refine sized_taken (n := rest + 1) (by rw [objects]; exact there') few (by omega) fun made more is => ?_
      body_does
      exact ⟨made, more, rfl, by simp [globals, world, objects], _, by simpa [objects] using is, same, bounded.take _, topped_taken here some_limb⟩
  · exact ⟨Nat.le_refl _, by simp [State.write, State.read, replaced, List.lookup]⟩
end Language.Kernel
