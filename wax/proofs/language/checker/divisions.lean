/- The library's long division of two big sizes. -/
import powers
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ### What the division counts -/

/-- The top two limbs over the divisor's top limb guess the quotient's limb never too low. -/
theorem guess_enough {rest divisor quotient top place : Nat} (goes : quotient * divisor ≤ rest) (tops : top * place ≤ divisor) (some_top : 0 < top) (some_place : 0 < place) : quotient ≤ rest / place / top := by
  rw [Nat.le_div_iff_mul_le some_top, Nat.le_div_iff_mul_le some_place, Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ tops) goes
/-- One more limb of the number divided: the rest with it and the quotient's next limb. -/
theorem limb_divided {number divisor limb : Nat} (some_divisor : 0 < divisor) (low : limb < 1000000000) :
    (limb + 1000000000 * number) / divisor = 1000000000 * (number / divisor) + (limb + 1000000000 * (number % divisor)) / divisor ∧ (limb + 1000000000 * number) % divisor = (limb + 1000000000 * (number % divisor)) % divisor ∧
      (limb + 1000000000 * (number % divisor)) / divisor < 1000000000 := by
  have parts := Nat.div_add_mod number divisor
  have is : limb + 1000000000 * number = limb + 1000000000 * (number % divisor) + divisor * (1000000000 * (number / divisor)) := by
    conv => lhs; rw [← parts]
    rw [Nat.mul_add]; have : 1000000000 * (divisor * (number / divisor)) = divisor * (1000000000 * (number / divisor)) := by ac_rfl
    omega
  refine ⟨by rw [is, Nat.add_mul_div_left _ _ some_divisor]; omega, by rw [is, Nat.add_mul_mod_self_left], ?_⟩
  have := Nat.mod_lt number some_divisor
  rw [Nat.div_lt_iff_lt_mul some_divisor]
  have := Nat.mul_le_mul_left 1000000000 (show number % divisor + 1 ≤ divisor by omega)
  omega

/-! ### A size made of an int -/

theorem size_of (n : Nat) : Gives exported (key% "abs (int) -> int") [.int n] (.int n) := by word_does [↓(below _ _).calls]; omega

macro "measuring% " name:str : term => `(variable% $name ∈ "magnitude (int) -> Magnitude")
/-- The limbs made of an int so far, and what is left of it. -/
def Measuring (n : Nat) (base : State) (rest : Nat) (now : State) : Prop :=
  ∃ low : List Nat, worth low + 1000000000 ^ low.length * rest = n ∧ Bounded low ∧ (rest = 0 → Topped low) ∧ now.read (measuring% "limbs") = some (.object base.objects.length) ∧ now.read (measuring% "rest") = some (.int rest) ∧
    now.globals = base.globals ∧ now.world = base.world ∧ now.objects = base.objects ++ [.list (digits low)]
/-- The objects of a size with these limbs. -/
def sized_objects (limbs : List Nat) (n : Nat) : List Object := [.list (digits limbs), .record "Magnitude" [("limbs", .object n)]]
theorem ints_added {address : Nat} {items : List Value} {value : Value} {post : Post} (state : State) (there : state.objects[address]? = some (.list items)) (h : post (.value .nothing) { state with objects := state.objects.set address (.list (items ++ [value])) }) :
    Calls exported (key% "add (list<int>, int) -> ø") [.object address, value] state post := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [State.items, there]
  exact h
/-- What `magnitude` makes of a number. -/
theorem magnitude_exact (n : Nat) (state : State) : Calls exported (key% "magnitude (int) -> Magnitude") [.int n] state (fun outcome after => ∃ limbs, worth limbs = n ∧ Bounded limbs ∧ Topped limbs ∧ outcome = .value (.object (state.objects.length + 1)) ∧
    after = { state with objects := state.objects ++ sized_objects limbs state.objects.length }) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  straight []
  refine Meets.loop (Measuring n state) ?_ n _ ⟨[], by simp [worth], by simp [Bounded], by simp [Topped], by reads, by reads, rfl, rfl, rfl⟩
  rintro rest ⟨locals, _, _, _⟩ ⟨low, same, bounded, topped, limbs_is, rest_is, rfl, rfl, rfl⟩
  have limbs_still (objects : List Object) : (State.mk locals state.globals objects state.world).read (measuring% "limbs") = some (.object state.objects.length) := limbs_is
  have rest_still (objects : List Object) : (State.mk locals state.globals objects state.world).read (measuring% "rest") = some (.int rest) := rest_is
  have parted := parted_is rest 1000000000 (by decide)
  turning [limbs_is, rest_is, ↓(unlike_ints _ _).calls]
  refine ⟨fun more => ?_, fun none => ?_⟩
  · turning [↓a_billion.calls]
    rw [show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
    refine (parted.1.calls _ _).mpr ?_
    turning [read_made, write_made, locals_read, limbs_is, rest_is, ↓(below _ _).calls]
    rw [show ((rest : Int) % 1000000000) = ((rest % 1000000000 : Nat) : Int) by simp]
    refine ⟨fun low => by omega, ((size_of _).calls _ _).mpr ?_⟩
    turning [read_made, write_made, locals_read, limbs_is, rest_is]
    refine ints_added (State.mk _ _ _ _) (by simp : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low))) ?_
    turning [read_made, write_made, locals_read, State.listed, limbs_still, rest_still, ↓(subtracted _ _).calls, ↓a_billion.calls]
    rw [show (rest : Int) - rest % 1000000000 = ((rest - rest % 1000000000 : Nat) : Int) by omega, show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
    refine ((parted_is (rest - rest % 1000000000) 1000000000 (by decide)).2.calls _ _).mpr ?_
    turning [read_made, write_made, locals_read]
    have parts := Nat.div_add_mod rest 1000000000
    have fewer : (rest - rest % 1000000000) / 1000000000 = rest / 1000000000 := by omega
    refine ⟨rest / 1000000000, by omega, low ++ [rest % 1000000000], ?_, Bounded.more bounded (by omega), fun none limb is => ?_, by carried limbs_is, ?_, rfl, rfl, by simp [digits, State.write]⟩
    · rw [worth_more, List.length_append, List.length_singleton, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
      simp only [worth, Nat.mul_zero, Nat.add_zero]
      rw [Nat.add_comm (rest % _), parts, same]
    · simp at is; omega
    · simp [State.read, State.write, lookup_replaced]; omega
  · obtain rfl : rest = 0 := by omega
    turning [limbs_is]
    refine (magnitude_makes _ _ _).mpr ?_
    turning []
    exact ⟨low, by simpa using same, bounded, topped rfl, by simp [sized_objects]⟩
theorem magnitude_counted (n : Nat) (state : State) : Calls exported (key% "magnitude (int) -> Magnitude") [.int n] state (Sizes state n) := by
  refine (magnitude_exact n state).imp id fun ⟨function, after, outcome, known, long, ends, shallow, limbs, same, bounded, topped, is, stands⟩ => ⟨function, after, outcome, known, long, ends, shallow, ?_⟩
  rw [is, stands]
  exact ⟨_, rfl, fun before long => ⟨limbs, ⟨_, state.objects.length, rfl, by simp [sized_objects, ← long], by simp [sized_objects, Listed, ← long], trivial⟩, same, bounded, topped⟩⟩
/-! ### Sizes that stand while one list grows -/

/-- A size that stands whatever the changing list holds. -/
def Firm (changing : Nat) (objects : List Object) (n : Nat) (value : Value) : Prop := ∀ items : List Value, Whole (objects.set changing (.list items)) n value
theorem Firm.later {changing : Nat} {objects : List Object} {n : Nat} {value : Value} (more : List Object) (low : changing < objects.length) (h : Firm changing objects n value) : Firm changing (objects ++ more) n value := fun items => by
  rw [List.set_append_left _ _ low]; exact (h items).later more
theorem Firm.changed {changing : Nat} {objects : List Object} {n : Nat} {value : Value} (items : List Value) (h : Firm changing objects n value) : Firm changing (objects.set changing (.list items)) n value := fun again => by
  rw [List.set_set]; exact h again
theorem Firm.whole {changing : Nat} {objects : List Object} {n : Nat} {value : Value} {items : List Value} (h : Firm changing objects n value) (there : objects[changing]? = some (.list items)) : Whole objects n value := by
  obtain ⟨low, is⟩ := List.getElem?_eq_some_iff.mp there
  have := h items
  rwa [← is, List.set_getElem_self] at this
/-- What was there before the changing list stands whatever it holds. -/
theorem Whole.firm {objects : List Object} {n : Nat} {value : Value} (more : List Object) (changing : Nat) (past : objects.length ≤ changing) (h : Whole objects n value) : Firm changing (objects ++ more) n value := fun items => by
  rw [List.set_append_right _ _ past]; exact h.later _
/-- What is made past the changing list stands whatever it holds. -/
theorem firm_made {objects more : List Object} {n changing : Nat} {value : Value} (low : changing < objects.length) (h : ∀ before : List Object, before.length = objects.length → Whole (before ++ more) n value) : Firm changing (objects ++ more) n value := fun items => by
  rw [List.set_append_left _ _ low]; exact h _ (by simp)

theorem lesser (a b : Int) : Gives exported (key% "min (int, int) -> int") [.int a, .int b] (.int (min a b)) := by word_does [↓(below _ _).calls]; omega
theorem division_makes (quotient rest : Value) (state : State) (post : Post) : Calls exported (key% "Division (Magnitude, Magnitude) -> Division") [quotient, rest] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Division" [("quotient", quotient), ("rest", rest)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- The top limb of a size that is not 0. -/
theorem top_limb {limbs : List Nat} {address : Nat} (state : State) (there : state.objects[address]? = some (.list (digits limbs))) (some_limb : 0 < limbs.length) (post : Post) :
    Calls exported (key% "last (list<int>) -> int") [.object address] state post ↔ post (.value (.int (limbs.getD (limbs.length - 1) 0 : Nat))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  have counts := fun locals post => int_list_count (State.mk locals state.globals state.objects state.world) there post
  have reads := fun locals post => limb_read (State.mk locals state.globals state.objects state.world) there (place := limbs.length - 1) (by omega) post
  rw [show ((limbs.length - 1 : Nat) : Int) + 1 = limbs.length by omega] at reads
  straight [↓counts, digits_count]
  refine (reads _ _).mpr ?_
  straight []
  simp [List.getElem?_eq_getElem (show limbs.length - 1 < limbs.length by omega)]
rests_on lesser
rests_on division_makes
rests_on top_limb
rests_on limb_divided
rests_on magnitude_counted
end Language.Kernel
