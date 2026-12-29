/- The library's big ints (wax/types/big.wax): a sign and a size, added, multiplied, divided and compared, in the machine's words alone. -/
import quotient
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
/-- A Big of wax: a sign and a size, its limbs in a list whose address is as `among` says. A zero may have either sign. -/
def Signed (objects : List Object) (negative : Bool) (size : Nat) (value : Value) (among : Nat → Prop := fun _ => True) : Prop :=
  ∃ address magnitude, value = .object address ∧ objects[address]? = some (.record "Big" [("negative", .truth negative), ("magnitude", magnitude)]) ∧ Whole objects size magnitude among
/-- The int of a sign and a size. -/
def signed (negative : Bool) (size : Nat) : Int := if negative then -size else size
/-- A Big that is this int. -/
def Counted (objects : List Object) (n : Int) (value : Value) (among : Nat → Prop := fun _ => True) : Prop := ∃ negative size, Signed objects negative size value among ∧ signed negative size = n
theorem big_made {negative magnitude : Value} {state : State} {post : Post} : Calls inWords (key% "Big (bool, Magnitude) -> Big") [negative, magnitude] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Big" [("negative", negative), ("magnitude", magnitude)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
section
variable {a b : Bool} {state : State} {post : Post}
theorem truth_not : Calls inWords (key% "not (bool) -> bool") [.truth a] state post ↔ post (.value (.truth !a)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  cases a <;> body_does
theorem truths_same : Calls inWords (key% "== (bool, bool) -> bool") [.truth a, .truth b] state post ↔ post (.value (.truth (a = b))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  cases a <;> cases b <;> body_does [↓truth_not]
theorem truths_differ : Calls inWords (key% "!= (bool, bool) -> bool") [.truth a, .truth b] state post ↔ post (.value (.truth !(a = b))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [↓truth_not, ↓truths_same]
end
theorem size_of (sign : Bool) (size : Nat) : (signed sign size).natAbs = size := by cases sign <;> simp [signed]
/-- What a call leaves that only made objects. -/
theorem _root_.Language.Kernel.New.grown {state : State} {holds : List Object → Value → Prop} {value : Value} {all : List Object} (more : state.objects <+: all) (h : holds all value) : New state holds (.value value) { state with objects := all } := by
  obtain ⟨more, rfl⟩ := more; exact ⟨value, more, rfl, rfl, h⟩
/-- What stands after a Big was made of a sign and the size `made` beside the objects. -/
theorem Counted.made {objects : List Object} {negative : Bool} {size : Nat} {magnitude : Value} {n : Int} {among : Nat → Prop} (whole : Whole objects size magnitude among) (is : signed negative size = n) :
    Counted (objects ++ [.record "Big" [("negative", .truth negative), ("magnitude", magnitude)]]) n (.object objects.length) among :=
  ⟨negative, size, ⟨_, _, rfl, by simp, whole.later _⟩, is⟩
theorem Counted.later {objects : List Object} {n : Int} {value : Value} {among : Nat → Prop} (more : List Object) (h : Counted objects n value among) : Counted (objects ++ more) n value among := by
  obtain ⟨negative, size, ⟨a, p, rfl, record, whole⟩, is⟩ := h
  exact ⟨negative, size, ⟨a, p, rfl, kept more record, whole.later more⟩, is⟩
theorem multiplied_is {n m : Int} {one two : Value} {state : State} (first : Counted state.objects n one) (second : Counted state.objects m two) (nfits : Fits n.natAbs) (mfits : Fits m.natAbs) :
    Calls inWords (key% "multiplied (Big, Big) -> Big") [one, two] state (New state fun objects value => Counted objects (n * m) value (state.objects.length ≤ ·)) := by
  obtain ⟨s, x, ⟨a, p, rfl, arecord, awhole⟩, rfl⟩ := first
  obtain ⟨t, y, ⟨b, q, rfl, brecord, bwhole⟩, rfl⟩ := second
  rw [size_of] at nfits mfits
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [State.part, Object.fields, arecord, brecord, ↓truths_differ]
  refine Calls.new (product_is (x := x) (y := y) awhole bwhole nfits mfits) ?_
  rintro _ more whole
  limbs_do [↓big_made]
  refine New.grown (by simp) ?_
  simpa using Counted.made (negative := !decide (s = t)) whole (by cases s <;> cases t <;> simp [signed, Int.neg_mul, Int.mul_neg])
/-- A sum of signs and sizes. -/
theorem added_is {n m : Int} {one two : Value} {state : State} (first : Counted state.objects n one) (second : Counted state.objects m two) (nfits : Fits n.natAbs) (mfits : Fits m.natAbs) :
    Calls inWords (key% "added (Big, Big) -> Big") [one, two] state (New state fun objects value => Counted objects (n + m) value (state.objects.length ≤ ·)) := by
  obtain ⟨s, x, ⟨a, p, rfl, arecord, awhole⟩, rfl⟩ := first
  obtain ⟨t, y, ⟨b, q, rfl, brecord, bwhole⟩, rfl⟩ := second
  rw [size_of] at nfits mfits
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  by_cases same : s = t
  · subst same
    limbs_do [State.part, Object.fields, arecord, brecord, ↓truths_same]
    refine Calls.new (sum_is (x := x) (y := y) awhole bwhole nfits mfits) ?_
    rintro _ more whole
    limbs_do [↓big_made]
    refine New.grown (by simp) ?_
    simpa using Counted.made (negative := s) whole (by cases s <;> simp [signed]; omega)
  · limbs_do [State.part, Object.fields, arecord, brecord, ↓truths_same, same]
    refine (sizes_compared (by exact awhole) (by exact bwhole) nfits mfits _).mpr ?_
    by_cases less : x < y
    · rw [show standing x y = -1 by unfold standing; rw [ite_eq_left less]]
      limbs_do [State.part, Object.fields, arecord, brecord]
      refine Calls.new (difference_is (x := y) (y := x) bwhole awhole mfits (by omega)) ?_
      rintro _ more whole
      limbs_do [↓big_made]
      refine New.grown (by simp) ?_
      simpa using Counted.made (negative := t) whole (by cases s <;> cases t <;> simp [signed] at same ⊢ <;> omega)
    · obtain ⟨stand, stand_is, least, most⟩ : ∃ stand, standing x y = stand ∧ 0 ≤ stand ∧ stand ≤ 1 := by
        refine ⟨_, rfl, ?_⟩; unfold standing; rw [ite_eq_right less]; split <;> decide
      rw [stand_is]
      limbs_do [State.part, Object.fields, arecord, brecord, show stand ≥ 0 by omega, least]
      refine Calls.new (difference_is (x := x) (y := y) awhole bwhole nfits (by omega)) ?_
      rintro _ more whole
      limbs_do [↓big_made]
      refine New.grown (by simp) ?_
      simpa using Counted.made (negative := s) whole (by cases s <;> cases t <;> simp [signed] at same ⊢ <;> omega)
/-- A quotient toward zero and what is left, as a list of the two. -/
theorem truncated_is {n m : Int} {one two : Value} {state : State} (first : Counted state.objects n one) (second : Counted state.objects m two) (some_m : m ≠ 0) (kept_zero : ZeroKept state)
    (nfits : Fits (n.natAbs * 1000000000)) (mfits : Fits (m.natAbs * 1000000000 * 1000000000)) :
    Calls inWords (key% "truncated (Big, Big) -> list<Big>") [one, two] state (New state fun objects value =>
      ∃ list quotient rest, value = .object list ∧ objects[list]? = some (.list [quotient, rest]) ∧ Counted objects (n.tdiv m) quotient (state.objects.length ≤ ·) ∧ Counted objects (n.tmod m) rest (state.objects.length ≤ ·)) := by
  obtain ⟨s, x, ⟨a, p, rfl, arecord, awhole⟩, rfl⟩ := first
  obtain ⟨t, y, ⟨b, q, rfl, brecord, bwhole⟩, rfl⟩ := second
  rw [size_of] at nfits mfits
  have some_y : 0 < y := by apply Nat.pos_of_ne_zero; rintro rfl; cases t <;> simp [signed] at some_m
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do [State.part, Object.fields, arecord, brecord]
  refine Calls.new (divided_is (x := x) (y := y) (by exact awhole) (by exact bwhole) some_y (by exact kept_zero) nfits mfits) ?_
  rintro _ more ⟨d, u, v, rfl, drecord, uwhole, vwhole⟩
  have arecord' := kept more arecord
  have brecord' := kept more brecord
  limbs_do [State.part, Object.fields, arecord', brecord', drecord, ↓truths_differ, ↓big_made, kept [.record "Big" [("negative", .truth !decide (s = t)), ("magnitude", u)]] arecord', kept [.record "Big" [("negative", .truth !decide (s = t)), ("magnitude", u)]] drecord]
  refine New.grown (by simp) ⟨_, rfl, .object (state.objects.length + more.length), .object (state.objects.length + more.length + 1), ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by simp [Nat.add_assoc])]; simp [Nat.add_assoc]
  · refine Counted.later _ (Counted.later _ ?_)
    rw [← List.length_append]
    refine Counted.made uwhole ?_
    cases s <;> cases t <;> simp [signed, Int.neg_tdiv, Int.tdiv_neg]
  · refine Counted.later _ ?_
    rw [show state.objects.length + more.length + 1 = (state.objects ++ more ++ [Object.record "Big" [("negative", .truth !decide (s = t)), ("magnitude", u)]]).length by simp [Nat.add_assoc]]
    exact Counted.made (vwhole.later _) (by cases s <;> cases t <;> simp [signed, Int.neg_tmod, Int.tmod_neg] <;> rfl)
/-- How two ints stand, where no zero is negative. -/
theorem order_is {n m : Int} {one two : Value} {state : State} (first : Signed state.objects (n < 0) n.natAbs one) (second : Signed state.objects (m < 0) m.natAbs two) (nfits : Fits n.natAbs) (mfits : Fits m.natAbs) (post : Post) :
    Calls inWords (key% "order (Big, Big) -> int") [one, two] state post ↔ post (.value (.int (if n < m then -1 else if n = m then 0 else 1))) state := by
  obtain ⟨a, p, rfl, arecord, awhole⟩ := first
  obtain ⟨b, q, rfl, brecord, bwhole⟩ := second
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  by_cases s : n < 0 <;> by_cases t : m < 0
  all_goals simp only [s, t, decide_true, decide_false] at arecord brecord
  all_goals limbs_do [State.part, Object.fields, arecord, brecord, ↓truths_differ]
  · refine (sizes_compared (by exact bwhole) (by exact awhole) mfits nfits _).mpr ?_
    limbs_do []
    unfold standing; split <;> split <;> first | omega | (split <;> omega)
  · intro past; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine (sizes_compared (by exact awhole) (by exact bwhole) nfits mfits _).mpr ?_
    limbs_do []
    unfold standing; split <;> split <;> first | omega | (split <;> omega)
rests_on added_is
rests_on multiplied_is
rests_on truncated_is
rests_on order_is
end Language.Kernel.Runtime
