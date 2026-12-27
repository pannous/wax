/- The library's sum of two big sizes, limb by limb with a carry. -/
import big_sizes
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A maker of something new, asked by the checker. -/
theorem _root_.Language.Forms.Calls.fresh {key : String} {values : List Value} {state : State} {holds : List Object → Value → Prop} (h : Calls exported key values state (New state holds)) :
    Calls exported key values state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ holds (state.objects ++ more) value) := by
  refine h.then ?_
  rintro _ _ ⟨value, more, rfl, rfl, is⟩
  exact ⟨more, rfl, is⟩
list_joined int_list "int"
macro "adding% " name:str : term => `(variable% $name ∈ "sum (Magnitude, Magnitude) -> Magnitude")
/-- What stands before each round of a sum: the limbs made and what is carried are the limbs read. -/
def Adding (xs ys : List Nat) (one two : Value) (state : State) (done : Nat) (now : State) : Prop :=
  ∃ (low : List Nat) (carry : Nat), low.length = done ∧ Bounded low ∧ carry ≤ 1 ∧ worth low + 1000000000 ^ done * carry = worth (xs.take done) + worth (ys.take done) ∧
    now.read (adding% "a") = some one ∧ now.read (adding% "b") = some two ∧ now.read (adding% "limbs") = some (.object state.objects.length) ∧ now.read (adding% "carry") = some (.int carry) ∧ now.read (adding% "first·") = some (.int 0) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list (digits low)]
/-- A number divided by one that is not 0: what is left, and how often it goes. -/
theorem parted_ints {a b : Int} (low : 0 ≤ a) (some_ : 0 < b) : Gives exported (key% "% (int, int) -> int") [.int a, .int b] (.int (a % b)) ∧ Gives exported (key% "÷ (int, int) -> int") [.int a, .int b] (.int (a / b)) := by
  have rest : a.tmod b = a % b := Int.tmod_eq_emod_of_nonneg low
  have goes : a.tdiv b = a / b := Int.tdiv_eq_ediv_of_nonneg low
  have rest_low : 0 ≤ a.tmod b := rest ▸ Int.emod_nonneg a (show b ≠ 0 by omega)
  have euclid (kept at_positive at_negative : Int) : Gives exported (key% "euclidean (int, int, int, int, int) -> int") [.int (a.tmod b), .int b, .int kept, .int at_positive, .int at_negative] (.int kept) := by
    word_does [↓(at_least _ _).calls]; omega
  have here : ¬ b = 0 := by omega
  rw [← rest, ← goes]
  constructor <;> word_does [↓(same_ints _ _).calls, here, ↓(added _ _).calls, ↓(subtracted _ _).calls, ↓(euclid _ _ _).calls]
theorem parted_is (a b : Nat) (some_ : 0 < b) : Gives exported (key% "% (int, int) -> int") [.int a, .int b] (.int (a % b : Nat)) ∧ Gives exported (key% "÷ (int, int) -> int") [.int a, .int b] (.int (a / b : Nat)) := by
  have := parted_ints (a := a) (b := b) (by omega) (by omega)
  simpa only [Int.natCast_emod, Int.natCast_ediv] using this
theorem larger_is (a b : Int) : Gives exported (key% "max (int, int) -> int") [.int a, .int b] (.int (max a b)) := by
  word_does [↓(above _ _).calls]; omega
theorem sum_makes {x y : Nat} {one two : Value} (state : State) (first : Whole state.objects x one) (second : Whole state.objects y two) :
    Calls exported (key% "sum (Magnitude, Magnitude) -> Magnitude") [one, two] state (Sizes state (x + y)) := by
  obtain ⟨xs, xsized, rfl, xbounded, xtopped⟩ := first
  obtain ⟨ys, ysized, rfl, ybounded, ytopped⟩ := second
  obtain ⟨a, as, rfl, arecord, ahere, _⟩ := id xsized
  obtain ⟨b, bs, rfl, brecord, bhere, _⟩ := id ysized
  have arecord' := Language.Kernel.kept [.list []] arecord
  have brecord' := Language.Kernel.kept [.list []] brecord
  have ahere' : (state.objects ++ [.list []])[as]? = some (.list (digits xs)) := Language.Kernel.kept [.list []] ahere
  have bhere' : (state.objects ++ [.list []])[bs]? = some (.list (digits ys)) := Language.Kernel.kept [.list []] bhere
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is arecord', part_is brecord', List.lookup]
  refine (int_list_count _ (by exact ahere') _).mpr ?_
  straight [part_is brecord', List.lookup]
  refine (int_list_count _ (by exact bhere') _).mpr ?_
  straight [↓(larger_is _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, digits_count]
  refine Meets.each (Adding xs ys (.object a) (.object b) state) (max xs.length ys.length) (by omega) ?_ ?_ ?_
  · rintro done ⟨locals, _, _, _⟩ within ⟨low, carry, length, bounded, low_carry, same, a_is, b_is, limbs_is, carry_is, first_is, rfl, rfl, rfl⟩
    have u := limb_below xbounded done
    have v := limb_below ybounded done
    have xnext := worth_next xs done
    have ynext := worth_next ys done
    turning [read_made, write_made, a_is, b_is, limbs_is, carry_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls]
    onward limb_is done (State.mk _ _ _ _) (by exact xsized.later _)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, b_is, carry_is]
    onward limb_is done (State.mk _ _ _ _) (by exact ysized.later _)
    rintro _ _ ⟨rfl, rfl⟩
    turning [read_made, write_made, limbs_is, carry_is, ↓(added _ _).calls, ↓a_billion.calls]
    generalize hu : xs.getD done 0 = u' at *
    generalize hv : ys.getD done 0 = v' at *
    have total : ((xs[done]?.getD 0 : Nat) : Int) + (ys[done]?.getD 0 : Nat) + carry = (u' + v' + carry : Nat) := by rw [← hu, ← hv]; simp
    rw [total, show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
    have parted := parted_is (u' + v' + carry) 1000000000 (by decide)
    refine (parted.1.calls _ _).mpr ?_
    turning [read_made, write_made, limbs_is]
    onward int_list_add _ (State.mk _ _ _ _) (by exact (by simp : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low))))
    rintro _ _ rfl
    turning [read_made, write_made, State.listed, total, ↓a_billion.calls]
    rw [show ((u' : Int) + v' + carry) = (u' + v' + carry : Nat) by omega, show (1000000000 : Int) = ((1000000000 : Nat) : Int) by rfl]
    refine (parted.2.calls _ _).mpr ?_
    turning [read_made, write_made]
    refine ⟨⟨low ++ [(u' + v' + carry) % 1000000000], (u' + v' + carry) / 1000000000, by simp [length], Bounded.more bounded (by omega), by omega, ?_,
        by simpa [State.read, State.write, lookup_replaced] using a_is, by simpa [State.read, State.write, lookup_replaced] using b_is, by simpa [State.read, State.write, lookup_replaced] using limbs_is, by simp [State.read, State.write, lookup_replaced], by simpa [State.read, State.write, lookup_replaced] using first_is, rfl, rfl, by rw [objects_still]; simp [digits]⟩, by simp [State.read, lookup_replaced, limitOf]⟩
    have whole := congrArg (1000000000 ^ done * ·) (Nat.mod_add_div (u' + v' + carry) 1000000000)
    simp only [Nat.mul_add] at whole
    rw [worth_more, length, xnext, ynext, Nat.pow_succ, Nat.mul_assoc]; simp only [worth, Nat.mul_zero, Nat.add_zero]
    omega
  · exact ⟨[], 0, rfl, by simp [Bounded], by omega, by simp [worth], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], by reads [State.counting], rfl, rfl, rfl⟩
  · rintro ⟨locals, _, _, _⟩ ⟨low, carry, length, bounded, low_carry, same, a_is, b_is, limbs_is, carry_is, first_is, rfl, rfl, rfl⟩
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at same
    turning [limbs_is, carry_is]
    onward int_list_joined (State.mk _ _ _ _) (by exact Language.Kernel.kept _ (by simp : (state.objects ++ [Object.list (digits low)])[state.objects.length]? = some (.list (digits low)))) (others := [Value.int carry]) (by simp)
    rintro value _ joined
    obtain ⟨more, list, after, rfl, -, listed⟩ := joined.anew
    subst after
    rw [show digits low ++ [Value.int carry] = digits (low ++ [carry]) by simp [digits]] at listed
    turning []
    onward trimmed_makes (limbs := low ++ [carry]) (address := list) (State.mk _ _ _ _) (by exact listed _ rfl) (Bounded.more bounded (by omega))
    rintro value _ ⟨others, rfl, whole⟩
    rw [worth_more, length] at whole
    simp only [worth, Nat.mul_zero, Nat.add_zero, same] at whole
    turning []
    exact ⟨_, by simp only [List.append_assoc]; rfl, fun before long => by
      have := whole (before ++ [Object.list (digits low)] ++ [Object.list [Value.int carry]] ++ more) (by simp [long])
      simpa only [List.append_assoc] using this⟩
rests_on sum_makes
end Language.Kernel
