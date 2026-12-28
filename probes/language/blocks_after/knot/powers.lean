/- The library's power of a big size, by squaring. -/
import multiplying
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem power_halved (x k : Nat) : x ^ k = if k % 2 = 0 then x ^ (k / 2) * x ^ (k / 2) else x ^ (k / 2) * x ^ (k / 2) * x := by
  have parts := Nat.div_add_mod k 2
  split
  · rw [← Nat.pow_add]; congr 1; omega
  · rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega

/-- A size made beside what was there, or the 1 that is kept. -/
abbrev Powers (unit : Value) (state : State) (n : Nat) : Post := Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ ∀ before : List Object, before.length = state.objects.length → Whole before 1 unit → Whole (before ++ more) n value

theorem raised_makes {x : Nat} {one unit : Value} (k : Nat) (state : State) (first : Whole state.objects x one)
    (kept_one : ∀ (locals : List (String × Value)) (objects : List Object) post, Calls exported (key% "ONE () -> Magnitude") [] (State.mk locals state.globals objects state.world) post ↔ post (.value unit) (State.mk locals state.globals objects state.world)) (is_one : Whole state.objects 1 unit) :
    Calls exported (key% "raised (Magnitude, int) -> Magnitude") [one, .int k] state (Powers unit state (x ^ k)) := by
  induction k using Nat.strongRecOn generalizing state with
  | _ k less =>
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(same_ints _ _).calls]
  refine ⟨fun zero => ?_, fun more => ?_⟩
  · obtain rfl : k = 0 := by omega
    refine (kept_one _ _ _).mpr ?_
    straight []
  have halves := parted_is k 2 (by decide)
  refine (halves.2.calls _ _).mpr ?_
  straight []
  onward less (k / 2) (by omega) (State.mk _ _ _ _) (by exact first) (by exact kept_one) (by exact is_one)
  rintro half _ ⟨more, rfl, halved⟩
  have here := halved _ rfl is_one
  straight []
  refine (halves.1.calls _ _).mpr ?_
  straight [↓(same_ints _ _).calls]
  have power := power_halved x k
  refine ⟨fun even => ?_, fun odd => ?_⟩
  · rw [ite_eq_left (by omega)] at power
    onward product_makes (State.mk _ _ _ _) (by exact here) (by exact here)
    rintro value _ ⟨others, rfl, whole⟩
    straight []
    exact ⟨more ++ others, by simp, fun before long is => by rw [power, ← List.append_assoc]; exact whole _ (by simp [long])⟩
  · rw [ite_eq_right (by omega)] at power
    onward product_makes (State.mk _ _ _ _) (by exact here) (by exact here)
    rintro square _ ⟨others, rfl, whole⟩
    straight []
    onward product_makes (State.mk _ _ _ _) (by exact whole _ rfl) (by exact (first.later more).later others)
    rintro value _ ⟨last, rfl, whole⟩
    straight []
    exact ⟨more ++ others ++ last, by simp, fun before long is => by rw [power, ← List.append_assoc]; exact whole _ (by simp [long])⟩
rests_on raised_makes
end Language.Kernel
