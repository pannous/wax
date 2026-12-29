/- The size of an int as limbs (wax/kernel/magnitude.wax), in the machine's words alone. -/
import comparing
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000
theorem negated_does {a : Int} {state : State} {post : Post} (h : -2 ^ 62 < a ∧ a < 2 ^ 62) : Calls inWords (key% "- (int) -> int") [.int a] state post ↔ post (.value (.int (-a))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do []
theorem size_does {a : Int} {state : State} {post : Post} (h : -2 ^ 62 < a ∧ a < 2 ^ 62) : Calls inWords (key% "abs (int) -> int") [.int a] state post ↔ post (.value (.int a.natAbs)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  limbs_do [↓negated_does]
  exact ⟨fun _ => by omega, fun _ => by omega⟩
theorem sized_in {state : State} {list : Value} {post : Post} : Calls inWords (key% "Magnitude (list<int>) -> Magnitude") [list] state post ↔ post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Magnitude" [("limbs", list)]] } := sized_made
/-- What stands before each round: the limbs made and what is left are the size of the int. -/
def Splitting (n : Int) (state : State) (rest : Nat) (now : State) : Prop :=
  ∃ (low : List Nat) (left : Int), left.natAbs = rest ∧ -2 ^ 62 ≤ left ∧ left < 2 ^ 62 ∧ Bounded low ∧ (left = 0 → Topped low) ∧ worth low + 1000000000 ^ low.length * rest = n.natAbs ∧
    now.read (variable% "limbs" ∈ "magnitude (int) -> Magnitude") = some (.object state.objects.length) ∧ now.read (variable% "rest" ∈ "magnitude (int) -> Magnitude") = some (.int left) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ++ [.list (digits low)]
/-- The size of a small int. -/
theorem magnitude_is {n : Int} {state : State} (word : -2 ^ 62 ≤ n ∧ n < 2 ^ 62) : Calls inWords (key% "magnitude (int) -> Magnitude") [.int n] state (Gets state n.natAbs) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  limbs_do []
  generalize ends_is : (Post.onValue _ _ : Post) = ends
  refine Meets.loop (Splitting n state) ?_ n.natAbs _ ?_
  · rintro rest now ⟨low, left, size, least_left, most_left, bounded, topped, whole, limbs_is, rest_is, globals, world, objects⟩
    have there : now.objects[state.objects.length]? = some (.list (digits low)) := by rw [objects]; simp
    by_cases zero : left = 0
    · subst zero
      limbs_do [rest_is]
      subst ends_is size
      limbs_do [limbs_is, ↓sized_in]
      refine ⟨_, [.list (digits low), .record "Magnitude" [("limbs", .object state.objects.length)]], rfl, by simp [objects, globals, world], ?_⟩
      have low_whole : worth low = n.natAbs := by simpa using whole
      exact ⟨low, ⟨state.objects.length + 1, state.objects.length, by simp [objects], by simp [objects], by unfold Listed; simp [objects]⟩, low_whole, bounded, topped rfl⟩
    · have least : 1000000000 ^ low.length * 1 ≤ 1000000000 ^ low.length * rest := Nat.mul_le_mul_left _ (by omega)
      have few : low.length < 3 := by
        apply Nat.lt_of_not_le; intro many
        have := Nat.pow_le_pow_right (show 0 < 1000000000 by decide) many
        omega
      have short : (digits low).length < 2 ^ 30 := by rw [digits_count]; omega
      have added := fun item before there post => add_words (address := state.objects.length) (items := digits low) short item before there post
      have now_objects := objects
      have step (gone : Int) (is : gone.natAbs = rest % 1000000000) (next : ((left - gone) / 1000000000).natAbs = rest / 1000000000) (after : State)
          (one : after.read (variable% "limbs" ∈ "magnitude (int) -> Magnitude") = some (.object state.objects.length)) (two : after.read (variable% "rest" ∈ "magnitude (int) -> Magnitude") = some (.int ((left - gone) / 1000000000)))
          (globals : after.globals = state.globals) (world : after.world = state.world) (objects : after.objects = now.objects.set state.objects.length (.list (digits low ++ [.int gone.natAbs]))) : ∃ less, less < rest ∧ Splitting n state less after := by
        have some_rest : rest ≠ 0 := by omega
        refine ⟨rest / 1000000000, by omega, low ++ [rest % 1000000000], _, next, by omega, by omega, Bounded.more bounded (Nat.mod_lt _ (by decide)), fun none => ?_, ?_, one, two, globals, world, ?_⟩
        · intro last is; simp at is; rw [none] at next; simp at next; omega
        · have split := congrArg (1000000000 ^ low.length * ·) (Nat.mod_add_div rest 1000000000)
          simp only [Nat.mul_add] at split
          rw [worth_more, List.length_append, Nat.pow_add, Nat.mul_assoc]; simp only [worth, Nat.mul_zero, Nat.add_zero, List.length_singleton, Nat.pow_one]
          omega
        · rw [objects, now_objects, List.set_append_right _ _ (Nat.le_refl _), is]; simp [digits]
      by_cases below : left < 0
      · by_cases none : left % 1000000000 = 0
        · limbs_do [rest_is, limbs_is, ↓size_does, ↓added, there]
          exact step _ (by omega) (by omega) _ (by reads [limbs_is]) (by reads) globals world rfl
        · limbs_do [rest_is, limbs_is, ↓size_does, ↓added, there]
          exact step _ (by omega) (by omega) _ (by reads [limbs_is]) (by reads) globals world rfl
      · limbs_do [rest_is, limbs_is, ↓size_does, ↓added, there]
        exact step _ (by omega) (by omega) _ (by reads [limbs_is]) (by reads) globals world rfl
  · exact ⟨[], n, rfl, word.1, word.2, by simp [Bounded], by simp [Topped], by simp [worth], by reads, by reads, rfl, rfl, rfl⟩
rests_on magnitude_is
end Language.Kernel.Runtime
