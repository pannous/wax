/- The compiled forms of a function run to the value of the function the kernel reasons about: `exported` is the program's
   forms as the emitter takes them, `wax "…"` the kernel's own definition of the same function, both from one source. -/
namespace Language.Slice
open Language.Forms Wax

/-- A function's key among the program's forms, from its signature without its places. -/
def key (signature : String) : String :=
  ((exported.functions.find? (withoutPlaces ·.key == signature)).map (·.key)).getD ""

abbrev factorialKey : String := by_elab do return Lean.mkStrLit (key "factorial (int) -> int")
abbrev timesKey : String := by_elab do return Lean.mkStrLit (key "* (int, int) -> int")
abbrev minusKey : String := by_elab do return Lean.mkStrLit (key "- (int, int) -> int")
abbrev belowKey : String := by_elab do return Lean.mkStrLit (key "< (int, int) -> bool")

noncomputable abbrev factorial : «int» → «int» := wax "factorial (int) -> int"

variable {state after : State} {first second : Form} {a b : Int}

/-- A call of a function that only runs an operation on its two parameters. -/
theorem in_place {function : String} {operationName one two : String} {result : Value}
    (known : exported.function function = some ⟨function, [one, two], .prim operationName [.name one, .name two]⟩)
    (apart : (two == one) = false) (computes : ∀ state : State, state.operate operationName [.int a, .int b] = (state, .value result))
    (given : Give exported state [first, second] after [.int a, .int b]) :
    Ends exported state (.call function [first, second]) after (.value result) := by
  have body : Ends exported { after with locals := [one, two].zip [.int a, .int b] } (.prim operationName [.name one, .name two])
      { after with locals := [one, two].zip [.int a, .int b] } (.value result) :=
    Ends.prim (.cons (.name (by simp [State.read, List.lookup])) (.cons (.name (by simp [State.read, List.lookup, apart])) .nil)) (computes _) (by simp)
  exact Ends.call given known rfl body (by simp [called])

theorem less (given : Give exported state [first, second] after [.int a, .int b]) :
    Ends exported state (.call belowKey [first, second]) after (.value (.truth (a < b))) :=
  in_place (by rfl) (by rfl) (fun _ => by simp [State.operate, operation]) given
theorem minus (given : Give exported state [first, second] after [.int a, .int b]) :
    Ends exported state (.call minusKey [first, second]) after (.value (.int (a - b))) :=
  in_place (by rfl) (by rfl) (fun _ => by simp [State.operate, operation]) given
theorem times (given : Give exported state [first, second] after [.int a, .int b]) :
    Ends exported state (.call timesKey [first, second]) after (.value (.int (a * b))) :=
  in_place (by rfl) (by rfl) (fun _ => by simp [State.operate, operation]) given

/-! ### The kernel's factorial, by its own body -/

theorem factorial_below (n : Int) (h : n < 2) : whole (factorial (ofWhole n)) = 1 := by
  match n with
  | .negSucc k => cases k <;> rfl
  | .ofNat 0 => rfl
  | .ofNat 1 => rfl
  | .ofNat (k + 2) => simp at h; omega

theorem factorial_above (n : Int) (h : ¬ n < 2) : whole (factorial (ofWhole n)) = n * whole (factorial (ofWhole (n - 1))) := by
  match n with
  | .negSucc k => omega
  | .ofNat 0 => simp at h
  | .ofNat 1 => simp at h
  | .ofNat (k + 2) =>
    have less : Int.ofNat (k + 2) - 1 = Int.ofNat (k + 1) := by simp; omega
    rw [less]
    show whole («·times» (.«natural» (k + 2)) (factorial (.«natural» (k + 1)))) = _
    rw [times_is]; rfl

/-! ### The bridge -/

/-- The factorial the compiler takes gives, on every int, the factorial the kernel reasons about. -/
theorem factorial_runs (before : State) (n : Int) : Runs exported before factorialKey [.int n] before (.value (.int (whole (factorial (ofWhole n))))) := by
  have body (n : Int) : ∃ parameter, exported.function factorialKey = some ⟨factorialKey, [parameter], .choose
      (.call belowKey [.name parameter, .number 2]) (.number 1)
      (.call timesKey [.name parameter, .call factorialKey [.call minusKey [.name parameter, .number 1]]])⟩ := ⟨_, by rfl⟩
  obtain ⟨parameter, known⟩ := body n
  have reads (n : Int) : State.read { locals := [parameter].zip [.int n] } parameter = some (.int n) := by simp [State.read, List.lookup]
  -- the body's own run, by the size of the argument, from the state a call starts it in
  have main (size : Nat) : ∀ (n : Int), n.toNat ≤ size → ∀ state : State, Ends exported { state with locals := [parameter].zip [.int n] }
      (.choose (.call belowKey [.name parameter, .number 2]) (.number 1)
        (.call timesKey [.name parameter, .call factorialKey [.call minusKey [.name parameter, .number 1]]]))
      { state with locals := [parameter].zip [.int n] } (.value (.int (whole (factorial (ofWhole n))))) := by
    induction size with
    | zero =>
      intro n small state
      have at_name : Ends exported { state with locals := [parameter].zip [.int n] } (.name parameter) { state with locals := [parameter].zip [.int n] } (.value (.int n)) :=
        .name (by simp [State.read, List.lookup])
      have h : n < 2 := by omega
      rw [factorial_below n h]
      exact .choose (less (.cons at_name (.cons .number .nil))) (by simp only [h, decide_true, ite_true]; exact .number)
    | succ size ih =>
      intro n small state
      have at_name : Ends exported { state with locals := [parameter].zip [.int n] } (.name parameter) { state with locals := [parameter].zip [.int n] } (.value (.int n)) :=
        .name (by simp [State.read, List.lookup])
      refine .choose (less (.cons at_name (.cons .number .nil))) ?_
      by_cases h : n < 2
      · rw [factorial_below n h]; simp only [h, decide_true, ite_true]; exact .number
      · rw [factorial_above n h]; simp only [h, decide_false]
        have inner := Ends.call (.cons (minus (.cons at_name (.cons .number .nil))) .nil) known rfl (ih (n - 1) (by omega) state) (by simp [called])
        exact times (.cons at_name (.cons inner .nil))
  exact runs_of_ends known rfl (main n.toNat n (Nat.le_refl _) before) (by simp [called])

rests_on factorial_runs
end Language.Slice
