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

variable {program : Forms.Program} {state after : State} {first second : Form} {a b : Int}

/-- The program itself or on a machine. -/
def Same (program : Forms.Program) : Prop := program.function = exported.function ∧ program.room ≠ .words
/-- A machine that keeps these ints past a word has room for this one. -/
def Fits (kept : List Int) (n : Int) : Prop := n.natAbs.log2 < leastUnsaidBits ∧ (inWord n = true ∨ n ∈ kept)
/-- The program has room for this int. -/
def Fitting (program : Forms.Program) (n : Int) : Prop := ∀ kept, program.room = .machine kept → Fits kept n
/-- A program that has room for the ints on the way to a factorial: the numbers up to this one, and their factorials. -/
def Climbs (fits : Int → Prop) (n : Int) : Prop := ∀ k : Int, 1 ≤ k → k ≤ n → fits k ∧ fits (whole (factorial (ofWhole k)))
theorem Same.room (same : Same program) : program.room = .endless ∨ ∃ kept, program.room = .machine kept := by
  have := same.2
  cases is : program.room <;> simp_all

/-- A call of a function that only runs an operation on its two parameters. -/
theorem in_place {function : String} {operationName one two : String} {result : Value}
    (same : Same program) (known : exported.function function = some ⟨function, [one, two], .prim operationName [.name one, .name two]⟩)
    (apart : (two == one) = false) (computes : ∀ state : State, program.operate state operationName [.int a, .int b] = (state, .value result))
    (given : Give program state [first, second] after [.int a, .int b]) :
    Ends program state (.call function [first, second]) after (.value result) := by
  have body : Ends program { after with locals := [one, two].zip [.int a, .int b] } (.prim operationName [.name one, .name two])
      { after with locals := [one, two].zip [.int a, .int b] } (.value result) :=
    Ends.prim (.cons (.name (by simp [State.read, List.lookup])) (.cons (.name (by simp [State.read, List.lookup, apart])) .nil)) (computes _) (by simp)
  exact Ends.call given (same.1 ▸ known) rfl body (by simp [called])

theorem less (same : Same program) (given : Give program state [first, second] after [.int a, .int b]) :
    Ends program state (.call belowKey [first, second]) after (.value (.truth (a < b))) :=
  in_place same (by rfl) (by rfl) (fun _ => by rcases same.room with is | ⟨kept, is⟩ <;> simp [is, Program.operate, Program.outgrown, State.outgrown, State.operate, outside, operation, keeps, bitwise]) given
theorem minus (same : Same program) (room : Fitting program (a - b)) (given : Give program state [first, second] after [.int a, .int b]) :
    Ends program state (.call minusKey [first, second]) after (.value (.int (a - b))) :=
  in_place same (by rfl) (by rfl) (fun _ => by
    rcases same.room with is | ⟨kept, is⟩
    · simp [is, Program.operate, Program.outgrown, State.operate, outside, operation]
    · have ⟨low, there⟩ := room kept is
      have low := Nat.not_le.mpr low
      rcases there with there | there <;> simp [is, Program.operate, Program.outgrown, State.outgrown, State.operate, outside, operation, keeps, bitwise, low, there]) given
theorem times (same : Same program) (room : Fitting program (a * b)) (given : Give program state [first, second] after [.int a, .int b]) :
    Ends program state (.call timesKey [first, second]) after (.value (.int (a * b))) :=
  in_place same (by rfl) (by rfl) (fun _ => by
    rcases same.room with is | ⟨kept, is⟩
    · simp [is, Program.operate, Program.outgrown, State.operate, outside, operation]
    · have ⟨low, there⟩ := room kept is
      have low := Nat.not_le.mpr low
      rcases there with there | there <;> simp [is, Program.operate, Program.outgrown, State.outgrown, State.operate, outside, operation, keeps, bitwise, low, there]) given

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

/-- The factorial the compiler takes gives, on every int, the factorial the kernel reasons about; on a machine, where that has room for the ints on the way. -/
theorem factorial_runs {program : Forms.Program} (same : Same program) (before : State) (n : Int) (room : Climbs (Fitting program) n) : Runs program before factorialKey [.int n] before (.value (.int (whole (factorial (ofWhole n))))) := by
  have body (n : Int) : ∃ parameter, exported.function factorialKey = some ⟨factorialKey, [parameter], .choose
      (.call belowKey [.name parameter, .number 2]) (.number 1)
      (.call timesKey [.name parameter, .call factorialKey [.call minusKey [.name parameter, .number 1]]])⟩ := ⟨_, by rfl⟩
  obtain ⟨parameter, known⟩ := body n
  have reads (n : Int) : State.read { locals := [parameter].zip [.int n] } parameter = some (.int n) := by simp [State.read, List.lookup]
  -- the body's own run, by the size of the argument, from the state a call starts it in
  have main (size : Nat) : ∀ (n : Int), n.toNat ≤ size → Climbs (Fitting program) n → ∀ state : State, Ends program { state with locals := [parameter].zip [.int n] }
      (.choose (.call belowKey [.name parameter, .number 2]) (.number 1)
        (.call timesKey [.name parameter, .call factorialKey [.call minusKey [.name parameter, .number 1]]]))
      { state with locals := [parameter].zip [.int n] } (.value (.int (whole (factorial (ofWhole n))))) := by
    induction size with
    | zero =>
      intro n small room state
      have at_name : Ends program { state with locals := [parameter].zip [.int n] } (.name parameter) { state with locals := [parameter].zip [.int n] } (.value (.int n)) :=
        .name (by simp [State.read, List.lookup])
      have h : n < 2 := by omega
      rw [factorial_below n h]
      exact .choose (less same (.cons at_name (.cons .number .nil))) (by simp only [h, decide_true, ite_true]; exact .number)
    | succ size ih =>
      intro n small room state
      have at_name : Ends program { state with locals := [parameter].zip [.int n] } (.name parameter) { state with locals := [parameter].zip [.int n] } (.value (.int n)) :=
        .name (by simp [State.read, List.lookup])
      refine .choose (less same (.cons at_name (.cons .number .nil))) ?_
      by_cases h : n < 2
      · rw [factorial_below n h]; simp only [h, decide_true, ite_true]; exact .number
      · have fits := (room n (by omega) (Int.le_refl _)).2
        rw [factorial_above n h] at fits ⊢; simp only [h, decide_false]
        have inner := Ends.call (.cons (minus same (room (n - 1) (by omega) (by omega)).1 (.cons at_name (.cons .number .nil))) .nil) (same.1 ▸ known) rfl (ih (n - 1) (by omega) (fun k least most => room k least (by omega)) state) (by simp [called])
        exact times same fits (.cons at_name (.cons inner .nil))
  exact runs_of_ends (same.1 ▸ known) rfl (main n.toNat n (Nat.le_refl _) room before) (by simp [called])

rests_on factorial_runs
end Language.Slice
