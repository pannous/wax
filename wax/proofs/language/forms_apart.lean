/- A program in its words alone, as the runtime is, leaves what it shares with the host as it was: its memory and all that is seen of it. -/
import forms
namespace Language.Forms
open Language.Host

theorem outside_apart {world : World} {name : String} {values : List Value} (is : inside name values = true) : (outside world name values).1 = world := by
  unfold outside
  split <;> first | rfl | (simp [inside] at is)
theorem State.operate_apart {state : State} {name : String} {values : List Value} (is : inside name values = true) : (state.operate name values).1.world = state.world := by
  unfold State.operate
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)) | exact outside_apart is
theorem Program.operate_apart {program : Program} (words : program.room = .words) (state : State) (name : String) (values : List Value) : (program.operate state name values).1.world = state.world := by
  unfold Program.operate
  split
  · rfl
  · next no =>
    simp only [Program.outgrown, words, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at no
    exact State.operate_apart no.2
theorem State.hold_apart (state : State) (held : List (String × Value)) : (state.hold held).world = state.world := by
  unfold State.hold
  induction held generalizing state with
  | nil => rfl
  | cons one more ih => exact ih _
theorem State.takes_apart (state : State) (taken : List (String × Taken)) : (state.takes taken).world = state.world := by
  unfold State.takes
  induction taken generalizing state with
  | nil => rfl
  | cons one more ih => obtain ⟨_, _ | _⟩ := one <;> exact ih _
theorem State.changed_apart (state : State) (field : String) (values : List Value) : (state.changed field values).1.world = state.world := by
  unfold State.changed; split <;> first | rfl | (split <;> rfl)

theorem runAll_apart {run : State → Form → State × Outcome} (same : ∀ state form, (run state form).1.world = state.world) (forms : List Form) :
    ∀ state, (runAll run state forms).1.world = state.world := by
  induction forms with
  | nil => intro _; rfl
  | cons form forms ih =>
    intro state
    have first := same state form
    unfold runAll
    split
    · next state' _ is =>
      rw [is] at first
      have := ih state'
      split <;> simp_all
    · simp_all

theorem run_apart {program : Program} (words : program.room = .words) (depth : Nat) : ∀ state form, (run program depth state form).1.world = state.world := by
  induction depth with
  | zero => intro _ _; rfl
  | succ depth ih =>
    have one : ∀ {state form after ending}, run program depth state form = (after, ending) → after.world = state.world := fun {state form _ _} is => by have := ih state form; rwa [is] at this
    have all : ∀ {state forms after ending}, runAll (run program depth) state forms = (after, ending) → after.world = state.world := fun {state forms _ _} is => by have := runAll_apart ih forms state; rwa [is] at this
    intro state form
    rw [run.eq_def]
    cases form <;> dsimp only
    case prim name arguments =>
      split
      · next is => rw [Program.operate_apart words]; exact all is
      · next is => exact all is
    case put subject field value =>
      split
      · next is => rw [State.changed_apart]; exact all is
      · next is => exact all is
    case fits subject patterns results =>
      split
      · next is => split <;> first | exact one is | (rw [ih, State.hold_apart]; exact one is)
      · exact ih _ _
    case sifts subject sieves results =>
      split
      · next is => split <;> first | exact one is | (rw [ih, State.takes_apart]; exact one is)
      · exact ih _ _
    case loop condition body =>
      split
      · next is => exact one is
      · next is =>
        split
        · next is' => rw [ih]; exact (ih _ _).trans (one is)
        all_goals exact (ih _ _).trans (one is)
      · next is => exact one is
      · exact ih _ _
    case call key arguments =>
      split
      · next is => exact all is
      · next is =>
        split
        · exact all is
        · split
          · have same := all is; exact (ih _ _).trans same
          · exact all is
    case apply function arguments =>
      split
      · next is => exact all is
      · next is =>
        split
        · exact all is
        · split
          · have same := all is; exact (ih _ _).trans same
          · exact all is
      · next is => exact all is
    case choose condition yes no =>
      split <;> first | (next is => first | exact (ih _ _).trans (one is) | exact one is) | exact ih _ _
    case count key limit body =>
      split
      · next is => have same := one is; split <;> first | exact same | exact (ih _ _).trans same
      · next is => exact one is
      · next is => exact one is
      · exact ih _ _
    case get subject field =>
      split
      · next is => split <;> exact one is
      · exact ih _ _
    case kept key value =>
      split
      · rfl
      · split
        · next is => have same := one is; exact same
        · exact ih _ _
    case tried body key handler =>
      split
      · exact (ih _ _).trans (ih _ _)
      · exact ih _ _
    all_goals (repeat' split) <;> first | rfl | (next is => first | (have same := all is; exact same) | (have same := one is; exact same)) | exact ih _ _
theorem ends_apart {program : Program} (words : program.room = .words) (ends : Ends program state form after ending) : after.world = state.world := by
  obtain ⟨_, depth, is⟩ := ends
  have := run_apart words depth state form
  rwa [is] at this
end Language.Forms
