from pathlib import Path
p=Path("forms_apart.lean"); t=p.read_text()
t=t.replace("namespace Language.Forms\n","namespace Language.Forms\nopen Language.Host\n",1)
a=t.index("    have all := fun state forms => runAll_apart ih"); 
t=t[:a]+"""    have one : ∀ {state form after ending}, run program depth state form = (after, ending) → after.world = state.world := fun is => by have := ih _ _; rwa [is] at this
    have all : ∀ {state forms after ending}, runAll (run program depth) state forms = (after, ending) → after.world = state.world := fun is => by have := runAll_apart ih _ _; rwa [is] at this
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
          · exact (ih _ _).trans (all is)
          · exact all is
    case apply function arguments =>
      split
      · next is => exact all is
      · next is =>
        split
        · exact all is
        · split
          · exact (ih _ _).trans (all is)
          · exact all is
      · next is => exact all is
    case choose condition yes no =>
      split <;> first | (next is => first | exact (ih _ _).trans (one is) | exact one is) | exact ih _ _
    case count key limit body =>
      split
      · next is => split <;> first | exact (ih _ _).trans (one is) | exact one is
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
        · next is => exact one is
        · exact ih _ _
    all_goals (repeat' split) <;> first | rfl | (next is => first | exact all is | exact one is) | exact ih _ _
theorem ends_apart {program : Program} (words : program.room = .words) (ends : Ends program state form after ending) : after.world = state.world := by
  obtain ⟨depth, is⟩ := ends
  have := run_apart words depth state form
  rwa [is] at this
end Language.Forms
"""
p.write_text(t)
