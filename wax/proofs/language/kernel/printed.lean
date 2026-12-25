/- What the program terms.wax does, as its forms: three answers, each on a line. -/
import saying
import whole
namespace Language.Kernel
open Language.Forms Language.Host
set_option maxRecDepth 100000
variable {kept : List Int}
def question (place : Nat) : Form := match exported.statements[place]? with
  | some (.call _ [q]) => q
  | _ => .nothing
/-- What working out this statement's question leaves. -/
def asked (kept : List Int) (place : Nat) (state : State) : State := (run (onMachine kept) 400 state (question place)).1
def fresh (world : World) : State := { world }
abbrev printKey : String := key% "print (bool) -> ø"
/-- An answer's line. -/
def line (b : Bool) : List UInt8 := bytesOf (answered b) ++ bytesOf "\n"
/-- How running these forms ends that say these bytes: with their value and all of them passed on, or with the end of the program after the first of them. -/
def Said (bytes : List UInt8) (outcome : Outcome) (events : List Event) : Prop := outcome = .value .nothing ∧ Passed 1 bytes events ∨ outcome = over ∧ Ended 1 bytes events

theorem prints_question {state mid : State} {question : Form} {b : Bool} (gives : Ends (onMachine kept) state question mid (.value (.truth b))) :
    ∃ world events outcome, Ends (onMachine kept) state (.call printKey [question]) (mid.on world) outcome ∧ world.seen = mid.world.seen ++ events ∧ Said (line b) outcome events := by
  obtain ⟨function, after, ending, known, fits, ends, ended, world, events, is, seen, how⟩ := prints_answer (kept := kept) b mid
  exact ⟨world, events, called ending, is ▸ Ends.call (.cons gives .nil) known fits ends ended, seen, how⟩

/-- The program's statements past the variables it makes. -/
abbrev says : Form := .block (exported.statements.drop 3)
theorem says_is : says = .block [.call printKey [question 3], .call printKey [question 4], .call printKey [question 5]] := by computed
def first (kept : List Int) (world : World) : State := asked kept 3 (fresh world)
def second (kept : List Int) (world : World) : State := asked kept 4 ((first kept {}).on world)
def third (kept : List Int) (world : World) : State := asked kept 5 ((second kept {}).on world)
theorem first_answers (world : World) : (run (onMachine kept) 400 (fresh world) (question 3)).2 = .value (.truth true) := by computed
theorem second_answers (world : World) : (run (onMachine kept) 400 ((first kept {}).on world) (question 4)).2 = .value (.truth true) := by computed
theorem third_answers (world : World) : (run (onMachine kept) 400 ((second kept {}).on world) (question 5)).2 = .value (.truth false) := by computed
theorem first_on (world other : World) : (first kept world).on other = (first kept {}).on other ∧ (first kept world).world = world := ⟨by computed, by computed⟩
theorem second_on (world other : World) : (second kept world).on other = (second kept {}).on other ∧ (second kept world).world = world := ⟨by computed, by computed⟩
theorem third_on (world : World) : (third kept world).world = world := by computed
theorem of_run {program : Program} {state : State} {form : Form} {value : Value} {depth : Nat} (h : (run program depth state form).2 = .value value) : Ends program state form (run program depth state form).1 (.value value) :=
  ⟨by simp, depth, by rw [← h]⟩

/-- The whole of what the program says: `yes`, `yes` and `no`, each on its line, or the first bytes of that and it ends. -/
theorem program_says (world : World) : ∃ last events outcome, Ends (onMachine kept) (fresh world) says last outcome ∧ last.world.seen = world.seen ++ events ∧ Said (line true ++ (line true ++ line false)) outcome events := by
  rw [says_is]
  obtain ⟨world1, events1, outcome1, ends1, seen1, how1⟩ := prints_question (of_run (first_answers (kept := kept) world))
  rw [show (run (onMachine kept) 400 (fresh world) (question 3)).1 = first kept world from rfl] at ends1 seen1
  rw [(first_on world world1).1] at ends1; rw [(first_on world world1).2] at seen1
  rcases how1 with ⟨rfl, passed1⟩ | ⟨rfl, ended1⟩
  case inr => exact ⟨_, events1, over, (ends1.stops nofun).here.block.ends, seen1, .inr ⟨rfl, ended1.of_more⟩⟩
  obtain ⟨world2, events2, outcome2, ends2, seen2, how2⟩ := prints_question (of_run (second_answers (kept := kept) world1))
  rw [show (run (onMachine kept) 400 ((first kept {}).on world1) (question 4)).1 = second kept world1 from rfl] at ends2 seen2
  rw [(second_on world1 world2).1] at ends2; rw [(second_on world1 world2).2, seen1, List.append_assoc] at seen2
  rcases how2 with ⟨rfl, passed2⟩ | ⟨rfl, ended2⟩
  case inr => exact ⟨_, _, over, (Stops.later (.cons ends1 .nil) (ends2.stops nofun).here).block.ends, seen2, .inr ⟨rfl, ended2.of_more.next passed1⟩⟩
  obtain ⟨world3, events3, outcome3, ends3, seen3, how3⟩ := prints_question (of_run (third_answers (kept := kept) world2))
  rw [show (run (onMachine kept) 400 ((second kept {}).on world2) (question 5)).1 = third kept world2 from rfl] at ends3 seen3
  rw [third_on, seen2, List.append_assoc, List.append_assoc] at seen3
  rcases how3 with ⟨rfl, passed3⟩ | ⟨rfl, ended3⟩
  · exact ⟨_, _, _, .block (.cons ends1 (.cons ends2 (.cons ends3 .nil))), seen3, .inl ⟨rfl, passed1.more (passed2.more passed3)⟩⟩
  · exact ⟨_, _, over, (Stops.later (.cons ends1 .nil) (.later (.cons ends2 .nil) (ends3.stops nofun))).block.ends, seen3, .inr ⟨rfl, (ended3.next passed2).next passed1⟩⟩
rests_on program_says
end Language.Kernel
