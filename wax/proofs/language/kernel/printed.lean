/- What the program terms.wax does, as its forms: the answers to its questions, each on a line. -/
import saying
import whole
namespace Language.Kernel
open Language.Forms Language.Host
set_option maxRecDepth 100000
variable {kept : List Int}
def fresh (world : World) : State := { world }
abbrev printKey : String := key% "print (bool) -> ø"
/-- An answer's line. -/
def line (b : Bool) : List UInt8 := bytesOf (answered b) ++ bytesOf "\n"
/-- How running these forms ends that say these bytes: with their value and all of them passed on, or with the end of the program after the first of them. -/
def Said (bytes : List UInt8) (outcome : Outcome) (events : List Event) : Prop := outcome = .value .nothing ∧ Passed 1 bytes events ∨ outcome = over ∧ Ended 1 bytes events

theorem prints_question {state mid : State} {question : Form} {b : Bool} (gives : Ends (onMachine kept) state question mid (.value (.truth b))) :
    ∃ world events outcome, Ends (onMachine kept) state (.call printKey [question]) (mid.on world) outcome ∧ world.seen = mid.world.seen ++ events ∧ Said (line b) outcome events := by
  obtain ⟨function, after, ending, known, fits, ends, ended, world, events, is, seen, how⟩ := (prints_answer (kept := kept) b mid).ends
  exact ⟨world, events, called ending, is ▸ Ends.call (.cons gives .nil) known fits ends ended, seen, how⟩

/-- The questions have these answers in turn, each worked out from what the one before it leaves, whatever the host has seen. -/
inductive Answered (kept : List Int) : State → List (Form × Bool) → Prop
  | none {state : State} : Answered kept state []
  | next {state after : State} {question : Form} {b : Bool} {more : List (Form × Bool)} (now : ∀ world, run (onMachine kept) 400 (state.on world) question = (after.on world, .value (.truth b)))
      (later : Answered kept after more) : Answered kept state ((question, b) :: more)
abbrev prints_all (questions : List (Form × Bool)) : List Form := questions.map fun (question, _) => .call printKey [question]
def lines (questions : List (Form × Bool)) : List UInt8 := questions.flatMap fun (_, b) => line b
/-- Statements that print such questions say all their answers, each on its line, or the first bytes of that and the program ends. -/
theorem Answered.said {state : State} {questions : List (Form × Bool)} (h : Answered kept state questions) : ∀ world, ∃ last events,
    last.world.seen = world.seen ++ events ∧
      ((∃ values, Give (onMachine kept) (state.on world) (prints_all questions) last values ∧ Language.Forms.last values = .nothing) ∧ Passed 1 (lines questions) events ∨
        Stops (onMachine kept) (state.on world) (prints_all questions) last over ∧ Ended 1 (lines questions) events) := by
  induction h with
  | none => exact fun world => ⟨_, [], by simp, .inl ⟨⟨[], .nil, rfl⟩, .none⟩⟩
  | @next state after question b more now _ ih =>
    intro world
    have gives : Ends (onMachine kept) (state.on world) question (after.on world) (.value (.truth b)) := ⟨by simp, 400, now world⟩
    obtain ⟨world', events, outcome, ends, seen, how⟩ := prints_question gives
    replace ends : Ends (onMachine kept) (state.on world) (.call printKey [question]) (after.on world') outcome := ends
    replace seen : world'.seen = world.seen ++ events := seen
    rcases how with ⟨rfl, passed⟩ | ⟨rfl, ended⟩
    · obtain ⟨last, others, seen', how⟩ := ih world'
      refine ⟨last, events ++ others, by rw [seen', seen, List.append_assoc], ?_⟩
      rcases how with ⟨⟨values, give, none_⟩, passed'⟩ | ⟨stops, ended⟩
      · refine .inl ⟨⟨_, .cons ends give, ?_⟩, passed.more passed'⟩
        cases values with
        | nil => rfl
        | cons => simpa [Language.Forms.last] using none_
      · exact .inr ⟨.later (.cons ends .nil) stops, ended.next passed⟩
    · exact ⟨_, events, seen, .inr ⟨(ends.stops nofun).here, ended.of_more⟩⟩

/-- The variables the program makes before its first question. -/
abbrev variables_made : Nat := 2
/-- The program's statements past the variables it makes. -/
abbrev says : Form := .block (exported.statements.drop variables_made)
def answers : List Bool := [true, true, false, true, true, true]
/-- What the statement at this place asks. -/
def question (place : Nat) : Form := match exported.statements[place]? with
  | some (.call _ [q]) => q
  | _ => .nothing
/-- What the program asks, and the answers. -/
def asks : List (Form × Bool) := answers.zipIdx.map fun (b, done) => (question (done + variables_made), b)
/-- What working out so many questions leaves. -/
def asked (kept : List Int) : Nat → State
  | 0 => fresh {}
  | done + 1 => (run (onMachine kept) 400 (asked kept done) (question (done + variables_made))).1
theorem says_is : says = .block (prints_all asks) := by computed
/-- A question answered as its forms run. -/
abbrev AnswerIs (kept : List Int) (done : Nat) (b : Bool) : Prop := ∀ world, run (onMachine kept) 400 ((asked kept done).on world) (question (done + variables_made)) = ((asked kept (done + 1)).on world, .value (.truth b))
theorem first_answered : AnswerIs kept 0 true := fun world => by computed
theorem second_answered : AnswerIs kept 1 true := fun world => by computed
theorem third_answered : AnswerIs kept 2 false := fun world => by computed
theorem fourth_answered : AnswerIs kept 3 true := fun world => by computed
theorem fifth_answered : AnswerIs kept 4 true := fun world => by computed
theorem sixth_answered : AnswerIs kept 5 true := fun world => by computed
theorem asks_answered : Answered kept (asked kept 0) asks :=
  .next first_answered (.next second_answered (.next third_answered (.next fourth_answered (.next fifth_answered (.next sixth_answered .none)))))
/-- The whole of what the program says: the answers, each on its line, or the first bytes of that and it ends. -/
theorem program_says (world : World) : ∃ last events outcome, Ends (onMachine kept) (fresh world) says last outcome ∧ last.world.seen = world.seen ++ events ∧ Said (answers.flatMap line) outcome events := by
  have : answers.flatMap line = lines asks := by computed
  rw [this]
  obtain ⟨last, events, seen, how⟩ := asks_answered.said world
  rw [says_is]
  rcases how with ⟨⟨values, give, none_⟩, passed⟩ | ⟨stops, ended⟩
  · exact ⟨last, events, _, none_ ▸ Ends.block give, seen, .inl ⟨rfl, passed⟩⟩
  · exact ⟨last, events, _, stops.block.ends, seen, .inr ⟨rfl, ended⟩⟩
rests_on program_says
end Language.Kernel
