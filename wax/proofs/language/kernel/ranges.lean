/- A loop's rule: an invariant and a number that falls with each round. -/
import forms_meet
namespace Language.Forms
set_option maxRecDepth 100000

/-- What follows a round of a loop's body: the next round, or the loop's own ending. -/
def Rounds (more : State → Prop) (post : Post) : Post := fun outcome state => match outcome with
  | .value _ | .next => more state
  | .left => post (.value .nothing) state
  | ending => post ending state

theorem far_asked {program : Program} {condition body : Form} {state : State} {depth : Nat} (over : (run program depth state condition).2 = .deeper) : (run program (depth + 1) state (.loop condition body)).2 = .deeper := by
  simp only [run]; split <;> simp_all
theorem far_round {program : Program} {condition body : Form} {state between : State} {depth : Nat} (asked : run program depth state condition = (between, .value (.truth true)) ∨ (run program depth state condition).2 = .deeper)
    (over : (run program depth between body).2 = .deeper) : (run program (depth + 1) state (.loop condition body)).2 = .deeper := by
  rcases asked with asked | asked
  · simp only [run, asked, over, roundEnds]
  · simp only [run]; split <;> simp_all
theorem far_next {program : Program} {condition body : Form} {state between mid : State} {ending : Outcome} {depth : Nat} (asked : run program depth state condition = (between, .value (.truth true)) ∨ (run program depth state condition).2 = .deeper)
    (ran : run program depth between body = (mid, ending) ∨ (run program depth between body).2 = .deeper) (is : roundEnds ending = .inl true) (over : (run program depth mid (.loop condition body)).2 = .deeper) : (run program (depth + 1) state (.loop condition body)).2 = .deeper := by
  rcases asked with asked | asked
  · rcases ran with ran | ran
    · simp only [run, asked, ran, is]; exact over
    · simp only [run, asked, ran, roundEnds]
  · simp only [run]; split <;> simp_all

/-- A loop ends if something holds before each round and a number goes down with each. -/
theorem Meets.loop {program : Program} {condition body : Form} {post : Post} (kept : Nat → State → Prop)
    (round : ∀ rest state, kept rest state → does program condition state (.onValue (fun value state =>
      Chooses (does program body state (Rounds (fun state => ∃ less, less < rest ∧ kept less state) post)) (post (.value .nothing) state) value) post)) :
    ∀ rest state, kept rest state → Meets program (.loop condition body) state post := by
  intro rest
  induction rest using Nat.strongRecOn with
  | ind rest ih =>
    intro state holds
    refine (does_meets condition (round rest state holds)).after (fun value between asked goes => ?_) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
    cases value with
    | truth truth =>
      cases truth with
      | false => exact .inr ⟨_, _, .loop_done asked, goes.2 rfl⟩
      | true =>
        rcases does_meets body (goes.1 rfl) with far | ⟨mid, ending, ran, follows⟩
        · exact .inl (far.outer fun depth => far_round (asked.at_depth depth))
        have again : (∃ less, less < rest ∧ kept less mid) → roundEnds ending = .inl true → Meets program (.loop condition body) state post := by
          rintro ⟨less, below, holds⟩ is
          rcases ih less below mid holds with far | ⟨after, outcome, ends, is_post⟩
          · exact .inl (far.outer fun depth => far_next (asked.at_depth depth) (ran.at_depth depth) is)
          exact .inr ⟨after, outcome, .loop_round asked ran (by rw [is]; exact ends), is_post⟩
        cases ending with
        | value | next => exact again follows rfl
        | left => exact .inr ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
        | _ => exact .inr ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
    | _ => exact goes.elim
end Language.Forms
