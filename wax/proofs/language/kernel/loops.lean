/- A loop's rule: an invariant and a number that falls with each round. -/
import forms_meet
namespace Language.Forms
set_option maxRecDepth 100000

/-- What follows a round of a loop's body: the next round, or the loop's own ending. -/
def Rounds (more : State → Prop) (post : Post) : Post := fun outcome state => match outcome with
  | .value _ | .next => more state
  | .left => post (.value .nothing) state
  | ending => post ending state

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
      | false => exact ⟨_, _, .loop_done asked, goes.2 rfl⟩
      | true =>
        obtain ⟨mid, ending, ran, follows⟩ := does_meets body (goes.1 rfl)
        have again : (∃ less, less < rest ∧ kept less mid) → roundEnds ending = .inl true → Meets program (.loop condition body) state post := by
          rintro ⟨less, below, holds⟩ is
          obtain ⟨after, outcome, ends, is_post⟩ := ih less below mid holds
          exact ⟨after, outcome, .loop_round asked ran (by rw [is]; exact ends), is_post⟩
        cases ending with
        | value | next => exact again follows rfl
        | left => exact ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
        | _ => exact ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
    | _ => exact goes.elim
end Language.Forms
