/- What a function that calls itself does whenever a call of it ends: its contract is assumed of the calls inside, no measure falls. -/
import ranges
import names
namespace Language.Forms
variable {program : Program} {functions refusing : List String} {depth : Nat}

/-- The program, runs of these functions followed so deep: a proof about one of their calls says what it does if it is over by then. -/
def Program.followed (program : Program) (functions : List String) (depth : Nat) (refusing : List String := []) : Program := { program with reach := some ⟨depth, functions, refusing⟩ }

theorem run_followed (steps : Nat) : run (program.followed functions depth refusing) steps = run program steps := by
  induction steps with
  | zero => rfl
  | succ steps ih => funext state form; unfold run; rw [ih]; rfl

theorem ends_followed {state after : State} {form : Form} {outcome : Outcome} : Ends (program.followed functions depth refusing) state form after outcome ↔ Ends program state form after outcome := by
  simp only [Ends, run_followed]

/-- What the program's calls do they do however deep they are followed. -/
theorem Calls.followed {key : String} {values : List Value} {state : State} {post : Post} {held : List (String × Value)} (h : Calls program key values state post held) [Whole program] :
    Calls (program.followed functions depth refusing) key values state post held := by
  obtain ⟨function, after, outcome, known, fits, ends, rest⟩ := h.ends
  exact .inr ⟨function, after, outcome, known, fits, ends_followed.mpr ends, rest⟩

/-- The calls of every other function are those of the program. -/
theorem followed_calls {key : String} {values : List Value} {state : State} {post : Post} {held : List (String × Value)} (other : key ∉ functions) [Whole program] :
    Calls (program.followed functions depth refusing) key values state post held ↔ Calls program key values state post held := by
  constructor
  · rintro (⟨reach, _, is, inside, _⟩ | ⟨function, after, outcome, known, fits, ends, rest⟩)
    · cases is; exact absurd inside other
    · exact .inr ⟨function, after, outcome, known, fits, ends_followed.mp ends, rest⟩
  · exact fun h => h.followed

/-- A call at one depth, from its body with the calls inside at the depth before. -/
theorem Calls.of_inside {key : String} {function : Function} {values : List Value} {state : State} {post : Post} {held : List (String × Value)} (inside : key ∈ functions)
    (known : program.function key = some function) (fits : function.parameters.length = values.length)
    (h : ∀ before, depth = before + 1 → does (program.followed functions before refusing) function.body { state with locals := held ++ function.parameters.zip values }
      (fun outcome after => called outcome ≠ .deeper ∧ post (called outcome) { after with locals := state.locals })) : Calls (program.followed functions depth refusing) key values state post held := by
  cases depth with
  | zero => exact .inl ⟨_, function, rfl, inside, known, fits, rfl⟩
  | succ before =>
    rcases does_meets _ (h before rfl) with ⟨_, is, over⟩ | ⟨after, outcome, ends, ended, holds⟩
    · cases is; exact .inl ⟨_, function, rfl, inside, known, fits, by simpa only [run_followed, Nat.add_sub_cancel] using over⟩
    · exact .inr ⟨function, after, outcome, known, fits, ends_followed.mpr (ends_followed.mp ends), ended, holds⟩

/-- What holds of a call at every depth holds of each call that ends. -/
theorem Calls.finished {key : String} {values : List Value} {state after : State} {outcome : Outcome} {post : Post} (h : ∀ depth, Calls (program.followed functions depth refusing) key values state post)
    (runs : Runs program state key values after outcome) : post outcome after := by
  obtain ⟨ended, d, function, last, ending, known, fits, ran, rfl, rfl⟩ := runs
  have over : ending ≠ .deeper := fun is => ended (by rw [is]; rfl)
  rcases h (d + 1) with ⟨reach, function', is, _, known', _, far⟩ | ⟨function', after', outcome', known', _, ends, _, holds⟩
  · cases is; cases known.symm.trans known'
    simp only [run_followed, Nat.add_sub_cancel, List.nil_append, ran] at far
    exact absurd far over
  · cases known.symm.trans known'
    obtain ⟨rfl, rfl⟩ := (ends_followed.mp ends).same ⟨over, d, ran⟩
    exact holds

/-- A loop whose rounds keep something, followed no deeper than its program: it need not end. -/
theorem Meets.whenever {condition body : Form} {post : Post} (kept : State → Prop)
    (round : ∀ state, kept state → does (program.followed functions depth refusing) condition state (.onValue (fun value state =>
      Chooses (does (program.followed functions depth refusing) body state (Rounds kept post)) (post (.value .nothing) state) value) post)) :
    ∀ state, kept state → Meets (program.followed functions depth refusing) (.loop condition body) state post := by
  have all : ∀ steps, steps ≤ depth → ∀ state, kept state → (run (program.followed functions depth refusing) steps state (.loop condition body)).2 = .deeper ∨
      ∃ after outcome, Ends (program.followed functions depth refusing) state (.loop condition body) after outcome ∧ post outcome after := by
    intro steps
    induction steps with
    | zero => intro _ state _; exact .inl rfl
    | succ steps ih =>
      intro low state holds
      have deep {state : State} {form : Form} (h : Far (program.followed functions depth refusing) state form) : (run (program.followed functions depth refusing) steps state form).2 = .deeper := by
        obtain ⟨_, is, over⟩ := h; cases is
        exact still_deeper (more := depth - steps) (by rw [show steps + (depth - steps) = depth by omega]; exact over)
      rcases does_meets condition (round state holds) with far | ⟨between, answer, asked, goes⟩
      · exact .inl (far_asked (deep far))
      cases answer with
      | value value =>
        cases value with
        | truth truth =>
          cases truth with
          | false => exact .inr ⟨_, _, .loop_done asked, goes.2 rfl⟩
          | true =>
            rcases does_meets body (goes.1 rfl) with far | ⟨mid, ending, ran, follows⟩
            · exact .inl (far_round (asked.at_depth steps) (deep far))
            have again (holds : kept mid) (is : roundEnds ending = .inl true) : (run (program.followed functions depth refusing) (steps + 1) state (.loop condition body)).2 = .deeper ∨
                ∃ after outcome, Ends (program.followed functions depth refusing) state (.loop condition body) after outcome ∧ post outcome after := by
              rcases ih (by omega) mid holds with far | ⟨after, outcome, ends, is_post⟩
              · exact .inl (far_next (asked.at_depth steps) (ran.at_depth steps) is far)
              · exact .inr ⟨after, outcome, .loop_round asked ran (by rw [is]; exact ends), is_post⟩
            cases ending with
            | value | next => exact again follows rfl
            | left => exact .inr ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
            | _ => exact .inr ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
        | _ => exact goes.elim
      | _ =>
        obtain ⟨ended, d, ran⟩ := asked
        exact .inr ⟨between, _, ⟨ended, d + 1, by simp only [run]; simp only [ran]⟩, goes⟩
  intro state holds
  rcases all depth (Nat.le_refl _) state holds with far | is
  · exact .inl ⟨_, rfl, far⟩
  · exact .inr is
rests_on Calls.finished
rests_on Meets.whenever
/-- What a function does where it comes to a value; that it may fail, or go on for ever, is allowed. -/
def Right (gives : Value → State → Prop) : Post := fun outcome after => match outcome with
  | .value value => gives value after
  | .raised _ | .stopped _ | .stuck _ => True
  | _ => False
/-- The same said of its body, which may also return. -/
def Ending (gives : Value → State → Prop) (locals : List (String × Value)) : Post := fun outcome after => match outcome with
  | .value value | .given value => gives value { after with locals }
  | .deeper => False
  | _ => True
theorem Right.easy (gives : Value → State → Prop) : (Right gives).easy := by intro outcome state; cases outcome <;> simp [Outcome.fails, Right]
theorem Ending.easy (gives : Value → State → Prop) (locals : List (String × Value)) : (Ending gives locals).easy := by intro outcome state; cases outcome <;> simp [Outcome.fails, Ending]
theorem Post.onValue_easy {next : Value → State → Prop} {post : Post} (h : post.easy) : (Post.onValue next post).easy := by
  intro outcome state fails; cases outcome <;> first | exact h _ _ fails | exact fails.elim
theorem Rounds.easy {more : State → Prop} {post : Post} (h : post.easy) : (Rounds more post).easy := by
  intro outcome state fails; cases outcome <;> first | exact h _ _ fails | exact fails.elim
end Language.Forms
