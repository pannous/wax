/- A counted loop: each round by itself, what follows the loop apart from it. -/
import compared
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- `Rounds` as a round's proof gets to see it: one thing, not taken apart while the round's forms are worked out. -/
def Round (more : State → Prop) (post : Post) : Post := Rounds more post
theorem on_round {more : State → Prop} {post : Post} {value : Value} {state : State} : Round more post (.value value) state ↔ more state := .rfl
theorem on_round_given {more : State → Prop} {post : Post} {value : Value} {state : State} : Round more post (.given value) state ↔ post (.given value) state := .rfl
theorem limit_apart (key : String) : (key = limitOf key) = False ∧ (limitOf key = key) = False := by
  have : key ≠ limitOf key := fun same => by have := congrArg String.length same; simp [limitOf, String.length_append] at this
  exact ⟨eq_false this, eq_false this.symm⟩
theorem on_value_same (post : Post) : Post.onValue (fun value state => post (.value value) state) post = post := by funext outcome state; cases outcome <;> rfl
/-- A counted loop does its body once for each place below the limit, from 0, where the program compares and counts such ints. `held done` is what stands after
    so many rounds; a round may also leave the loop or give a result, which then is what the loop comes to. -/
theorem Meets.counts {program : Program} {key : String} {body : Form} {state : State} {post : Post} (held : Nat → State → Prop) (count : Nat)
    (compares : ∀ (done : Nat) now, done ≤ count → now.read key = some (.int done) → now.read (limitOf key) = some (.int count) →
      does program (.prim "int.lt" [.name key, .name (limitOf key)]) now fun outcome after => outcome = .value (.truth (done < count)) ∧ after = now)
    (advances : ∀ (done : Nat) now post, done < count → now.read key = some (.int done) → does program body (now.write key (.int (done + 1))) post →
      does program (.block [.set key (.prim "int.add" [.name key, .number 1]), body]) now post)
    (round : ∀ (done : Nat) now, done < count → held done now → does program body (now.write key (.int (done + 1))) (Round (fun after => held (done + 1) after ∧ after.read key = some (.int (done + 1)) ∧ after.read (limitOf key) = now.read (limitOf key)) post))
    (start : held 0 (state.counting key count)) (ends : ∀ now, held count now → post (.value .nothing) now) :
    Meets program (counted key body) (state.counting key count) post := by
  have all : ∀ rest done now, rest + done = count → held done now → now.read key = some (.int done) → now.read (limitOf key) = some (.int count) → Meets program (counted key body) now post := by
    intro rest
    induction rest with
    | zero =>
      intro done now whole holds at_ limit
      rcases does_meets _ (compares done now (by omega) at_ limit) with far | ⟨after, outcome, asked, rfl, rfl⟩
      · exact .inl (far.outer fun _ => far_asked)
      rw [decide_eq_false (by omega)] at asked
      exact .inr ⟨_, _, .loop_done asked, ends _ (by rwa [show count = done by omega])⟩
    | succ rest ih =>
      intro done now whole holds at_ limit
      rcases does_meets _ (compares done now (by omega) at_ limit) with far | ⟨after, outcome, asked, rfl, rfl⟩
      · exact .inl (far.outer fun _ => far_asked)
      rw [decide_eq_true (by omega)] at asked
      rcases does_meets _ (advances done after _ (by omega) at_ (round done after (by omega) holds)) with far | ⟨mid, ending, ran, follows⟩
      · exact .inl (far.outer fun depth => far_round (asked.at_depth depth))
      cases ending with
      | value | next =>
        obtain ⟨next, there, still⟩ := follows
        rcases ih (done + 1) mid (by omega) next there (still.trans limit) with far | ⟨last, outcome, ends, is_post⟩
        · exact .inl (far.outer fun depth => far_next (asked.at_depth depth) (ran.at_depth depth) rfl)
        exact .inr ⟨last, outcome, .loop_round asked ran (by simp only [roundEnds]; exact ends), is_post⟩
      | left => exact .inr ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
      | _ => exact .inr ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
  exact all count 0 _ (by omega) start (by simp [State.counting, read_write]) (by simp [State.counting, read_write, limit_apart])
/-- A counted loop of the program where an int may be of any size. -/
theorem Meets.each {key : String} {body : Form} {state : State} {post : Post} {limit : Int} (held : Nat → State → Prop) (count : Nat) (is : limit = count)
    (round : ∀ (done : Nat) now, done < count → held done now → does exported body (now.write key (.int (done + 1))) (Round (fun after => held (done + 1) after ∧ after.read key = some (.int (done + 1)) ∧ after.read (limitOf key) = now.read (limitOf key)) post))
    (start : held 0 (state.counting key count)) (ends : ∀ now, held count now → post (.value .nothing) now) :
    exported.counts limit ∧ Meets exported (counted key body) (state.counting key limit) post := by
  subst is
  refine ⟨⟨by simp only [leastLimit]; omega, nofun⟩, Meets.counts held count ?_ ?_ round start ends⟩
  · intro done now _ at_ limit; round_does [at_, limit]
  · intro done now post _ at_ goes
    round_does [at_]
    exact Eq.mp (congrArg _ (on_value_same _).symm) goes
/-- Reads of variables just written. -/
syntax "reads" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| reads [$more,*]) => `(tactic| simp [read_write, read_objects, locals_read, limitOf, List.lookup, State.counting, $more,*])
  | `(tactic| reads) => `(tactic| reads [])
end Language.Kernel
