/- A counted loop in the machine's words alone: each round by itself, what follows the loop apart from it. -/
import sums
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- `Rounds` as a round's proof gets to see it: one thing, not taken apart while the round's forms are worked out. -/
def Round (more : State → Prop) (post : Post) : Post := Rounds more post
theorem limit_apart (key : String) : (key = limitOf key) = False ∧ (limitOf key = key) = False := by
  have : key ≠ limitOf key := fun same => by have := congrArg String.length same; simp [limitOf, String.length_append] at this
  exact ⟨eq_false this, eq_false this.symm⟩
theorem on_value_same (post : Post) : Post.onValue (fun value state => post (.value value) state) post = post := by funext outcome state; cases outcome <;> rfl
/-- A counted loop does its body once for each place below the limit, from 0. `held done` is what stands after so many rounds;
    a round may also leave the loop or give a result, which then is what the loop comes to. -/
theorem Meets.count {key : String} {body : Form} {state : State} {post : Post} {limit : Int} (held : Nat → State → Prop) (count : Nat) (is : limit = count) (few : count < 2 ^ 61)
    (round : ∀ done now, done < count → held done now → does inWords body (now.write key (.int (done + 1))) (Round (fun after => held (done + 1) after ∧ after.read key = some (.int (done + 1)) ∧ after.read (limitOf key) = now.read (limitOf key)) post))
    (start : held 0 (state.counting key limit)) (ends : ∀ now, held count now → post (.value .nothing) now) :
    inWords.counts limit ∧ Meets inWords (counted key body) (state.counting key limit) post := by
  subst is
  refine ⟨⟨by simp only [leastLimit]; omega, fun _ => small⟩, ?_⟩
  have all : ∀ rest done now, rest + done = count → held done now → now.read key = some (.int done) → now.read (limitOf key) = some (.int count) → Meets inWords (counted key body) now post := by
    intro rest
    induction rest with
    | zero =>
      intro done now whole holds at_ limit
      obtain ⟨after, outcome, asked, rfl, rfl⟩ := does_meets (program := inWords) (.prim "int.lt" [.name key, .name (limitOf key)]) (state := now) (post := fun outcome after => outcome = .value (.truth false) ∧ after = now) (by
        limbs_do [at_, limit]; omega)
      exact ⟨_, _, .loop_done asked, ends _ (by rwa [show count = done by omega])⟩
    | succ rest ih =>
      intro done now whole holds at_ limit
      obtain ⟨after, outcome, asked, rfl, rfl⟩ := does_meets (program := inWords) (.prim "int.lt" [.name key, .name (limitOf key)]) (state := now) (post := fun outcome after => outcome = .value (.truth true) ∧ after = now) (by
        limbs_do [at_, limit]; omega)
      obtain ⟨mid, ending, ran, follows⟩ := does_meets (program := inWords) (.block [.set key (.prim "int.add" [.name key, .number 1]), body]) (state := after) (post := Round (fun after => held (done + 1) after ∧ after.read key = some (.int (done + 1)) ∧ after.read (limitOf key) = some (.int count)) post) (by
        limbs_do [at_]
        have := round done after (by omega) holds
        rw [limit] at this
        exact Eq.mp (congrArg _ (on_value_same _).symm) this)
      cases ending with
      | value | next =>
        obtain ⟨next, there, still⟩ := follows
        obtain ⟨last, outcome, ends, is_post⟩ := ih (done + 1) mid (by omega) next there still
        exact ⟨last, outcome, .loop_round asked ran (by simp only [roundEnds]; exact ends), is_post⟩
      | left => exact ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
      | _ => exact ⟨mid, _, .loop_round asked ran (by simp only [roundEnds]; simp), follows⟩
  exact all count 0 _ (by omega) start (by simp [State.counting, read_write]) (by simp [State.counting, read_write, limit_apart])
/-- Reads of variables just written. -/
syntax "reads" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| reads [$more,*]) => `(tactic| simp [read_write, read_objects, locals_read, limitOf, List.lookup, $more,*])
  | `(tactic| reads) => `(tactic| reads [])
theorem Bounded.more {limbs : List Nat} (h : Bounded limbs) {limb : Nat} (low : limb < 1000000000) : Bounded (limbs ++ [limb]) := by
  intro l is; rcases List.mem_append.mp is with is | is
  · exact h l is
  · simp at is; omega
end Language.Kernel
