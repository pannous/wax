/- A counted loop in the machine's words alone. -/
import sums
import rounds
namespace Language.Kernel.Runtime
open Language.Forms
set_option maxRecDepth 100000

/-- A counted loop does its body once for each place below the limit, from 0. `held done` is what stands after so many rounds;
    a round may also leave the loop or give a result, which then is what the loop comes to. -/
theorem _root_.Language.Kernel.Meets.count {key : String} {body : Form} {state : State} {post : Post} {limit : Int} (held : Nat → State → Prop) (count : Nat) (is : limit = count) (few : count < 2 ^ 61)
    (round : ∀ done now, done < count → held done now → does inWords body (now.write key (.int (done + 1))) (Round (fun after => held (done + 1) after ∧ after.read key = some (.int (done + 1)) ∧ after.read (limitOf key) = now.read (limitOf key)) post))
    (start : held 0 (state.counting key limit)) (ends : ∀ now, held count now → post (.value .nothing) now) :
    inWords.counts limit ∧ Meets inWords (counted key body) (state.counting key limit) post := by
  subst is
  refine ⟨⟨by simp only [leastLimit]; omega, fun _ => small⟩, Meets.counts held count ?_ ?_ round start ends⟩
  · intro done now _ at_ limit; limbs_do [at_, limit]
  · intro done now post _ at_ goes
    limbs_do [at_]
    exact Eq.mp (congrArg _ (on_value_same _).symm) goes
theorem _root_.Language.Kernel.Bounded.more {limbs : List Nat} (h : Bounded limbs) {limb : Nat} (low : limb < 1000000000) : Bounded (limbs ++ [limb]) := by
  intro l is; rcases List.mem_append.mp is with is | is
  · exact h l is
  · simp at is; omega
end Language.Kernel.Runtime
