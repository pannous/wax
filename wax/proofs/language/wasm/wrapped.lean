/- A function that calls another, or tries it: where the inner one ends without a value or traps, so does the outer one, in the same store. `main` is one
   that tries the program and says what was raised and not caught. -/
import joining
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false

/-- Each finished call of the function at this place, begun in this store, ends without a value in a store like `gone`, or traps in one like `stopped`. -/
structure Goes (s : store) (address : funcaddr) (gone stopped : store → Prop) : Prop where
  ends : ∀ {d own type final outcome}, d ≤ 2 ^ 62 →
    Within d (s, own) [.REF_FUNC_ADDR address] [.CALL_REF type] final outcome → outcome = .values [] ∧ gone final.1 ∨ outcome = .trap ∧ stopped final.1

/-- What calls a function and nothing more goes as that function does. -/
theorem Goes.call {s : store} {m : moduleinst} (goes : Goes s address gone stopped) (at_address : m.FUNCS[x.toNat]? = some address) (short : d ≤ 2 ^ 62)
    (h : Within d (s, ⟨locals, m⟩) [] [.CALL x] after outcome) : outcome = .values [] ∧ gone after.1 ∨ outcome = .trap ∧ stopped after.1 :=
  let ⟨_, h⟩ := call_reference at_address h
  goes.ends short h
/-- A function that takes and gives nothing goes as its body does. -/
theorem goes_as {s : store} {m : moduleinst} (coded : Coded s.FUNCS m x 0 0 declared code) (at_address : m.FUNCS[x.toNat]? = some address)
    (body : ∀ {d locals after outcome}, d ≤ 2 ^ 62 → Within d (s, ⟨locals, m⟩) [] code after outcome → (outcome = .values [] ∨ outcome = .returned []) ∧ gone after.1 ∨ outcome = .trap ∧ stopped after.1) :
    Goes s address gone stopped := by
  refine ⟨fun {d own type final outcome} short h => ?_⟩
  obtain ⟨address', callee, takes, gives, place, locals, there, found, rfl, typed, none_, nothing, code_known, _⟩ := coded
  cases at_address.symm.trans there
  obtain ⟨lower, between, inside, less, ends, fallen, valued, _⟩ := reference_ends (under := []) (arguments := []) found typed code_known (by simp [none_]) (by simpa [vals_to_instrs] using h)
  rcases body (by omega) ends with ⟨is, held⟩ | ⟨is, held⟩
  · obtain ⟨rfl, rfl⟩ := ends_done (valued [] (by simp [nothing]) (is.imp (by simp [pushed, vals_to_instrs, ·]) fun is => ⟨[], by simp [pushed, vals_to_instrs, is]⟩))
    exact .inl ⟨by simp [pushed, vals_to_instrs], held⟩
  · obtain ⟨rfl, rfl⟩ := fallen (.inl is)
    exact .inr ⟨is, held⟩
theorem Goes.wrapped {s : store} {m : moduleinst} (goes : Goes s address gone stopped) (at_address : m.FUNCS[x.toNat]? = some address) (coded : Coded s.FUNCS m y 0 0 declared [.CALL x])
    (there : m.FUNCS[y.toNat]? = some outer) : Goes s outer gone stopped :=
  goes_as coded there fun short h => (goes.call at_address short h).imp (.imp .inl id) id
/-- And so does a function that tries the call, for nothing is raised in it. -/
theorem Goes.tried {s : store} {m : moduleinst} (goes : Goes s address gone stopped) (at_address : m.FUNCS[x.toNat]? = some address)
    (coded : Coded s.FUNCS m y 0 0 declared (.BLOCK type [.TRY_TABLE type' catches [.CALL x], .RETURN] :: caught)) (there : m.FUNCS[y.toNat]? = some outer) : Goes s outer gone stopped := by
  refine goes_as coded there fun short h => ?_
  obtain ⟨d1, z1, inside, given, _, less1, h1, leaves1, rest1⟩ := open_block_ends h
  obtain ⟨d2, z2, inside2, given2, _, less2, h2, leaves2, rest2⟩ := try_ends h1
  obtain ⟨d3, z3, inside3, given3, less3, h3, leaves3, rest3⟩ := label_ends h2
  rcases goes.call at_address (by omega) h3 with ⟨rfl, held⟩ | ⟨rfl, held⟩
  · cases leaves3
    obtain ⟨rfl, rfl⟩ := ends_done rest3
    cases leaves2
    obtain ⟨rfl, rfl⟩ := ends_returned rest2
    cases leaves1
    obtain ⟨rfl, rfl⟩ := ends_returned rest1
    exact .inl ⟨.inr rfl, held⟩
  · cases leaves3
    obtain ⟨rfl, rfl⟩ := ends_trap rest3
    cases leaves2
    obtain ⟨rfl, rfl⟩ := ends_trap rest2
    cases leaves1
    obtain ⟨rfl, rfl⟩ := ends_trap rest1
    exact .inr ⟨rfl, held⟩
rests_on Goes.wrapped
rests_on Goes.tried
end Language.Wasm
