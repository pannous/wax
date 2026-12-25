/- The program terms.wax from its bytes to what the host sees of it: loaded, started and run, it passes on its three answers. -/
import beginning
import printed
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Host
variable [Hosted]
set_option maxRecDepth 100000

/-- What a finished call from outside shows of a program, where its run comes to what these forms do and they end by saying these bytes: the bytes on
    their way to the host, all of them, or the first and a trap. -/
theorem said_outside {program : Program} {functions : Array funcinst} {heap : Heap functions} {body : Form} {world : World} {bytes : List UInt8} {s : store} {before : Array datainst} {address : funcaddr} {steps : Nat} {start stop : config} {result : result}
    (seen_there : ∀ {s' : Memory} {world'}, heap.outside s' world' → s'.DATAS = before ++ (world'.seen.map noted).toArray)
    (says : ∃ last events outcome, Ends program { world } body last outcome ∧ last.world.seen = events ∧ Kernel.Said bytes outcome events)
    (returned : ∀ {own : frame} {type final outcome}, Within (steps + 1) (s, own) ([] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: []) final outcome → ∃ s, Returned program heap .nothing { world } body s own [] [] (steps + 1) final outcome)
    (invoked : Invoke_ s address [] start) (run : Takes steps start stop) (final : stop.2 = result_to_instrs result) :
    ∃ events : List Event, stop.1.1.DATAS = before ++ (events.map noted).toArray ∧ (result = .VALS [] ∧ Passed 1 bytes events ∨ result = .TRAP ∧ Kernel.Ended 1 bytes events) := by
  have ends := ends_of_steps run final
  obtain ⟨_, _, _, _⟩ := invoked
  obtain ⟨_, state', s', ending, means, said⟩ := returned (values_within (given := [.REF_FUNC_ADDR address]) (rest := [.CALL_REF _]) (values_cons (by simp [instr_is_val]) values_nil) (by simpa [vals_to_instrs] using ends))
  obtain ⟨last, events, outcome, ends', seen, how⟩ := says
  obtain ⟨rfl, rfl⟩ := ends_once means ends'
  rcases said with said | ⟨_, held, ended⟩
  · rcases how with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases said
  have shown := seen_there held.outside
  rw [seen] at shown
  refine ⟨events, ?_⟩
  rcases ended with ⟨value, given, is, stands, ended⟩ | ⟨there, fell⟩
  · obtain ⟨there, same⟩ := ends_done ended
    rcases how with ⟨rfl, passed⟩ | ⟨rfl, _⟩
    case inr => cases is
    cases is; cases stands
    refine ⟨by rw [there]; exact shown, .inl ⟨?_, passed⟩⟩
    cases result with
    | VALS answer =>
      have same : vals_to_instrs answer.reverse = pushed [] := Outcome.values.inj same
      have none := (List.map_inj_right fun _ _ => one_value).mp same
      rw [List.reverse_inj.mp none]
    | _ => simp [Language.Wasm.finished] at same
  · refine ⟨by rw [there]; exact shown, ?_⟩
    rcases how with ⟨rfl, _⟩ | ⟨rfl, passed⟩
    · cases fell
    refine .inr ⟨?_, passed⟩
    cases result with
    | TRAP => rfl
    | _ => cases fell

/-- What a loaded module's host has seen stands in the store after what its loading left there. -/
theorem Begins.seen {s : store} {m : moduleinst} {program runtime : Places} (begins : Begins s m program runtime) {functions : Array funcinst} {first : Memory} {mine other : begins.layout.Side} {numbers : begins.layout.Numbers mine other functions first} {s' : Memory} {world : World}
    (there : (begins.layout.heap numbers).outside s' world) : s'.DATAS = s.DATAS ++ (world.seen.map noted).toArray := there.seen

/-- What the program has to say: three answers, each on its line. -/
def answers : List UInt8 := Kernel.line true ++ (Kernel.line true ++ Kernel.line false)
/-- Each finished call of the function that runs the program's statements, in the module as its loading leaves it. -/
theorem statements_say {one other : funcinst} (served : Served one other) {address : funcaddr} {steps : Nat} {start stop : config} {result : result} (at_address : (left one other).2.FUNCS[statementsPlace]? = some address)
    (invoked : Invoke_ (left one other).1 address [] start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ events : List Event, stop.1.1.DATAS = (left one other).1.DATAS ++ (events.map noted).toArray ∧ (result = .VALS [] ∧ Passed 1 answers events ∨ result = .TRAP ∧ Kernel.Ended 1 answers events) := by
  have seen : ∀ {s' : Memory} {world'}, (programHeap one other []).outside s' world' → s'.DATAS = (left one other).1.DATAS ++ (world'.seen.map noted).toArray := (begins one other).seen
  have says := Kernel.program_says (kept := []) (first_world (left one other).1 (left one other).2)
  have allowed : Layout.Allowed [] := ⟨by simp, nofun⟩
  have returned := fun {own : frame} {type final outcome} => statements_run one other served allowed (d := steps + 1) (own := own) (under := []) (rest := []) (type := type) (final := final) (outcome := outcome) (by omega) at_address
  exact said_outside seen says returned invoked run final
rests_on statements_say
end Language.Wasm
