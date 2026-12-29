/- The program terms.wax from its bytes to what the host sees of it: loaded, started and run, it passes on its answers. -/
import beginning
import printed
import wrapped
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Host
variable [Hosted]
set_option maxRecDepth 100000

/-- The store of a program that has passed all these bytes on to its host, and nothing else, since it stood in this store. -/
def Shown (since : store) (bytes : List UInt8) (now : store) : Prop := ∃ events : List Event, now.DATAS = since.DATAS ++ (events.map noted).toArray ∧ Passed 1 bytes events
/-- The store of one that has passed the first of them on and then ended. -/
def Broken (since : store) (bytes : List UInt8) (now : store) : Prop := ∃ events : List Event, now.DATAS = since.DATAS ++ (events.map noted).toArray ∧ Kernel.Ended 1 bytes events
/-- What each finished call of a function shows of a program, where its run comes to what these forms do and they end by saying these bytes. -/
theorem goes_saying {program : Program} {functions : Array funcinst} {heap : Heap functions} {body : Form} {world : World} {bytes : List UInt8} {s : store} {address : funcaddr}
    (seen_there : ∀ {s' : Memory} {world'}, heap.outside s' world' → s'.DATAS = s.DATAS ++ (world'.seen.map noted).toArray)
    (says : ∃ last events outcome, Ends program { world } body last outcome ∧ last.world.seen = events ∧ Kernel.Said bytes outcome events)
    (returned : ∀ {d} {own : frame} {type final outcome}, d ≤ 2 ^ 62 → Within d (s, own) ([] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: []) final outcome → ∃ s, Returned program heap .nothing { world } body s own [] [] d final outcome) :
    Goes s address (Shown s bytes) (Broken s bytes) := by
  refine ⟨fun {d own type final outcome} short h => ?_⟩
  obtain ⟨_, state', s', ending, means, said⟩ := returned short h
  obtain ⟨last, events, outcome, ends', seen, how⟩ := says
  obtain ⟨rfl, rfl⟩ := ends_once means ends'
  rcases said with said | ⟨_, held, ended⟩
  · rcases how with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases said
  have shown := seen_there held.outside
  rw [seen] at shown
  rcases ended with ⟨value, given, is, stands, ended⟩ | ⟨there, fell⟩
  · obtain ⟨there, same⟩ := ends_done ended
    rcases how with ⟨rfl, passed⟩ | ⟨rfl, _⟩
    case inr => cases is
    cases is; cases stands
    exact .inl ⟨by simpa [pushed, vals_to_instrs] using same, events, by rw [there]; exact shown, passed⟩
  · rcases how with ⟨rfl, _⟩ | ⟨rfl, passed⟩
    · cases fell
    cases fell
    exact .inr ⟨rfl, events, by rw [there]; exact shown, passed⟩
/-- And so does its call from outside. -/
theorem Goes.outside {s : store} {address : funcaddr} {steps : Nat} {start stop : config} {result : result} (goes : Goes s address gone stopped) (invoked : Invoke_ s address [] start) (run : Takes steps start stop) (short : steps < 2 ^ 62)
    (final : stop.2 = result_to_instrs result) : result = .VALS [] ∧ gone stop.1.1 ∨ result = .TRAP ∧ stopped stop.1.1 := by
  have ends := ends_of_steps run final
  obtain ⟨_, _, _, _⟩ := invoked
  rcases goes.ends (d := steps + 1) (by omega) (values_within (given := [.REF_FUNC_ADDR address]) (rest := [.CALL_REF _]) (values_cons (by simp [instr_is_val]) values_nil) (by simpa [vals_to_instrs] using ends)) with ⟨is, held⟩ | ⟨is, held⟩
  · refine .inl ⟨?_, held⟩
    cases result with
    | VALS answer =>
      have same : vals_to_instrs answer.reverse = [] := Outcome.values.inj is
      rw [List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp same)]
    | _ => simp [Language.Wasm.finished] at is
  · refine .inr ⟨?_, held⟩
    cases result with
    | TRAP => rfl
    | _ => cases is

/-- What a loaded module's host has seen stands in the store after what its loading left there. -/
theorem Begins.seen {s : store} {m : moduleinst} {program runtime : Places} (begins : Begins s m program runtime) {functions : Array funcinst} {first : Memory} {mine other : begins.layout.Side} {numbers : begins.layout.Numbers mine other functions first} {s' : Memory} {world : World}
    (there : (begins.layout.heap numbers).outside s' world) : s'.DATAS = s.DATAS ++ (world.seen.map noted).toArray := there.seen

/-- What the program has to say: its answers, each on its line. -/
def answers : List UInt8 := Kernel.answers.flatMap Kernel.line
/-- The program writes no number past a word. -/
theorem large_none : module.program.places.large = [] := by decide +kernel
/-- Each finished call of the function that runs the program's statements, in the module as its loading leaves it, passes the answers on, or the first bytes of them and traps. -/
theorem statements_say {one other : funcinst} (served : Served one other) {address : funcaddr} (at_address : (left one other).2.FUNCS[statementsPlace]? = some address) :
    Goes (left one other).1 address (Shown (left one other).1 answers) (Broken (left one other).1 answers) := by
  have seen : ∀ {s' : Memory} {world'}, (programHeap one other []).outside s' world' → s'.DATAS = (left one other).1.DATAS ++ (world'.seen.map noted).toArray := (begins one other).seen
  have allowed : Layout.Allowed [] := ⟨by simp, nofun⟩
  exact goes_saying seen (Kernel.program_says (kept := []) (first_world (left one other).1 (left one other).2)) fun short h => statements_run one other served allowed (by rw [large_none]; nofun) (under := []) (rest := []) short at_address h
rests_on statements_say

/-! ### The function a host calls -/

/-- The module's `main`, the function it tries and the one that runs the statements. -/
noncomputable def mainPlace : funcidx := (emitted.whole.exports.findSome? fun
  | ⟨name, .FUNC x⟩ => if name = "main" then some x else none
  | _ => none).getD 0
noncomputable def mainFunction : func := (emitted.whole.funcs[mainPlace.toNat - 2]?).getD ⟨0, [], []⟩
noncomputable def triedPlace : funcidx := (mainFunction.body.findSome? fun | .BLOCK _ (.TRY_TABLE _ _ [.CALL x] :: _) => some x | _ => none).getD 0
noncomputable def triedFunction : func := (emitted.whole.funcs[triedPlace.toNat - 2]?).getD ⟨0, [], []⟩
noncomputable def startPlace : funcidx := UInt32.ofNat statementsPlace
noncomputable def mainType : blocktype := (mainFunction.body.findSome? fun | .BLOCK type _ => some type | _ => none).getD (._RESULT none)
noncomputable def tryRead : blocktype × List catch_ := (mainFunction.body.findSome? fun | .BLOCK _ (.TRY_TABLE type catches _ :: _) => some (type, catches) | _ => none).getD (._RESULT none, [])
theorem tried_is (one other : funcinst) : Coded (left one other).1.FUNCS (left one other).2 triedPlace 0 0 triedFunction.locals.length [.CALL startPlace] :=
  coded_from (left_is one other) types_written (place := triedFunction.typeidx_) (of_decide_eq_true (by computed)) (by computed) (by computed)
theorem main_is (one other : funcinst) : Coded (left one other).1.FUNCS (left one other).2 mainPlace 0 0 mainFunction.locals.length
    (.BLOCK mainType [.TRY_TABLE tryRead.1 tryRead.2 [.CALL triedPlace], .RETURN] :: mainFunction.body.drop 1) :=
  coded_from (left_is one other) types_written (place := mainFunction.typeidx_) (of_decide_eq_true (by computed)) (by computed) (by computed)
/-- Each finished call of the module's `main` from outside, the module as its loading leaves it: all answers passed on and no value, or the first bytes of them and a trap. -/
theorem main_says {one other : funcinst} (served : Served one other) {address : funcaddr} {steps : Nat} {start stop : config} {result : result} (at_address : (left one other).2.FUNCS[mainPlace.toNat]? = some address)
    (invoked : Invoke_ (left one other).1 address [] start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    result = .VALS [] ∧ Shown (left one other).1 answers stop.1.1 ∨ result = .TRAP ∧ Broken (left one other).1 answers stop.1.1 := by
  obtain ⟨tried, there⟩ : ∃ tried, (left one other).2.FUNCS[triedPlace.toNat]? = some tried := let ⟨tried, _, _, _, _, _, there, _⟩ := tried_is one other; ⟨tried, there⟩
  obtain ⟨statements, at_start⟩ : ∃ statements, (left one other).2.FUNCS[startPlace.toNat]? = some statements := ⟨statementsPlace, by computed⟩
  have same : startPlace.toNat = statementsPlace := by computed
  exact (((statements_say served (same ▸ at_start)).wrapped at_start (tried_is one other) there).tried there (main_is one other) at_address).outside invoked run short final
rests_on main_says
end Language.Wasm
