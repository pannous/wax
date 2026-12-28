/- A whole program read from its emitted wasm: that each function's code is what its forms compile to, that the runtime beside it answers for what
   passes a word, and what a finished call gives. The program is the one whose forms the folder holds, its wasm beside them. -/
import decoded
import loaded
import finished
import terms_forms
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "program.mod.wasm"

compiled_by_parts program_compiles : module.program
rests_on program_compiles
/-- The functions that keep and compute the ints past a word, which are wax too, compiled into the same module. -/
theorem runtime_compiles : compiles exported module.runtime.places module.runtime.entries = true := by decide +kernel
rests_on runtime_compiles
/-- Where the module puts the runtime's function for a row. -/
noncomputable abbrev slowPlace (row : Row) : Signature := (((Layout.carried row).bind (module.runtime.entries.lookup ·)).map (·.1)).getD ⟨0, [], .nothing⟩
/-- Each slow word of the program is one of them. -/
theorem program_answered : Layout.Answered module.program.places module.runtime.places module.runtime.entries := by
  have all : ∀ row ∈ [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder], (Layout.carried row).any (fun key => decide (slowPlace row ∈ (moduleOf exported module.runtime.places module.runtime.entries).functions key)) = true ∧
      (slowPlace row).place = module.program.places.slow row ∧ (slowPlace row).takes = [.int, .int] ∧ (slowPlace row).gives = if row.compares then .truth else .int := by decide +kernel
  intro row plain
  obtain ⟨known, rest⟩ := all row (by cases row <;> first | cases plain; done | simp)
  cases is : Layout.carried row with
  | none => rw [is] at known; cases known
  | some key => rw [is] at known; exact ⟨key, slowPlace row, rfl, of_decide_eq_true known, rest⟩
/-- Where the module puts the runtime's reading of a number's digits. -/
noncomputable abbrev digitsPlace : Signature := ((module.runtime.entries.lookup (key% "int_of_digits (text) -> int")).map (·.1)).getD ⟨0, [], .nothing⟩
/-- A number past a word that the program writes is read from its digits by that function, and has at most 63 of them. -/
theorem program_spelled : (∀ place, module.program.places.digits = some place → Layout.DigitsRead module.runtime.places module.runtime.entries place) ∧ ∀ n ∈ module.program.places.large, Spellable n.natAbs := by
  obtain ⟨known, place, takes, gives, few⟩ : digitsPlace ∈ (moduleOf exported module.runtime.places module.runtime.entries).functions (key% "int_of_digits (text) -> int") ∧ module.program.places.digits = some digitsPlace.place ∧
    digitsPlace.takes = [.text] ∧ digitsPlace.gives = .int ∧ ∀ n ∈ module.program.places.large, Spellable n.natAbs := by decide +kernel
  exact ⟨fun _ is => ⟨digitsPlace, known, Option.some.inj (place.symm.trans is), takes, gives⟩, few⟩
theorem program_refusing : Layout.Refusing module.program.places ∧ Layout.Refusing module.runtime.places :=
  ⟨Layout.refusing_from (by decide +kernel), Layout.refusing_from (by decide +kernel)⟩
/-- So what these functions ask of a heap, the loaded module's own has: the ints past a word are the ones its runtime keeps, those the program writes among them. -/
theorem program_serves {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {m : moduleinst} {kept : List Int} (allowed : Layout.Allowed kept) (apart : ∀ address, mine.has address → ¬ other.has address)
    (installed : Installed functions m module.runtime.entries) (runs : layout.Half (Layout.runtime (mine := mine) (other := other) (functions := functions) (first := first)) m module.runtime.places)
    (own : layout.Half (Layout.machine (first := first) (functions := functions) kept apart) m module.program.places)
    (large : ∀ n ∈ module.program.places.large, n ∈ kept)
    (compares : ∀ place, module.program.places.equal = some place → Layout.Compares functions m (moduleOf exported module.runtime.places module.runtime.entries) place) :
    (layout.heap (Layout.machine (first := first) (functions := functions) kept apart)).Serves m module.program.places (.machine kept) :=
  Layout.program_serves allowed apart runtime_compiles installed ⟨rfl, rfl⟩ program_answered runs own (fun place is => ⟨program_spelled.1 place is, fun n member => ⟨large n member, program_spelled.2 n member⟩⟩) compares
rests_on program_answered
rests_on program_spelled
rests_on program_serves
rests_on program_refusing

/-- The module's own function of this key: its place, that its code is what its forms compile to, and a finished call of it. -/
noncomputable abbrev placeOf (key : String) : Signature := placeAmong module.program.entries key
abbrev Emitted (key : String) (takes : List Ty) (gives : Ty) : Prop := EmittedAmong exported module.program.places module.program.entries key takes gives
abbrev Finished {functions : Array funcinst} : Heap functions → moduleinst → List Int → State → String → List Ty → List Value → config → _root_.Wasm.result → Prop := FinishedAmong module.program.places module.program.entries

variable {functions : Array funcinst} {m : moduleinst} {stop : config} {result : result} {kept : List Int} {heap : Heap functions} {before : State} {key : String} {takes : List Ty} {given : Ty} {values : List Value}

/-- The call gave a value that holds so, in a store whose objects are the ones before and new ones; or its run needs more room than a machine has: an int of 2 ^ 30 bits, a list as long. -/
def Gave (heap : Heap functions) (kept : List Int) (before : State) (key : String) (given : Ty) (values : List Value) (stop : config) (result : _root_.Wasm.result) (holds : List Object → Value → Prop) : Prop :=
  Cramped exported kept before key values ∨
  ∃ (after : Memory) (more : List Object) (value : Value) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals before.world after ∧ result = .VALS answer ∧
    holds (before.objects ++ more) value ∧ Stands heap after given value answer
/-- A finished call of emitted code gives what its forms give. -/
theorem new_in_wasm {holds : List Object → Value → Prop} (gives : Calls exported key values before (New before holds)) (emitted : Emitted key takes given) (call : Finished heap m kept before key takes values stop result) :
    Gave heap kept before key given values stop result holds := by
  obtain ⟨installed, serves, _, _, _, _, _, at_address, ready, objects, arguments, invoked, run, short, final⟩ := call
  obtain ⟨known, rfl, rfl⟩ := emitted
  have whole := compiled_whole (program := exported) rfl (compiles_carries program_compiles installed serves) known at_address ready objects arguments invoked run short final
  refine whole.imp id ?_
  intro ⟨_, ending, means, _, is, _, held, answers⟩
  obtain ⟨_, _, _, defined, fits, ends, ended, value, more, is_value, is_after, holds⟩ := gives.ends
  have runs := runs_of_ends defined fits ends ended
  rw [is_after] at holds; rw [is_value, is_after] at runs
  obtain ⟨rfl, rfl⟩ := runs_once means runs
  cases answers with | value stands => exact ⟨_, more, value, _, is, held, rfl, holds, stands⟩
end Language.Wasm
