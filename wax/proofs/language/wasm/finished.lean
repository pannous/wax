/- A finished call, from outside, of a function a module emits: it leaves what its forms leave, and answers as they do. -/
import checks
import sound
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false

variable {program : Program} {left_out : List String} {places : Places} {entries : List Entry} {functions : Array funcinst} {m : moduleinst} {stop : config} {result : result} {kept : List Int} {heap : Heap functions}
  {before : State} {key : String} {takes : List Ty} {given : Ty} {values : List Value}

/-- Where these functions put the one of this key, and its type. -/
def placeAmong (entries : List Entry) (key : String) : Signature := ((entries.lookup key).map (·.1)).getD ⟨0, [], .nothing⟩
/-- Among them is one of this key whose code is what the program's forms compile to, of this type. -/
def EmittedAmong (program : Program) (places : Places) (entries : List Entry) (key : String) (takes : List Ty) (gives : Ty) : Prop :=
  placeAmong entries key ∈ (moduleOf program places entries).functions key ∧ (placeAmong entries key).takes = takes ∧ (placeAmong entries key).gives = gives
instance {gives : Ty} : Decidable (EmittedAmong program places entries key takes gives) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A call of the module's function of this key, from outside, on words that stand for these values, that came to its end in fewer than 2^62 steps, in whatever order they came:
    the module's functions stand in the store, whose objects and globals are the state's, and the heap serves them. -/
structure FinishedAmong (places : Places) (entries : List Entry) (heap : Heap functions) (m : moduleinst) (kept : List Int) (before : State) (key : String) (takes : List Ty) (values : List Value) (stop : config) (result : _root_.Wasm.result) : Prop where
  installed : Installed functions m entries
  serves : heap.Serves m places (.machine kept)
  came : ∃ (s : Memory) (address : funcaddr) (words : List val) (start : config) (steps : Nat), m.FUNCS[(placeAmong entries key).place.toNat]? = some address ∧ heap.ready s ∧ Held heap before.objects before.globals before.world s ∧
    StandAll heap s takes values words ∧ Invoke_ s address words.reverse start ∧ Takes steps start stop ∧ steps < 2 ^ 62 ∧ stop.2 = result_to_instrs result

/-- The run of these forms needs more room than a machine has: an int of 2 ^ 30 bits, a list as long. -/
def Cramped (program : Program) (kept : List Int) (before : State) (key : String) (values : List Value) : Prop := ∃ after, Runs (program.within (.machine kept)) before key values after (.stuck unsaid)
/-- It does what the program's forms do, or the machine had no room for it. Functions of the program whose code is not read may be left out: a call that comes to one of them is not said to do anything. -/
theorem FinishedAmong.does (whole : program.room = .endless) (check : compiles (program.without left_out) places entries = true) (emitted : EmittedAmong (program.without left_out) places entries key takes given)
    (call : FinishedAmong places entries heap m kept before key takes values stop result) :
    Cramped (program.without left_out) kept before key values ∨
    ∃ (after : State) (ending : Language.Forms.Outcome) (now : Memory), Runs program before key values after ending ∧ stop.1.1 = now ∧ Held heap after.objects after.globals after.world now ∧ Answered heap now given ending result := by
  obtain ⟨installed, serves, _, _, _, _, _, at_address, ready, objects, arguments, invoked, run, short, final⟩ := call
  obtain ⟨known, rfl, rfl⟩ := emitted
  exact (compiled_whole whole (compiles_carries check installed serves) known at_address ready objects arguments invoked run short final).imp id
    fun ⟨after, ending, means, _, is, _, held, answers⟩ => ⟨after, ending, _, means, is, held, answers⟩
rests_on FinishedAmong.does

/-- A call that gave an answer left a state and gave a value that hold so, and its store is that state's; or the machine had no room for it. -/
def Leaving (program : Program) (left_out : List String) (heap : Heap functions) (kept : List Int) (before : State) (key : String) (given : Ty) (values : List Value) (stop : config) (answer : List val) (holds : State → Value → Prop) : Prop :=
  Cramped (program.without left_out) kept before key values ∨
  ∃ (after : State) (value : Value) (now : Memory), holds after value ∧ stop.1.1 = now ∧ Held heap after.objects after.globals after.world now ∧ Stands heap now given value answer
/-- What each run of the forms that gives a value leaves, a finished call of the emitted code that gives an answer leaves. -/
theorem FinishedAmong.leaves {answer : List val} {holds : State → Value → Prop} (call : FinishedAmong places entries heap m kept before key takes values stop (.VALS answer)) (whole : program.room = .endless)
    (check : compiles (program.without left_out) places entries = true) (emitted : EmittedAmong (program.without left_out) places entries key takes given)
    (each : ∀ {after value}, Runs program before key values after (.value value) → holds after value) : Leaving program left_out heap kept before key given values stop answer holds :=
  (call.does whole check emitted).imp id fun ⟨after, _, _, runs, is, held, answers⟩ => by cases answers with | value stands => exact ⟨after, _, _, each runs, is, held, stands⟩
rests_on FinishedAmong.leaves
end Language.Wasm
