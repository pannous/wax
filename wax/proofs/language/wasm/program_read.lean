/- A whole program read from its emitted wasm: that each function's code is what its forms compile to, that the runtime beside it answers for what
   passes a word, and what a finished call gives. The program is the one whose forms the folder holds, its wasm beside them. -/
import loaded
import finished
import program_parts
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_by_parts program_compiles : module.program of 32
rests_on program_compiles
/-- The functions that keep and compute the ints past a word, which are wax too, compiled into the same module. -/
theorem runtime_compiles : compiles exported module.runtime.places module.runtime.entries = true :=
  compiles_in_parts 1 (by decide) runtime_compiles_looks (by decide +kernel) (one_part_more (fun _ below => absurd below (Nat.not_lt_zero _)) (by decide +kernel))
rests_on runtime_compiles
/-- Where the module puts the runtime's function for a row. -/
noncomputable abbrev slowPlace (row : Row) : Signature := (((Layout.carried row).bind (module.runtime.entries.lookup ·)).map (·.1)).getD ⟨0, [], .nothing⟩
/-- Each slow word of the program is one of them. -/
theorem program_answered : Layout.Answered module.program.places module.runtime.places module.runtime.entries := by
  have all : ∀ row ∈ [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder], (Layout.carried row).any (fun key => decide (slowPlace row ∈ (moduleOf exported module.runtime.places module.runtime.entries).functions key)) = true ∧
      module.program.places.slow row = [(slowPlace row).place] ∧ (slowPlace row).takes = [.int, .int] ∧ (slowPlace row).gives = if row.compares then .truth else .int := by decide +kernel
  intro row plain place among
  obtain ⟨known, one, rest⟩ := all row (by cases row <;> first | cases plain; done | simp)
  cases is : Layout.carried row with
  | none => rw [is] at known; cases known
  | some key => rw [is] at known; exact ⟨key, slowPlace row, rfl, of_decide_eq_true known, (List.mem_singleton.mp (one ▸ among)).symm, rest⟩
/-- Where the module puts the runtime's reading of a number's digits. -/
noncomputable abbrev digitsPlace : Signature := ((module.runtime.entries.lookup (key% "int_of_digits (text) -> int")).map (·.1)).getD ⟨0, [], .nothing⟩
/-- A number past a word that the program writes is read from its digits by that function, and has at most 63 of them. -/
theorem program_spelled : (∀ place ∈ module.program.places.digits, Layout.DigitsRead module.runtime.places module.runtime.entries place) ∧ ∀ n ∈ module.program.places.large, Spellable n.natAbs := by
  obtain ⟨known, place, takes, gives, few⟩ : digitsPlace ∈ (moduleOf exported module.runtime.places module.runtime.entries).functions (key% "int_of_digits (text) -> int") ∧ module.program.places.digits = [digitsPlace.place] ∧
    digitsPlace.takes = [.text] ∧ digitsPlace.gives = .int ∧ ∀ n ∈ module.program.places.large, Spellable n.natAbs := by decide +kernel
  exact ⟨fun _ is => ⟨digitsPlace, known, (List.mem_singleton.mp (place ▸ is)).symm, takes, gives⟩, few⟩
theorem program_refusing : Layout.Refusing module.program.places ∧ Layout.Refusing module.runtime.places :=
  ⟨Layout.refusing_from (by decide +kernel), Layout.refusing_from (by decide +kernel)⟩
/-- So what these functions ask of a heap, the loaded module's own has: the ints past a word are the ones its runtime keeps, those the program writes among them. -/
theorem program_serves {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {m : moduleinst} {kept : List Int} (allowed : Layout.Allowed kept) (apart : ∀ address, mine.has address → ¬ other.has address)
    (installed : Installed functions m module.runtime.entries) (runs : layout.Half (Layout.runtime (mine := mine) (other := other) (functions := functions) (first := first)) m module.runtime.places)
    (own : layout.Half (Layout.machine (first := first) (functions := functions) kept apart) m module.program.places)
    (large : ∀ n ∈ module.program.places.large, n ∈ kept)
    (compares : ∀ place ∈ module.program.places.equal, Layout.Compares functions m (moduleOf exported module.runtime.places module.runtime.entries) place) :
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
end Language.Wasm
