/- The whole slice, read after a program's exported forms and its own module: a call of factorial's emitted code, from
   outside, gives the factorial the kernel reasons about. -/
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Slice Wax
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "factorial.mod.wasm"

theorem factorial_compiles : compiles exported module.places module.entries = true := by decide +kernel
rests_on factorial_compiles

/-- Where the module puts factorial, and its type. -/
noncomputable abbrev factorialPlace : Signature := ((module.entries.lookup factorialKey).map (·.1)).getD ⟨0, [], .nothing⟩

variable {steps : Nat} {functions : Array funcinst} {m : moduleinst} {address : funcaddr} {words : List val} {start stop : config} {result : result}

/-- A finished call of factorial's emitted code gives the kernel's own factorial, for every int where the
    machine has room for the numbers up to it and their factorials: each a word's, or below 2 ^ 2 ^ 30 and among those it keeps. -/
theorem factorial_in_wasm {heap : Heap functions} {s : Memory} (n : Int) {kept : List Int} (room : Climbs (Fits kept) n) (installed : Installed functions m module.entries)
    (serves : heap.Serves m module.places (.machine kept)) (at_address : m.FUNCS[factorialPlace.place.toNat]? = some address)
    (ready : heap.ready s) {before : State} (objects : Held heap before.objects before.globals before.world s) (argument : StandAll heap s [.int] [.int n] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ (after : Memory) (answer : List val), stop.1.1 = after ∧ result = .VALS answer ∧ Stands heap after .int (.int (whole (factorial (ofWhole n)))) answer := by
  have known : factorialPlace ∈ (moduleOf exported module.places module.entries).functions factorialKey := by decide +kernel
  have takes : factorialPlace.takes = [.int] := by decide +kernel
  have gives : factorialPlace.gives = .int := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries factorial_compiles installed serves) known at_address ready objects (takes ▸ argument) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (factorial_runs (program := exported.within (.machine kept)) ⟨rfl, nofun⟩ before n fun k least most => ⟨fun | _, rfl => (room k least most).1, fun | _, rfl => (room k least most).2⟩)
  obtain ⟨_, is, _, _, answers⟩ := answers (by simp)
  cases answers with | value stands => exact ⟨_, _, is, rfl, gives ▸ stands⟩
rests_on factorial_in_wasm
end Language.Wasm
