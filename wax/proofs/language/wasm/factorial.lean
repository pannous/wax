/- The whole slice, read after a program's exported forms and its own module: a call of factorial's emitted code, from
   outside, gives the factorial the kernel reasons about. -/
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Slice Wax
compiled_functions module "factorial.mod.wasm"

theorem factorial_compiles : compiles exported module.places module.entries = true := by decide +kernel
rests_on factorial_compiles

/-- Where the module puts factorial, and its type. -/
noncomputable abbrev factorialPlace : Signature := ((module.entries.lookup factorialKey).map (·.1)).getD ⟨0, [], .nothing⟩

variable {steps : Nat} {functions : Array funcinst} {m : moduleinst} {address : funcaddr} {words : List val} {start stop : config} {result : result}

theorem factorial_in_wasm {heap : Heap functions} {s : store} (n : Int) (installed : Installed functions m module.entries)
    (serves : heap.Serves m module.places) (at_address : m.FUNCS[factorialPlace.place.toNat]? = some address)
    (ready : heap.ready s) {before : State} (objects : Held heap before.objects s) (argument : StandAll heap s [.int] [.int n] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ answer, result = .VALS answer ∧ Stands heap stop.1.1 .int (.int (whole (factorial (ofWhole n)))) answer := by
  have known : (moduleOf exported module.places module.entries).functions factorialKey = some factorialPlace := by decide +kernel
  have takes : factorialPlace.takes = [.int] := by decide +kernel
  have gives : factorialPlace.gives = .int := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries factorial_compiles installed serves) known at_address ready objects (takes ▸ argument) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (factorial_runs before n)
  have answers := (answers (by simp)).2
  cases answers with | value stands => exact ⟨_, rfl, gives ▸ stands⟩
rests_on factorial_in_wasm
end Language.Wasm
