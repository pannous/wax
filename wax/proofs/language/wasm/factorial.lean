/- The whole slice, read after a program's exported forms and its own module: a call of factorial's emitted code, from
   outside, gives the factorial the kernel reasons about. -/
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Slice Wax
compiled_functions module "factorial.mod.wasm"

theorem factorial_compiles : compiles exported module.slow module.entries = true := by decide +kernel
rests_on factorial_compiles

/-- Where the module puts factorial, and its type. -/
noncomputable abbrev factorialPlace : Signature := ((module.entries.lookup factorialKey).map (·.1)).getD ⟨0, [], .nothing⟩

variable {functions : Array funcinst} {m : moduleinst} {address : funcaddr} {words : List val} {start stop : config} {result : result}

theorem factorial_in_wasm {heap : Heap functions} {s : store} (n : Int) (installed : Installed functions m module.entries)
    (slow_right : ∀ row, heap.Slow m row (module.slow row)) (at_address : m.FUNCS[factorialPlace.place.toNat]? = some address)
    (ready : heap.ready s) (argument : StandAll heap s [.int] [.int n] words)
    (invoked : Invoke_ s address words.reverse start) (run : Steps start stop) (final : stop.2 = result_to_instrs result) :
    result = .TRAP ∨ ∃ answer, result = .VALS answer ∧ Stands heap stop.1.1 .int (.int (whole (factorial (ofWhole n)))) answer := by
  have known : (moduleOf exported module.slow module.entries).functions factorialKey = some factorialPlace := by decide +kernel
  have takes : factorialPlace.takes = [.int] := by decide +kernel
  have gives : factorialPlace.gives = .int := by decide +kernel
  rcases compiled_right (compiles_carries factorial_compiles installed slow_right) known at_address ready (takes ▸ argument) invoked run final
    with same | ⟨value, answer, means, same, stands⟩
  · exact .inl same
  · cases runs_once means (factorial_runs n)
    exact .inr ⟨answer, same, gives ▸ stands⟩
rests_on factorial_in_wasm
end Language.Wasm
