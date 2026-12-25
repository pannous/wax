/- The kernel's own functions on terms in their emitted wasm: what the theorems about their forms say, said of a finished run. -/
import named
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
compiled_functions module "terms.mod.wasm"

theorem terms_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on terms_compile

/-- Where the module puts `level_same`, and its type. -/
noncomputable abbrev levelSamePlace : Signature := ((module.entries.lookup (key% "level_same (Level, Level) -> bool")).map (·.1)).getD ⟨0, [], .nothing⟩

variable {steps : Nat} {functions : Array funcinst} {m : moduleinst} {address : funcaddr} {words : List val} {start stop : config} {result : result}

/-- A call of `level_same`'s emitted code answers whether the two levels are one, for all levels. -/
theorem level_same_in_wasm {heap : Heap functions} {s : store} (a b : Level) (installed : Installed functions m module.entries)
    (serves : heap.Serves m module.places) (at_address : m.FUNCS[levelSamePlace.place.toNat]? = some address)
    (ready : heap.ready s) {before : State} (objects : Held heap before.objects s) (arguments : StandAll heap s [.enum "Level", .enum "Level"] [a.held, b.held] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ answer, result = .VALS answer ∧ Stands heap stop.1.1 .truth (.truth (a = b)) answer := by
  have known : (moduleOf exported module.places module.entries).functions (key% "level_same (Level, Level) -> bool") = some levelSamePlace := by decide +kernel
  have takes : levelSamePlace.takes = [.enum "Level", .enum "Level"] := by decide +kernel
  have gives : levelSamePlace.gives = .truth := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries terms_compile installed serves) known at_address ready objects (takes ▸ arguments) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (level_same_is a b).run
  have answers := (answers (by simp)).2
  cases answers with | value stands => exact ⟨_, rfl, gives ▸ stands⟩
rests_on level_same_in_wasm
end Language.Wasm
