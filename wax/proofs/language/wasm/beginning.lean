/- The first statements of the program's loaded module: the runtime makes its variables, and what is left is a run of the program's own. -/
import program_loaded
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable (one other : funcinst)

/-! ### The first statements: the runtime makes its variables -/

/-- The function that runs the program's statements, and the first of these. -/
noncomputable def statementsPlace : Nat := (emitted.whole.exports.findSome? fun
  | ⟨name, .FUNC x⟩ => if name = "warp/start" then some x.toNat else none
  | _ => none).getD 0
noncomputable def beginning : func := (emitted.whole.funcs[statementsPlace - 2]?).getD ⟨0, [], []⟩
abbrev firsts : Form := .block (exported.statements.take 2)
noncomputable def opening : Option Read := reads (moduleOf exported module.runtime.places module.runtime.entries) [] beginning.locals.length .nothing 1000 false [] [] [firsts] beginning.body
omit [Hosted] in theorem opening_there : opening.isSome = true := by decide +kernel
noncomputable def begunRead : Read := opening.get opening_there
noncomputable def firstType : Ty := begunRead.1.headD .nothing
/-- The code of the function past them. -/
noncomputable def further : List instr := begunRead.2.2.drop (dropped firstType).length
theorem opening_is : opening = some ([firstType], begunRead.2.1, dropped firstType ++ further) := by computed
/-- What they leave: the lists of the big ints kept and of their places. -/
def variables (world : Language.Host.World) : State where
  world
  globals := [(shared% "kept_places", .object 1), (shared% "kept_bigs", .object 0)]
  objects := [.list [], .list []]
theorem firsts_give : Give Kernel.inWords { world } [firsts] (variables world) [.object 1] := ⟨40, by rfl⟩
theorem variables_number : Kernel.Runtime.Numbering (variables world) [] :=
  ⟨0, 1, [], [], rfl, rfl, rfl, rfl, rfl, fun _ _ is => (nomatch is), fun _ is => (nomatch is), .nil, .inl ⟨rfl, rfl⟩, by decide, ⟨fun _ is => (nomatch is)⟩⟩
theorem beginning_is : emitted.whole.funcs[statementsPlace - 2]? = some ⟨beginning.typeidx_, beginning.locals, beginning.body⟩ := by computed

/-- The other statements, and the reading of their code. -/
abbrev others : Form := .block (exported.statements.drop 2)
noncomputable def closing : Option Read := reads (moduleOf exported module.program.places module.program.entries) [] beginning.locals.length .nothing 1000 true [] [] [others] further
omit [Hosted] in theorem closing_there : closing.isSome = true := by decide +kernel
noncomputable def otherRead : Read := closing.get closing_there
theorem closing_is : closing = some ([otherRead.1.headD .nothing], otherRead.2.1, []) := by computed
theorem closing_fits : Ty.nothing.or_never (otherRead.1.headD .nothing) := by decide +kernel

/-- Each finished run of the function that runs the program's statements comes to what the forms of these do, begun with nothing made. -/
theorem statements_run (served : Served one other) {kept : List Int} (allowed : Layout.Allowed kept) (large : ∀ n ∈ module.program.places.large, n ∈ kept) {d : Nat} {address : funcaddr} {own : frame} {under rest : List instr} {type : typeuse} {final : _root_.Wasm.state} {outcome : Outcome} (short : d ≤ 2 ^ 62)
    (at_address : (left one other).2.FUNCS[statementsPlace]? = some address) (h : Within d ((left one other).1, own) (under ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome) :
    ∃ s : Memory, Returned (exported.within (.machine kept)) (programHeap one other kept) .nothing { world := first_world (left one other).1 (left one other).2 } others s own under rest d final outcome :=
  (begins one other).ran (left_is one other) types_written runtime_compiles (runtime_installed one other) ⟨rfl, rfl⟩ (runtime_half one other served) (x := statementsPlace) (of_decide_eq_true (by computed)) beginning_is (by computed) opening_is firsts_give variables_number
    (compiles_carries program_compiles (program_installed one other) (loaded_serves one other served allowed large)) closing_is closing_fits short at_address h
rests_on statements_run
end Language.Wasm
