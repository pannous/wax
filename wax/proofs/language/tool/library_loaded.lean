/- The types library as its host loads it: the instance every program and tool is linked with, and what the store holds once its start has run.
   The module is the file read whole, and each equation about it is computed by Lean's kernel. -/
import whole_module
import traced
import loading
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000

/- The functions the host has, the library's first and then a program's own, and those of them the library takes, which it takes and nothing else. -/
hosts_counted HOSTED LIBRARY_GIVEN "library.wasm" "verify.wasm"
def library_functions : List externaddr := (List.range LIBRARY_GIVEN).map .FUNC
whole_module library "library.wasm"
module_remains library.remains "library.wasm" of HOSTED

/- The host's functions, whichever they are. -/
variable (given : Nat → funcinst)
noncomputable abbrev library_host : store := hosted ((List.range HOSTED).map given)
theorem library_types : types_right library.whole.types = true := by computed
noncomputable def library_beginner : func := (library.whole.start_.bind fun start => library.whole.funcs[start.funcidx_.toNat - LIBRARY_GIVEN]?).getD ⟨0, [], []⟩
/-- The store once the library is loaded, and its instance there. -/
noncomputable abbrev library_left : store × moduleinst :=
  ((unseen_of (library_host given) library.whole library_functions).store (library_host given) library.whole library.remains, (unseen_of (library_host given) library.whole library_functions).module (library_host given) library.whole library_functions)
theorem library_left_is : leaves (library_host given) library.whole library_functions = some ((library_left given).1, (library_left given).2) :=
  leaves_traced (f := library_beginner) (tabled := library.remains.tabled) library_types (by computed) (by computed) (by computed) (by computed) (fun _ => by computed) (by computed) (of_decide_eq_true (by computed)) (fun _ => by computed)
    (fun _ => rfl) (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by computed) (by computed) (by computed)
rests_on library_left_is
theorem library_installs : Installation (library_left given).1 (library_left given).2 library.whole LIBRARY_GIVEN := leaves_installs (library_left_is given) library_types
rests_on library_installs
end Language.Wasm
