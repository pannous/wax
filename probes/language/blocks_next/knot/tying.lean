/- The kernel's computing, typing and comparing, each resting on the others one call less deep. -/
import equalled
import eliminated
import firing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
variable {world : World}

theorem eliminates_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Eliminates world depth :=
  eliminated_is depth whole less (fun below under => case_computed below whole (less.under (Nat.le_of_lt under))) fun below under => case_standing below whole (less.under (Nat.le_of_lt under))
theorem unfolds_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Step (key% "unfolded (Checker, Term) -> Term?") world depth :=
  unfolded_is depth whole fun below under => shortcut_fired_is whole below (less.under (Nat.le_of_lt under))
theorem folds_comes (whole : world.Whole) (depth : Nat) (less : Below world depth) : Folds world depth := fun h shares hx fits =>
  computed_folded_is depth (fun below under => eliminates_comes whole below (less.under (Nat.le_of_lt under))) (fun below under => field_of_comes below whole (less.under (Nat.le_of_lt under))) h shares hx fits
/-- What typing a term comes to. -/
abbrev Judges (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
  Calls (checking depth) (key% "type_of (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Types world term))
/-- Where every rule gives a term its type, the kernel computes, types and compares as its rules say, however deep it goes. -/
theorem kernel_comes (whole : world.Whole) (judges : ∀ depth, Below world depth → Judges world depth) (depth : Nat) : Kernel world depth := by
  induction depth using Nat.strongRecOn with
  | _ depth less =>
  have less : Below world depth := less
  exact {
    computed := fun h shares hx fits => computed_is depth whole (fun below under => eliminates_comes whole below (less.under (Nat.le_of_lt under))) (fun below under => field_of_comes below whole (less.under (Nat.le_of_lt under)))
      (fun below under => shortcut_fired_is whole below (less.under (Nat.le_of_lt under))) h shares hx fits
    typed := judges depth less
    equal := fun h shares hx hy fits fits' => equal_comes whole depth less (fun below under => folds_comes whole below (less.under (Nat.le_of_lt under))) (fun below under => unfolds_comes whole below (less.under (Nat.le_of_lt under))) h shares hx hy fits fits' }
rests_on kernel_comes
end Language.Kernel
