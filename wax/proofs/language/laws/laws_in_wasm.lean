/- A program's laws said of the code it is emitted as: a call that gives an answer gives the value of the kernel's own function. -/
import decoded
import finished
import laws
namespace Language.Defined
open _root_.Wasm Language.Forms Language.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
variable {program : Program} {places : Places} {entries : List Entry} {functions : Array funcinst} {m : moduleinst} {stop : config} {kept : List Int} {heap : Heap functions}
  {before : State} {key : String} {takes : List Ty} {gives : Ty} {values : List Value} {given : Value} {answer : List val}

/-- What an answer of the emitted code is to be: this value, standing in a store that is still the state's; or the machine had no room. -/
def Answers (heap : Heap functions) (kept : List Int) (before : State) (key : String) (gives : Ty) (values : List Value) (given : Value) (stop : config) (answer : List val) : Prop :=
  Cramped exported kept before key values ∨ ∃ now : Memory, stop.1.1 = now ∧ Held heap before.objects before.globals before.world now ∧ Stands heap now gives given answer
/-- A function that agrees with the kernel's is emitted as code that does. -/
theorem Agrees.answers (agrees : ∀ depth, Agrees depth key values given) (check : compiles exported places entries = true) (emitted : EmittedAmong exported places entries key takes gives)
    (call : FinishedAmong places entries heap m kept before key takes values stop (.VALS answer)) : Answers heap kept before key gives values given stop answer :=
  (call.leaves (holds := fun after value => value = given ∧ after = before) rfl check emitted fun run => Agrees.runs agrees run).imp id
    fun ⟨_, _, now, ⟨is, same⟩, left, held, stands⟩ => by subst is same; exact ⟨now, left, held, stands⟩
rests_on Agrees.answers

compiled_functions module "laws.mod.wasm"
theorem laws_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on laws_compile

noncomputable abbrev mirroredKey : String := key% "mirrored (Tree) -> Tree"
noncomputable abbrev treeType : Ty := (placeAmong module.entries mirroredKey).gives
theorem mirrored_emitted : EmittedAmong exported module.places module.entries mirroredKey [treeType] treeType := by decide +kernel
/-- The emitted code of `mirrored`, called on a tree and then on its answer, gives the tree back: the law `mirrored_twice` of the program, said of the machine's own words. -/
theorem mirrored_back_in_wasm {tree : wax "Tree"} {between after : config} {first second : List val}
    (one : FinishedAmong module.places module.entries heap m kept before mirroredKey [treeType] [value tree] between (.VALS first))
    (two : ∀ given (now : Memory), between.1.1 = now → Stands heap now treeType given first → FinishedAmong module.places module.entries heap m kept before mirroredKey [treeType] [given] after (.VALS second)) :
    (∃ tree, Cramped exported kept before mirroredKey [value (α := wax "Tree") tree]) ∨ ∃ now : Memory, after.1.1 = now ∧ Stands heap now treeType (value tree) second := by
  rcases Agrees.answers (fun depth => agreed.«mirrored (Tree) -> Tree» depth tree) laws_compile mirrored_emitted one with cramped | ⟨now, left, _, stands⟩
  · exact .inl ⟨_, cramped⟩
  rcases Agrees.answers (fun depth => agreed.«mirrored (Tree) -> Tree» depth _) laws_compile mirrored_emitted (two _ now left stands) with cramped | ⟨now, left, _, stands⟩
  · exact .inl ⟨_, cramped⟩
  exact .inr ⟨now, left, (congrArg value ((wax "mirrored_twice") tree)) ▸ stands⟩
rests_on mirrored_back_in_wasm
end Language.Defined
