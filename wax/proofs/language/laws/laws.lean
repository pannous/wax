/- The functions of laws.wax, and the library's they call: each run that ends in a value gives the value of the kernel's own function. -/
import agrees
open Language.Forms Language.Kernel
open Wax (toInt truth)
namespace Language.Defined
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
operations
agree "+ (int, int) -> int"
agree "- (int, int) -> int"
agree "* (int, int) -> int"
agree "< (int, int) -> bool"
agree "== (int, int) -> bool"
shows "Tree"
agree "mirrored (Tree) -> Tree"
agree "sum (Tree) -> int"
agree "grown (Tree, int) -> Tree"

/-- Mirrored twice, a tree is the one it was: said of any two calls that end, by the law `mirrored_twice` of the program. -/
theorem mirrored_back {tree : wax "Tree"} {start between after : State} {first second : Value} (one : Runs exported start (key% "mirrored (Tree) -> Tree") [value tree] between (.value first))
    (two : Runs exported between (key% "mirrored (Tree) -> Tree") [first] after (.value second)) : second = value tree ∧ after = start := by
  obtain ⟨is, rfl⟩ := Agrees.runs (fun depth => agreed.«mirrored (Tree) -> Tree» depth tree) one
  cases is
  obtain ⟨is, rfl⟩ := Agrees.runs (fun depth => agreed.«mirrored (Tree) -> Tree» depth _) two
  cases is
  exact ⟨congrArg value ((wax "mirrored_twice") tree), rfl⟩
rests_on mirrored_back
shows "Expression"
agree "value (Expression) -> int"
agree "negated (Expression) -> Expression"
agree "simplified (Expression) -> Expression"
end Language.Defined
