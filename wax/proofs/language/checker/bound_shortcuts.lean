/- When a type may be the counts, two cases the int's, and when a function of two counts may be computed at once: the equations
   that fix it on every two counts (`fixing.lean`) are declared. The table is `shortcut_statements` of wax/kernel/numbers.wax. -/
import equality_shape
namespace Language.Kernel
set_option maxRecDepth 100000

/-- The type of values, `Sort(1)`. -/
def one_up : Level := .successor .zero
/-- What the equations are written in: the counts and the truths, the type of a truth and of an int, equality, the truths' recursor and the int's two cases. -/
structure Wording where
  counting : Counting
  truth : Term
  int : Term
  equality : Int
  split : Int
  natural : Term
  negative : Term
namespace Wording
variable (x : Wording)
/-- The two counts an equation speaks of. -/
def m : Term := .free 1
def n : Term := .free 2
def call (function a b : Term) : Term := .apply (.apply function a) b
def next (of : Term) : Term := .apply x.counting.successor of
/-- For every count that is named so. -/
def every (id : Int) (statement : Term) : Term := if 0 < (statement.enclosed id false 0).loose then .pi x.counting.number (statement.enclosed id false 0) else statement
/-- `left == right` in this type, for every m and n it names. -/
def equal (type left right : Term) : Term := x.every 1 (x.every 2 ((Term.constant x.equality [one_up]).applied [type, left, right]))
def counts (left right : Term) : Term := x.equal x.counting.number left right
def truths (left right : Term) : Term := x.equal x.truth left right
def ints (left right : Term) : Term := x.equal x.int left right
/-- A count by a truth. -/
def choice (at_no at_yes truth : Term) : Term := (Term.constant x.split [one_up]).applied [.lambda x.truth x.counting.number, at_no, at_yes, truth]
/-- The equations that fix `f`, the divisions' two functions `f` and `rest` together; `known` are the functions bound before. -/
def fixing (known : Shortcut → Term) (f rest : Term) : Shortcut → List Term :=
  let z := x.counting.zero
  let returns := call (known .equal) (x.next (call rest m n)) n
  let by_returns := fun g at_yes at_no => x.counts (call g (x.next m) n) (x.choice at_no at_yes returns)
  fun
  | .add => [x.counts (call f m z) m, x.counts (call f m (x.next n)) (x.next (call f m n))]
  | .subtract => [x.counts (call f m z) m, x.counts (call f z n) z, x.counts (call f (x.next m) (x.next n)) (call f m n)]
  | .multiply => [x.counts (call f m z) z, x.counts (call f m (x.next n)) (call (known .add) (call f m n) m)]
  | .power => [x.counts (call f m z) (x.next z), x.counts (call f m (x.next n)) (call (known .multiply) (call f m n) m)]
  | .equal => [x.truths (call f z z) x.counting.yes, x.truths (call f (x.next m) z) x.counting.no, x.truths (call f z (x.next n)) x.counting.no, x.truths (call f (x.next m) (x.next n)) (call f m n)]
  | .atMost => [x.truths (call f z n) x.counting.yes, x.truths (call f (x.next m) z) x.counting.no, x.truths (call f (x.next m) (x.next n)) (call f m n)]
  | .divide | .remainder => [x.counts (call f z n) z, by_returns f (x.next (call f m n)) (call f m n), x.counts (call rest z n) z, by_returns rest z (x.next (call rest m n))]
  | .difference => [x.ints (call f z z) (.apply x.natural z), x.ints (call f (x.next m) z) (.apply x.natural (x.next m)), x.ints (call f z (x.next n)) (.apply x.negative n), x.ints (call f (x.next m) (x.next n)) (call f m n)]
end Wording

/-- The functions the equations of a shortcut are written with. -/
def Shortcut.needs : Shortcut → List Shortcut
  | .multiply => [.add] | .power => [.multiply] | .divide | .remainder => [.equal] | _ => []
/-- The equations' words are the world's. -/
structure Wording.Of (x : Wording) (world : World) (known : Shortcut → Term) (kind : Shortcut) : Prop where
  counting : world.counting = some x.counting
  equality : ∃ block, world.block x.equality = some block ∧ block.Equates x.equality
  split : world.Chooses x.counting.no x.counting.yes x.split
  signs : kind = .difference → world.signs = some (x.natural, x.negative)
  known : ∀ one ∈ kind.needs, ∃ id levels, known one = .constant id levels ∧ world.shortcut id one
/-- A proposition of no level parameter that is declared: an axiom, or a law with its proof. -/
def World.States (world : World) (statement : Term) : Prop := ∃ id declared, world.declared id = some declared ∧ declared.levels = [] ∧ declared.type = statement
/-- These functions are fixed as this shortcut: the function itself, and for the divisions the remainder beside it. -/
def World.Fixes (world : World) (kind : Shortcut) (function beside : Int) : Prop :=
  ∃ x : Wording, ∃ known, x.Of world known kind ∧ ∀ statement ∈ x.fixing known (.constant function []) (.constant beside []) kind, world.States statement
/-- A function may be computed as this shortcut. -/
def World.Binds (world : World) (id : Int) : Shortcut → Prop
  | .remainder => ∃ quotient, world.Fixes .divide quotient id
  | kind => ∃ beside, world.Fixes kind id beside

/-- These are the counts: a type of its own with two cases, zero and what is next to a count; and the truths are the world's. -/
def Counting.Of (counting : Counting) (world : World) : Prop := ∃ number zero successor plain,
  counting.number = .constant number [] ∧ counting.zero = .constant zero [] ∧ counting.successor = .constant successor [] ∧ world.truths = some (counting.yes, counting.no) ∧
  world.block number = some ⟨[], 0, [⟨number, 0, [⟨zero, 0, counting.number⟩, ⟨successor, 1, .pi counting.number counting.number⟩]⟩], plain⟩
/-- These are the int's two cases, each of a count. -/
def World.Signed (world : World) (natural negative : Term) : Prop := ∃ counting int one two plain, world.counting = some counting ∧
  natural = .constant one [] ∧ negative = .constant two [] ∧ world.block int = some ⟨[], 0, [⟨int, 0, [⟨one, 1, .pi counting.number (.constant int [])⟩, ⟨two, 1, .pi counting.number (.constant int [])⟩]⟩], plain⟩
end Language.Kernel
