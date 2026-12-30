/- A loaded module whose heap serves the program in it: what its start leaves, its helpers and the runtime that keeps its big ints, each told by equations a kernel computes. -/
import helper_code
import equating
namespace Language.Wasm
open _root_.Wasm
variable [Hosted] {module : module_} {imported : Nat} {s : store} {m : moduleinst}

namespace Layout
/-- Whether each slow word of the program is the runtime's function for that operation of ints, and each function that reads digits the runtime's reading of them. -/
def answers (runtime : Places) (entries : List Entry) (row : Row) (place : funcidx) : Bool := (carried row).any fun key =>
  ((moduleOf Language.Forms.exported runtime entries).functions key).any fun one => one.place == place && decide (one.takes = [.int, .int]) && decide (one.gives = if row.compares then .truth else .int)
theorem answers_from {runtime : Places} {entries : List Entry} {row : Row} {place : funcidx} (check : answers runtime entries row place = true) : DoesRow runtime entries row place := by
  obtain ⟨key, is, found⟩ := (Option.any_eq_true ..).mp check
  obtain ⟨one, known, same⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at same
  exact ⟨key, one, is, known, same.1.1, same.1.2, same.2⟩
def answered (module : module_) (imported : Nat) (program runtime : Places) (entries : List Entry) : Bool :=
  [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder].all fun row => (program.slow row).all (helping module imported 2 (answers runtime entries row))
theorem answered_from {module : module_} {imported : Nat} {program runtime : Places} {entries : List Entry} (check : answered module imported program runtime entries = true) :
    ∀ row : Row, row.bitwise = false → ∀ place ∈ program.slow row, Helping module imported 2 (DoesRow runtime entries row) place := fun row plain place among =>
  helping_from answers_from (List.all_eq_true.mp (List.all_eq_true.mp check row (by cases row <;> first | cases plain; done | simp)) place among)
def reads_digits (runtime : Places) (entries : List Entry) (place : funcidx) : Bool :=
  ((moduleOf Language.Forms.exported runtime entries).functions (key% "int_of_digits (text) -> int")).any fun one => one.place == place && decide (one.takes = [.text]) && decide (one.gives = .int)
theorem reads_digits_from {runtime : Places} {entries : List Entry} {place : funcidx} (check : reads_digits runtime entries place = true) : DigitsRead runtime entries place := by
  obtain ⟨one, known, same⟩ := List.any_eq_true.mp check
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at same
  exact ⟨one, known, same.1.1, same.1.2, same.2⟩
theorem digits_read_from {module : module_} {imported : Nat} {program runtime : Places} {entries : List Entry} (check : program.digits.all (helping module imported 1 (reads_digits runtime entries)) = true) :
    ∀ place ∈ program.digits, Helping module imported 1 (DigitsRead runtime entries) place := fun place among => helping_from reads_digits_from (List.all_eq_true.mp check place among)
/-- Such few and short ints a runtime may keep. -/
theorem allowed_short {kept : List Int} (check : (decide (kept.length < 2 ^ 29) && kept.all fun n => decide (n.natAbs * 1000000000 * 1000000000 < 1000000000 ^ 100)) = true) : Allowed kept := by
  have ⟨few, short⟩ := Bool.and_eq_true_iff.mp check
  exact ⟨of_decide_eq_true few, fun n among _ is =>
    Nat.lt_trans ((Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt is (of_decide_eq_true (List.all_eq_true.mp short n among)))) (by decide)⟩
end Layout

/-- One half of a loaded module: its types, what it calls of the host, and its helpers. -/
structure HalfTold (s : store) (m : moduleinst) (module : module_) (imported : Nat) (places : Places) : Prop where
  shapes : shapes_written (written_types module.types) places = true
  outward : Layout.Outward s.FUNCS m places
  raising : ∀ place ∈ places.raise, Layout.Raising s.FUNCS m s place
  catching : Layout.Catching m places
  refusing : Layout.Refusing places
  spelled : places.spelling = some places.texting
  joining : ∀ place ∈ places.join, Helping module imported 2 (Joiner module imported places) place
  telling : ∀ place ∈ places.tells, Helping module imported 1 (Speller module imported places) place
theorem HalfTold.joined {places : Places} (told : HalfTold s m module imported places) (is : Installation s m module imported) : Layout.Joined s.FUNCS m places := fun _ member =>
  let ⟨_, relayed, joiner⟩ := (told.joining _ member).relayed is; ⟨_, _, told.spelled, relayed, joiner.joining is⟩
theorem HalfTold.tells {places : Places} (told : HalfTold s m module imported places) (is : Installation s m module imported) : ∀ place ∈ places.tells, ∃ x, Relayed s.FUNCS m 1 place x ∧ Telling s.FUNCS m places x := fun _ member =>
  let ⟨_, relayed, speller⟩ := (told.telling _ member).relayed is; ⟨_, relayed, speller.telling is⟩

/-- The loaded module: a program and the runtime it keeps its big ints with, whose functions are these entries. -/
structure Serving (s : store) (m : moduleinst) (module : module_) (imported : Nat) (program runtime : Places) (entries : List Entry) : Prop where
  installs : Installation s m module imported
  begins : Begins s m program runtime
  own : HalfTold s m module imported program
  runs : HalfTold s m module imported runtime
  installed : Installed s.FUNCS m entries
  compiled : compiles Language.Forms.exported runtime entries = true
  alone : runtime.equal = [] ∧ runtime.digits = []
  answered : ∀ row : Row, row.bitwise = false → ∀ place ∈ program.slow row, Helping module imported 2 (Layout.DoesRow runtime entries row) place
  digits : ∀ place ∈ program.digits, Helping module imported 1 (Layout.DigitsRead runtime entries) place
  spellable : ∀ n ∈ program.large, Spellable n.natAbs
  compares : ∀ place ∈ program.equal, ∃ x, Relayed s.FUNCS m 2 place x ∧ Layout.Compares s.FUNCS m (moduleOf Language.Forms.exported runtime entries) x
namespace Serving
variable {program runtime : Places} {entries : List Entry} (serving : Serving s m module imported program runtime entries)
include serving
theorem half (numbers : serving.begins.layout.Numbers serving.begins.mine serving.begins.other s.FUNCS s.fresh) : serving.begins.layout.Half numbers m program :=
  serving.begins.half serving.own.outward numbers serving.installs.typed serving.own.shapes serving.own.raising serving.own.catching serving.own.refusing (serving.own.joined serving.installs) (serving.own.tells serving.installs)
theorem other_half (numbers : serving.begins.layout.Numbers serving.begins.other serving.begins.mine s.FUNCS s.fresh.turned) : serving.begins.layout.Half numbers m runtime :=
  serving.begins.other_half serving.runs.outward numbers serving.installs.typed serving.runs.shapes serving.runs.raising serving.runs.catching serving.runs.refusing (serving.runs.joined serving.installs) (serving.runs.tells serving.installs)
/-- The heap of the program in it, on a machine that keeps these ints past a word. -/
abbrev heap (kept : List Int) : Heap s.FUNCS := serving.begins.layout.heap (Layout.machine (first := s.fresh) (functions := s.FUNCS) kept serving.begins.apart)
/-- It has all that the program's functions ask of a heap. -/
theorem serves {kept : List Int} (allowed : Layout.Allowed kept) (large : ∀ n ∈ program.large, n ∈ kept) : (serving.heap kept).Serves m program (.machine kept) :=
  Layout.program_serves allowed serving.begins.apart serving.compiled serving.installed serving.alone (fun row plain place is => (serving.answered row plain place is).relayed serving.installs) (serving.other_half _) (serving.half _) (fun place is => (serving.digits place is).relayed serving.installs) (fun n member => ⟨large n member, serving.spellable n member⟩) serving.compares
end Serving
rests_on Layout.answered_from
rests_on Layout.digits_read_from
rests_on Serving.serves
end Language.Wasm
