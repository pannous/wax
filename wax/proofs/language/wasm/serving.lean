/- A loaded module whose heap serves the program in it: what its start leaves, its helpers and the runtime that keeps its big ints, each told by equations a kernel computes. -/
import helper_code
import equating
namespace Language.Wasm
open _root_.Wasm
variable [Hosted] {module : module_} {imported : Nat} {s : store} {m : moduleinst}

/-- One half of a loaded module: its types, what it calls of the host, and its helpers. -/
structure HalfTold (s : store) (m : moduleinst) (module : module_) (imported : Nat) (places : Places) : Prop where
  shapes : shapes_written (written_types module.types) places = true
  outward : Layout.Outward s.FUNCS m places
  raising : ∀ place ∈ places.raise, Layout.Raising s.FUNCS m s place
  catching : Layout.Catching m places
  refusing : Layout.Refusing places
  spelled : places.spelling = some places.texting
  joining : ∀ place ∈ places.join, Joiner module imported places place
  telling : ∀ place ∈ places.tells, Speller module imported places place
theorem HalfTold.joined {places : Places} (told : HalfTold s m module imported places) (is : Installation s m module imported) : Layout.Joined s.FUNCS m places := fun _ member => ⟨_, told.spelled, (told.joining _ member).joining is⟩

/-- The loaded module: a program and the runtime it keeps its big ints with, whose functions are these entries. -/
structure Serving (s : store) (m : moduleinst) (module : module_) (imported : Nat) (program runtime : Places) (entries : List Entry) : Prop where
  installs : Installation s m module imported
  begins : Begins s m program runtime
  own : HalfTold s m module imported program
  runs : HalfTold s m module imported runtime
  installed : Installed s.FUNCS m entries
  compiled : compiles Language.Forms.exported runtime entries = true
  alone : runtime.equal = [] ∧ runtime.digits = []
  answered : Layout.Answered program runtime entries
  digits : ∀ place ∈ program.digits, Layout.DigitsRead runtime entries place
  spellable : ∀ n ∈ program.large, Spellable n.natAbs
  compares : ∀ place ∈ program.equal, Layout.Compares s.FUNCS m (moduleOf Language.Forms.exported runtime entries) place
namespace Serving
variable {program runtime : Places} {entries : List Entry} (serving : Serving s m module imported program runtime entries)
include serving
theorem half (numbers : serving.begins.layout.Numbers serving.begins.mine serving.begins.other s.FUNCS s.fresh) : serving.begins.layout.Half numbers m program :=
  serving.begins.half serving.own.outward numbers serving.installs.typed serving.own.shapes serving.own.raising serving.own.catching serving.own.refusing (serving.own.joined serving.installs) fun _ is => (serving.own.telling _ is).telling serving.installs
theorem other_half (numbers : serving.begins.layout.Numbers serving.begins.other serving.begins.mine s.FUNCS s.fresh.turned) : serving.begins.layout.Half numbers m runtime :=
  serving.begins.other_half serving.runs.outward numbers serving.installs.typed serving.runs.shapes serving.runs.raising serving.runs.catching serving.runs.refusing (serving.runs.joined serving.installs) fun _ is => (serving.runs.telling _ is).telling serving.installs
/-- The heap of the program in it, on a machine that keeps these ints past a word. -/
abbrev heap (kept : List Int) : Heap s.FUNCS := serving.begins.layout.heap (Layout.machine (first := s.fresh) (functions := s.FUNCS) kept serving.begins.apart)
/-- It has all that the program's functions ask of a heap. -/
theorem serves {kept : List Int} (allowed : Layout.Allowed kept) (large : ∀ n ∈ program.large, n ∈ kept) : (serving.heap kept).Serves m program (.machine kept) :=
  Layout.program_serves allowed serving.begins.apart serving.compiled serving.installed serving.alone serving.answered (serving.other_half _) (serving.half _) (fun place is => ⟨serving.digits place is, fun n member => ⟨large n member, serving.spellable n member⟩⟩) serving.compares
end Serving
rests_on Serving.serves
end Language.Wasm
