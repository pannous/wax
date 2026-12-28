/- The kernel's own functions on terms in their emitted wasm: what the theorems about their forms say, said of a finished run. -/
import loaded
import opened
import same
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]
set_option linter.unusedSectionVars false
compiled_functions module "terms.mod.wasm"

compiled_by_parts terms_compile : module.program
rests_on terms_compile
/-- The functions that keep and compute the ints past a word, which are wax too, compiled into the same module. -/
theorem runtime_compiles : compiles exported module.runtime.places module.runtime.entries = true := by decide +kernel
rests_on runtime_compiles
/-- Where the module puts the runtime's function for a row. -/
noncomputable abbrev slowPlace (row : Row) : Signature := (((Layout.carried row).bind (module.runtime.entries.lookup ·)).map (·.1)).getD ⟨0, [], .nothing⟩
/-- Each slow word of the program is one of them. -/
theorem terms_answered : Layout.Answered module.program.places module.runtime.places module.runtime.entries := by
  have all : ∀ row ∈ [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder], (Layout.carried row).any (fun key => decide (slowPlace row ∈ (moduleOf exported module.runtime.places module.runtime.entries).functions key)) = true ∧
      (slowPlace row).place = module.program.places.slow row ∧ (slowPlace row).takes = [.int, .int] ∧ (slowPlace row).gives = if row.compares then .truth else .int := by decide +kernel
  intro row plain
  obtain ⟨known, rest⟩ := all row (by cases row <;> first | cases plain; done | simp)
  cases is : Layout.carried row with
  | none => rw [is] at known; cases known
  | some key => rw [is] at known; exact ⟨key, slowPlace row, rfl, of_decide_eq_true known, rest⟩
/-- Where the module puts the runtime's reading of a number's digits. -/
noncomputable abbrev digitsPlace : Signature := ((module.runtime.entries.lookup (key% "int_of_digits (text) -> int")).map (·.1)).getD ⟨0, [], .nothing⟩
/-- A number past a word that the program writes is read from its digits by that function, and has at most 63 of them. -/
theorem terms_spelled : (∀ place, module.program.places.digits = some place → Layout.DigitsRead module.runtime.places module.runtime.entries place) ∧ ∀ n ∈ module.program.places.large, Spellable n.natAbs := by
  obtain ⟨known, place, takes, gives, few⟩ : digitsPlace ∈ (moduleOf exported module.runtime.places module.runtime.entries).functions (key% "int_of_digits (text) -> int") ∧ module.program.places.digits = some digitsPlace.place ∧
    digitsPlace.takes = [.text] ∧ digitsPlace.gives = .int ∧ ∀ n ∈ module.program.places.large, Spellable n.natAbs := by decide +kernel
  exact ⟨fun _ is => ⟨digitsPlace, known, Option.some.inj (place.symm.trans is), takes, gives⟩, few⟩
theorem terms_refusing : Layout.Refusing module.program.places ∧ Layout.Refusing module.runtime.places :=
  ⟨Layout.refusing_from (by decide +kernel), Layout.refusing_from (by decide +kernel)⟩
/-- So what these functions ask of a heap, the loaded module's own has: the ints past a word are the ones its runtime keeps, those the program writes among them. -/
theorem terms_serve {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {m : moduleinst} {kept : List Int} (allowed : Layout.Allowed kept) (apart : ∀ address, mine.has address → ¬ other.has address)
    (installed : Installed functions m module.runtime.entries) (runs : layout.Half (Layout.runtime (mine := mine) (other := other) (functions := functions) (first := first)) m module.runtime.places)
    (own : layout.Half (Layout.machine (first := first) (functions := functions) kept apart) m module.program.places)
    (large : ∀ n ∈ module.program.places.large, n ∈ kept)
    (compares : ∀ place, module.program.places.equal = some place → Layout.Compares functions m (moduleOf exported module.runtime.places module.runtime.entries) place) :
    (layout.heap (Layout.machine (first := first) (functions := functions) kept apart)).Serves m module.program.places (.machine kept) :=
  Layout.program_serves allowed apart runtime_compiles installed ⟨rfl, rfl⟩ terms_answered runs own (fun place is => ⟨terms_spelled.1 place is, fun n member => ⟨large n member, terms_spelled.2 n member⟩⟩) compares
rests_on terms_answered
rests_on terms_spelled
rests_on terms_serve
rests_on terms_refusing

/-- Where the module puts a function of this key, and its type. -/
noncomputable abbrev placeOf (key : String) : Signature := ((module.program.entries.lookup key).map (·.1)).getD ⟨0, [], .nothing⟩
/-- The module has a function of this key whose code is what its forms compile to, of this type. -/
def Emitted (key : String) (takes : List Ty) (gives : Ty) : Prop :=
  placeOf key ∈ (moduleOf exported module.program.places module.program.entries).functions key ∧ (placeOf key).takes = takes ∧ (placeOf key).gives = gives
noncomputable instance {key : String} {takes : List Ty} {gives : Ty} : Decidable (Emitted key takes gives) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {functions : Array funcinst} {m : moduleinst} {stop : config} {result : result} {kept : List Int} {heap : Heap functions} {before : State} {key : String} {takes : List Ty} {given : Ty} {values : List Value}

/-- A call of the module's function of this key, from outside, on words that stand for these values, that came to its end in fewer than 2^62 steps, in whatever order they came:
    the module's functions stand in the store, whose objects and globals are the state's, and the heap serves them. -/
structure Finished (heap : Heap functions) (m : moduleinst) (kept : List Int) (before : State) (key : String) (takes : List Ty) (values : List Value) (stop : config) (result : _root_.Wasm.result) : Prop where
  installed : Installed functions m module.program.entries
  serves : heap.Serves m module.program.places (.machine kept)
  came : ∃ (s : Memory) (address : funcaddr) (words : List val) (start : config) (steps : Nat), m.FUNCS[(placeOf key).place.toNat]? = some address ∧ heap.ready s ∧ Held heap before.objects before.globals before.world s ∧
    StandAll heap s takes values words ∧ Invoke_ s address words.reverse start ∧ Takes steps start stop ∧ steps < 2 ^ 62 ∧ stop.2 = result_to_instrs result

/-- A finished call of `level_same`'s emitted code answers whether the two levels are one, for all levels. -/
theorem level_same_in_wasm (a b : Level) (call : Finished heap m kept before (key% "level_same (Level, Level) -> bool") [.enum "Level", .enum "Level"] [a.held, b.held] stop result) :
    ∃ (after : Memory) (answer : List val), stop.1.1 = after ∧ result = .VALS answer ∧ Stands heap after .truth (.truth (a = b)) answer := by
  obtain ⟨installed, serves, _, _, _, _, _, at_address, ready, objects, arguments, invoked, run, short, final⟩ := call
  obtain ⟨known, takes, gives⟩ : Emitted (key% "level_same (Level, Level) -> bool") [.enum "Level", .enum "Level"] .truth := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries terms_compile installed serves) known at_address ready objects (takes ▸ arguments) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (level_same_on (room := .machine kept) a b).run
  obtain ⟨_, is, _, _, answers⟩ := answers (by simp)
  cases answers with | value stands => exact ⟨_, _, is, rfl, gives ▸ stands⟩
rests_on level_same_in_wasm

/-- The call gave a value that holds so, in a store whose objects are the ones before and new ones; or its run needs more room than a machine has: an int of 2 ^ 30 bits, a list as long. -/
def Gave (heap : Heap functions) (kept : List Int) (before : State) (key : String) (given : Ty) (values : List Value) (stop : config) (result : _root_.Wasm.result) (holds : List Object → Value → Prop) : Prop :=
  (∃ after, Runs (exported.within (.machine kept)) before key values after (.stuck unsaid)) ∨
  ∃ (after : Memory) (more : List Object) (value : Value) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals before.world after ∧ result = .VALS answer ∧
    holds (before.objects ++ more) value ∧ Stands heap after given value answer
/-- A finished call of emitted code gives what its forms give. -/
theorem new_in_wasm {holds : List Object → Value → Prop} (gives : Calls exported key values before (New before holds)) (emitted : Emitted key takes given) (call : Finished heap m kept before key takes values stop result) :
    Gave heap kept before key given values stop result holds := by
  obtain ⟨installed, serves, _, _, _, _, _, at_address, ready, objects, arguments, invoked, run, short, final⟩ := call
  obtain ⟨known, rfl, rfl⟩ := emitted
  have whole := compiled_all (program := exported) rfl (compiles_carries terms_compile installed serves) known at_address ready objects arguments invoked run short final
  refine whole.imp id ?_
  intro ⟨_, ending, means, _, is, _, held, answers⟩
  obtain ⟨_, _, _, defined, fits, ends, ended, value, more, is_value, is_after, holds⟩ := gives.ends
  have runs := runs_of_ends defined fits ends ended
  rw [is_after] at holds; rw [is_value, is_after] at runs
  obtain ⟨rfl, rfl⟩ := runs_once means runs
  cases answers with | value stands => exact ⟨_, more, value, _, is, held, rfl, holds, stands⟩
/-- The call gave this term. -/
abbrev GaveTerm (heap : Heap functions) (kept : List Int) (before : State) (key : String) (values : List Value) (stop : config) (result : _root_.Wasm.result) (term : Term) : Prop := Gave heap kept before key (.record "Term") values stop result (Kernel.Held · term)

variable {x y list names levels : Value} {term : Term}
abbrev aTerm : Ty := .record "Term"

abbrev placedAll : String := key% "placed_all (Term, int, list<Term>) -> Term"
/-- The kernel's emitted substitution: the term with each value in its variable's place, for every term, depth and list of values. -/
theorem placed_all_in_wasm {values : List Term} (depth : Nat) (holds : Kernel.Held before.objects term x) (holds_all : AllHeld before.objects values list)
    (call : Finished heap m kept before placedAll [aTerm, .int, .list aTerm] [x, .int depth, list] stop result) : GaveTerm heap kept before placedAll [x, .int depth, list] stop result (term.placed values depth) :=
  new_in_wasm (placed_all_is term depth _ rfl x before holds holds_all) (by decide +kernel) call

abbrev boundFrom : String := key% "bound_from (Term, int, int, bool) -> Term"
/-- The kernel's emitted abstraction: the term in which the binder's variable stands for each `Free` of this id, or each constant of it where asked. -/
theorem bound_from_in_wasm (depth : Nat) (id : Int) (constant : Bool) (holds : Kernel.Held before.objects term x)
    (call : Finished heap m kept before boundFrom [aTerm, .int, .int, .truth] [x, .int depth, .int id, .truth constant] stop result) :
    GaveTerm heap kept before boundFrom [x, .int depth, .int id, .truth constant] stop result (term.enclosed id constant depth) :=
  new_in_wasm (bound_from_is term depth _ rfl x before holds) (by decide +kernel) call

abbrev sameTerms : String := key% "same (Term, Term) -> bool"
/-- The kernel's emitted comparison of terms: a finished call of `same` that says yes was given one term twice. -/
theorem same_in_wasm (one other : Term) (holds : Kernel.Held before.objects one x) (holds_other : Kernel.Held before.objects other y) (call : Finished heap m kept before sameTerms [aTerm, aTerm] [x, y] stop result) :
    Gave heap kept before sameTerms .truth [x, y] stop result fun _ answer => ∃ yes : Bool, answer = .truth yes ∧ (yes = true → one = other) :=
  (new_in_wasm (same_is one other x y before holds holds_other) (by decide +kernel) call).imp id fun ⟨after, more, value, answer, is, held, answered, ⟨yes, says, said, _⟩, stands⟩ =>
    ⟨after, more, value, answer, is, held, answered, ⟨yes, says, said⟩, stands⟩

abbrev withLevels : String := key% "with_levels (Term, list<text>, list<Level>) -> Term"
/-- The kernel's emitted `with_levels`: the term with the levels for the parameters of these names, where there is a level for each. -/
theorem with_levels_in_wasm {called : List String} {given : List Level} (whole : called.length ≤ given.length) (holds : Kernel.Held before.objects term x) (holds_names : Items before.objects (called.map .text) names)
    (holds_levels : Items before.objects (given.map Level.held) levels) (call : Finished heap m kept before withLevels [aTerm, .list .text, .list (.enum "Level")] [x, names, levels] stop result) :
    GaveTerm heap kept before withLevels [x, names, levels] stop result (term.given called given) :=
  new_in_wasm (with_levels_is whole term x before holds holds_names holds_levels) (by decide +kernel) call

abbrev afterArguments : String := key% "after_arguments (Term, list<Term>) -> Term"
/-- The kernel's emitted `after_arguments`: what a function type gives after its first arguments. -/
theorem after_arguments_in_wasm {values : List Term} (closed : ∀ value ∈ values, value.loose = 0) (holds : Kernel.Held before.objects term x) (holds_all : AllHeld before.objects values list)
    (call : Finished heap m kept before afterArguments [aTerm, .list aTerm] [x, list] stop result) : GaveTerm heap kept before afterArguments [x, list] stop result ((term.under values.length).placed values 0) :=
  new_in_wasm (after_arguments_is before closed holds holds_all) (by decide +kernel) call

abbrev replacedBy : String := key% "replaced_by (Term, int, Term) -> Term"
/-- The kernel's emitted `replaced_by`: a closed value in place of a free variable. -/
theorem replaced_by_in_wasm {value : Term} (id : Int) (whole : term.loose = 0) (closed : value.loose = 0) (holds : Kernel.Held before.objects term x) (holds_value : Kernel.Held before.objects value y)
    (call : Finished heap m kept before replacedBy [aTerm, .int, aTerm] [x, .int id, y] stop result) : GaveTerm heap kept before replacedBy [x, .int id, y] stop result (Term.replaced id value term) :=
  new_in_wasm (replaced_by_is id before whole closed holds holds_value) (by decide +kernel) call

rests_on placed_all_in_wasm
rests_on bound_from_in_wasm
rests_on same_in_wasm
rests_on with_levels_in_wasm
rests_on after_arguments_in_wasm
rests_on replaced_by_in_wasm
end Language.Wasm
