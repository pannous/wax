/- The kernel's own functions on terms in their emitted wasm: what the theorems about their forms say, said of a finished run of the module as its host loads it. -/
import program_loaded
import opened
import same
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel Language.Kernel.Runtime
variable [Hosted]
set_option linter.unusedSectionVars false

variable {one other : funcinst} {stop : config} {result : result} {kept : List Int} {before : State} (hosting : Hosting one other kept)
include hosting

section
variable {key : String} {takes : List Ty} {given : Ty} {values : List Value}
/-- The call gave a value that holds so, in a store whose objects are the ones before and new ones; or its run needs more room than a machine has: an int of 2 ^ 30 bits, a list as long. -/
def Gave {functions : Array funcinst} (heap : Heap functions) (kept : List Int) (before : State) (key : String) (given : Ty) (values : List Value) (stop : config) (result : _root_.Wasm.result) (holds : List Object → Value → Prop) : Prop :=
  Cramped exported kept before key values ∨
  ∃ (after : Memory) (more : List Object) (value : Value) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals before.world after ∧ result = .VALS answer ∧
    holds (before.objects ++ more) value ∧ Stands heap after given value answer
/-- A finished call of emitted code gives what its forms give. -/
theorem new_in_wasm {holds : List Object → Value → Prop} (gives : Calls exported key values before (New before holds)) (emitted : Emitted key takes given) (call : LoadedCall one other kept before key takes values stop result) :
    Gave (programHeap one other kept) kept before key given values stop result holds := by
  obtain ⟨installed, serves, _, _, _, _, _, at_address, ready, objects, arguments, invoked, run, short, final⟩ := called_finished hosting call
  obtain ⟨known, rfl, rfl⟩ := emitted
  have whole := compiled_whole (program := exported) rfl (compiles_carries program_compiles installed serves) known at_address ready objects arguments invoked run short final
  refine whole.imp id ?_
  intro ⟨_, ending, means, _, is, _, held, answers⟩
  obtain ⟨_, _, _, defined, fits, ends, ended, value, more, is_value, is_after, holds⟩ := gives.ends
  have runs := runs_of_ends defined fits ends ended
  rw [is_after] at holds; rw [is_value, is_after] at runs
  obtain ⟨rfl, rfl⟩ := runs_once means runs
  cases answers with | value stands => exact ⟨_, more, value, _, is, held, rfl, holds, stands⟩
end

/-- A finished call of `level_same`'s emitted code answers whether the two levels are one, for all levels. -/
theorem level_same_in_wasm (a b : Level) (call : LoadedCall one other kept before (key% "level_same (Level, Level) -> bool") [.enum "Level", .enum "Level"] [a.held, b.held] stop result) :
    ∃ (after : Memory) (answer : List val), stop.1.1 = after ∧ result = .VALS answer ∧ Stands (programHeap one other kept) after .truth (.truth (a = b)) answer := by
  obtain ⟨installed, serves, _, _, _, _, _, at_address, ready, objects, arguments, invoked, run, short, final⟩ := called_finished hosting call
  obtain ⟨known, takes, gives⟩ : Emitted (key% "level_same (Level, Level) -> bool") [.enum "Level", .enum "Level"] .truth := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries program_compiles installed serves) known at_address ready objects (takes ▸ arguments) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (level_same_on (room := .machine kept) a b).run
  obtain ⟨_, is, _, _, answers⟩ := answers (by simp)
  cases answers with | value stands => exact ⟨_, _, is, rfl, gives ▸ stands⟩
rests_on level_same_in_wasm

/-- The call gave this term. -/
abbrev GaveTerm (one other : funcinst) (kept : List Int) (before : State) (key : String) (values : List Value) (stop : config) (result : _root_.Wasm.result) (term : Term) : Prop := Gave (programHeap one other kept) kept before key (.record "Term") values stop result (Kernel.Held · term)

variable {x y list names levels : Value} {term : Term}
abbrev aTerm : Ty := .record "Term"

abbrev placedAll : String := key% "placed_all (Term, int, list<Term>) -> Term"
/-- The kernel's emitted substitution: the term with each value in its variable's place, for every term, depth and list of values. -/
theorem placed_all_in_wasm {values : List Term} (depth : Nat) (holds : Kernel.Held before.objects term x) (holds_all : AllHeld before.objects values list)
    (call : LoadedCall one other kept before placedAll [aTerm, .int, .list aTerm] [x, .int depth, list] stop result) : GaveTerm one other kept before placedAll [x, .int depth, list] stop result (term.placed values depth) :=
  new_in_wasm hosting (placed_all_is term depth _ rfl x before holds holds_all) (by decide +kernel) call

abbrev boundFrom : String := key% "bound_from (Term, int, int, bool) -> Term"
/-- The kernel's emitted abstraction: the term in which the binder's variable stands for each `Free` of this id, or each constant of it where asked. -/
theorem bound_from_in_wasm (depth : Nat) (id : Int) (constant : Bool) (holds : Kernel.Held before.objects term x)
    (call : LoadedCall one other kept before boundFrom [aTerm, .int, .int, .truth] [x, .int depth, .int id, .truth constant] stop result) :
    GaveTerm one other kept before boundFrom [x, .int depth, .int id, .truth constant] stop result (term.enclosed id constant depth) :=
  new_in_wasm hosting (bound_from_is term depth _ rfl x before holds) (by decide +kernel) call

abbrev sameTerms : String := key% "same (Term, Term) -> bool"
/-- The kernel's emitted comparison of terms: a finished call of `same` that says yes was given one term twice. -/
theorem same_in_wasm (a b : Term) (holds : Kernel.Held before.objects a x) (holds_other : Kernel.Held before.objects b y) (call : LoadedCall one other kept before sameTerms [aTerm, aTerm] [x, y] stop result) :
    Gave (programHeap one other kept) kept before sameTerms .truth [x, y] stop result fun _ answer => ∃ yes : Bool, answer = .truth yes ∧ (yes = true → a = b) :=
  (new_in_wasm hosting (same_is a b x y before holds holds_other) (by decide +kernel) call).imp id fun ⟨after, more, value, answer, is, held, answered, ⟨yes, says, said, _⟩, stands⟩ =>
    ⟨after, more, value, answer, is, held, answered, ⟨yes, says, said⟩, stands⟩

abbrev withLevels : String := key% "with_levels (Term, list<text>, list<Level>) -> Term"
/-- The kernel's emitted `with_levels`: the term with the levels for the parameters of these names, where there is a level for each. -/
theorem with_levels_in_wasm {called : List String} {given : List Level} (whole : called.length ≤ given.length) (holds : Kernel.Held before.objects term x) (holds_names : Items before.objects (called.map .text) names)
    (holds_levels : Items before.objects (given.map Level.held) levels) (call : LoadedCall one other kept before withLevels [aTerm, .list .text, .list (.enum "Level")] [x, names, levels] stop result) :
    GaveTerm one other kept before withLevels [x, names, levels] stop result (term.given called given) :=
  new_in_wasm hosting (with_levels_is whole term x before holds holds_names holds_levels) (by decide +kernel) call

abbrev afterArguments : String := key% "after_arguments (Term, list<Term>) -> Term"
/-- The kernel's emitted `after_arguments`: what a function type gives after its first arguments. -/
theorem after_arguments_in_wasm {values : List Term} (closed : ∀ value ∈ values, value.loose = 0) (holds : Kernel.Held before.objects term x) (holds_all : AllHeld before.objects values list)
    (call : LoadedCall one other kept before afterArguments [aTerm, .list aTerm] [x, list] stop result) : GaveTerm one other kept before afterArguments [x, list] stop result ((term.under values.length).placed values 0) :=
  new_in_wasm hosting (after_arguments_is before closed holds holds_all) (by decide +kernel) call

abbrev replacedBy : String := key% "replaced_by (Term, int, Term) -> Term"
/-- The kernel's emitted `replaced_by`: a closed value in place of a free variable. -/
theorem replaced_by_in_wasm {value : Term} (id : Int) (whole : term.loose = 0) (closed : value.loose = 0) (holds : Kernel.Held before.objects term x) (holds_value : Kernel.Held before.objects value y)
    (call : LoadedCall one other kept before replacedBy [aTerm, .int, aTerm] [x, .int id, y] stop result) : GaveTerm one other kept before replacedBy [x, .int id, y] stop result (Term.replaced id value term) :=
  new_in_wasm hosting (replaced_by_is id before whole closed holds holds_value) (by decide +kernel) call

rests_on placed_all_in_wasm
rests_on bound_from_in_wasm
rests_on same_in_wasm
rests_on with_levels_in_wasm
rests_on after_arguments_in_wasm
rests_on replaced_by_in_wasm
end Language.Wasm
