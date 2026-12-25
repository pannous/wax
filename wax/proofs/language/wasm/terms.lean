import decoded
import terms_forms
/- The kernel's own functions on terms in their emitted wasm: what the theorems about their forms say, said of a finished run. -/
import placed
import same
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
compiled_functions module "terms.mod.wasm"

theorem terms_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on terms_compile

/-- Where the module puts `level_same`, and its type. -/
noncomputable abbrev levelSamePlace : Signature := ((module.entries.lookup (key% "level_same (Level, Level) -> bool")).map (·.1)).getD ⟨0, [], .nothing⟩

variable {steps : Nat} {functions : Array funcinst} {m : moduleinst} {address : funcaddr} {words : List val} {start stop : config} {result : result} {kept : List Int}

/-- A call of `level_same`'s emitted code answers whether the two levels are one, for all levels. -/
theorem level_same_in_wasm {heap : Heap functions} {s : Memory} (a b : Level) (installed : Installed functions m module.entries)
    (serves : heap.Serves m module.places (.machine kept)) (at_address : m.FUNCS[levelSamePlace.place.toNat]? = some address)
    (ready : heap.ready s) {before : State} (objects : Held heap before.objects before.globals s) (arguments : StandAll heap s [.enum "Level", .enum "Level"] [a.held, b.held] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ (after : Memory) (answer : List val), stop.1.1 = after ∧ result = .VALS answer ∧ Stands heap after .truth (.truth (a = b)) answer := by
  have known : levelSamePlace ∈ (moduleOf exported module.places module.entries).functions (key% "level_same (Level, Level) -> bool") := by decide +kernel
  have takes : levelSamePlace.takes = [.enum "Level", .enum "Level"] := by decide +kernel
  have gives : levelSamePlace.gives = .truth := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries terms_compile installed serves) known at_address ready objects (takes ▸ arguments) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (level_same_on (room := .machine kept) a b).run
  obtain ⟨_, is, _, _, answers⟩ := answers (by simp)
  cases answers with | value stands => exact ⟨_, _, is, rfl, gives ▸ stands⟩
rests_on level_same_in_wasm
/-- A call of emitted code whose forms give something new ends with that very thing, in a store whose objects are the ones
    before and new ones; or its run needs more room than a machine has: an int of 2 ^ 30 bits, a list as long. -/
theorem new_in_wasm {heap : Heap functions} {s : Memory} {key : String} {place : Signature} {values : List Value} {before : State} {holds : List Object → Value → Prop} (gives : Calls exported key values before (New before holds))
    (installed : Installed functions m module.entries) (serves : heap.Serves m module.places (.machine kept)) (known : place ∈ (moduleOf exported module.places module.entries).functions key)
    (at_address : m.FUNCS[place.place.toNat]? = some address) (ready : heap.ready s) (objects : Held heap before.objects before.globals s)
    (arguments : StandAll heap s place.takes values words) (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    (∃ after, Runs (exported.within (.machine kept)) before key values after (.stuck unsaid)) ∨
    ∃ (after : Memory) (more : List Object) (value : Value) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals after ∧ result = .VALS answer ∧
      holds (before.objects ++ more) value ∧ Stands heap after place.gives value answer := by
  refine (compiled_whole rfl (compiles_carries terms_compile installed serves) known at_address ready objects arguments invoked run short final).imp id ?_
  intro ⟨_, ending, means, _, is, _, held, answers⟩
  obtain ⟨_, _, _, defined, fits, ends, ended, value, more, is_value, is_after, holds⟩ := gives
  have runs := runs_of_ends defined fits ends ended
  rw [is_after] at holds; rw [is_value, is_after] at runs
  obtain ⟨rfl, rfl⟩ := runs_once means runs
  cases answers with | value stands => exact ⟨_, more, value, _, is, held, rfl, holds, stands⟩

/-- Where the module puts a function of this key. -/
noncomputable abbrev placeOf (key : String) : Signature := ((module.entries.lookup key).map (·.1)).getD ⟨0, [], .nothing⟩
abbrev placedAll : String := key% "placed_all (Term, int, list<Term>) -> Term"
abbrev boundFrom : String := key% "bound_from (Term, int, int, bool) -> Term"

/-- The kernel's emitted substitution: a finished call of `placed_all` gives the term with each value in its variable's place,
    for every term, depth and list of values. -/
theorem placed_all_in_wasm {heap : Heap functions} {s : Memory} {before : State} {x list : Value} (term : Term) (values : List Term) (depth : Nat)
    (holds : Kernel.Held before.objects term x) (holds_all : AllHeld before.objects values list)
    (installed : Installed functions m module.entries) (serves : heap.Serves m module.places (.machine kept))
    (at_address : m.FUNCS[(placeOf placedAll).place.toNat]? = some address) (ready : heap.ready s) (objects : Held heap before.objects before.globals s)
    (arguments : StandAll heap s [.record "Term", .int, .list (.record "Term")] [x, .int depth, list] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    (∃ after, Runs (exported.within (.machine kept)) before placedAll [x, .int depth, list] after (.stuck unsaid)) ∨
    ∃ (after : Memory) (more : List Object) (value : Value) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals after ∧ result = .VALS answer ∧
      Kernel.Held (before.objects ++ more) (term.placed values depth) value ∧ Stands heap after (.record "Term") value answer :=
  have known : (placeOf placedAll) ∈ (moduleOf exported module.places module.entries).functions placedAll := by decide +kernel
  have takes : (placeOf placedAll).takes = [.record "Term", .int, .list (.record "Term")] := by decide +kernel
  have gives : (placeOf placedAll).gives = .record "Term" := by decide +kernel
  gives ▸ new_in_wasm (placed_all_is term depth _ rfl x before holds holds_all) installed serves known at_address ready objects (takes ▸ arguments) invoked run short final

/-- The kernel's emitted abstraction: a finished call of `bound_from` gives the term in which the binder's variable stands for
    each `Free` of this id, or each constant of it where asked. -/
theorem bound_from_in_wasm {heap : Heap functions} {s : Memory} {before : State} {x : Value} (term : Term) (depth : Nat) (id : Int) (constant : Bool)
    (holds : Kernel.Held before.objects term x) (installed : Installed functions m module.entries) (serves : heap.Serves m module.places (.machine kept))
    (at_address : m.FUNCS[(placeOf boundFrom).place.toNat]? = some address) (ready : heap.ready s) (objects : Held heap before.objects before.globals s)
    (arguments : StandAll heap s [.record "Term", .int, .int, .truth] [x, .int depth, .int id, .truth constant] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    (∃ after, Runs (exported.within (.machine kept)) before boundFrom [x, .int depth, .int id, .truth constant] after (.stuck unsaid)) ∨
    ∃ (after : Memory) (more : List Object) (value : Value) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals after ∧ result = .VALS answer ∧
      Kernel.Held (before.objects ++ more) (term.enclosed id constant depth) value ∧ Stands heap after (.record "Term") value answer :=
  have known : (placeOf boundFrom) ∈ (moduleOf exported module.places module.entries).functions boundFrom := by decide +kernel
  have takes : (placeOf boundFrom).takes = [.record "Term", .int, .int, .truth] := by decide +kernel
  have gives : (placeOf boundFrom).gives = .record "Term" := by decide +kernel
  gives ▸ new_in_wasm (bound_from_is term depth _ rfl x before holds) installed serves known at_address ready objects (takes ▸ arguments) invoked run short final

abbrev sameTerms : String := key% "same (Term, Term) -> bool"
/-- The kernel's emitted comparison of terms: a finished call of `same` that says yes was given one term twice. -/
theorem same_in_wasm {heap : Heap functions} {s : Memory} {before : State} {x y : Value} (one other : Term)
    (holds : Kernel.Held before.objects one x) (holds_other : Kernel.Held before.objects other y)
    (installed : Installed functions m module.entries) (serves : heap.Serves m module.places (.machine kept))
    (at_address : m.FUNCS[(placeOf sameTerms).place.toNat]? = some address) (ready : heap.ready s) (objects : Held heap before.objects before.globals s)
    (arguments : StandAll heap s [.record "Term", .record "Term"] [x, y] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    (∃ after, Runs (exported.within (.machine kept)) before sameTerms [x, y] after (.stuck unsaid)) ∨
    ∃ (after : Memory) (more : List Object) (yes : Bool) (answer : List val), stop.1.1 = after ∧ Held heap (before.objects ++ more) before.globals after ∧ result = .VALS answer ∧
      (yes = true → one = other) ∧ Stands heap after .truth (.truth yes) answer := by
  have known : (placeOf sameTerms) ∈ (moduleOf exported module.places module.entries).functions sameTerms := by decide +kernel
  have takes : (placeOf sameTerms).takes = [.record "Term", .record "Term"] := by decide +kernel
  have gives : (placeOf sameTerms).gives = .truth := by decide +kernel
  refine (new_in_wasm (same_is one other x y before holds holds_other) installed serves known at_address ready objects (takes ▸ arguments) invoked run short final).imp id ?_
  intro ⟨after, more, value, answer, is, held, answered, says, stands⟩
  obtain ⟨yes, rfl, said, _⟩ := says
  exact ⟨after, more, yes, answer, is, held, answered, said, gives ▸ stands⟩

rests_on placed_all_in_wasm
rests_on bound_from_in_wasm
rests_on same_in_wasm
end Language.Wasm
