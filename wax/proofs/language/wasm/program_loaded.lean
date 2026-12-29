/- The program's module as its host loads it: its instantiation and its start leave the store the theorems about its emitted functions ask for.
   The module is the emitted file read whole, and each equation about it is computed by Lean's kernel. -/
import program_read
import whole
import halves
import leaving
import loading
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
whole_module emitted "program.mod.wasm"
module_remains remains "program.mod.wasm"

/-! ### What its start leaves -/

variable (one other : funcinst)
/-- The host's two functions, at the addresses the module is given them from. -/
structure Served (one other : funcinst) : Prop where
  writes : one.CODE = .host ()
  exits : other.CODE = .host ()
  first : Hosted.function 0 = some "fd_write"
  second : Hosted.function 1 = some "proc_exit"
theorem types_written : types_right emitted.whole.types = true := by computed
noncomputable def beginner : func := ((emitted.whole.start_.bind fun start => emitted.whole.funcs[start.funcidx_.toNat - 2]?)).getD ⟨0, [], []⟩
noncomputable abbrev store_with (unseen : Unseen) (leavings : Leavings) : store := unseen.store (host_store one other) emitted.whole leavings
noncomputable abbrev begun_module (unseen : Unseen) : moduleinst := unseen.module (host_store one other) emitted.whole host_functions
theorem start_halfway (unseen : Unseen) : begin_ (written_types emitted.whole.types) (begun_module one other unseen) (store_with one other unseen (remains.before emitted.whole)) (beginner.body.take remains.half) = some (store_with one other unseen remains.halfway, []) := by computed
theorem start_ends (unseen : Unseen) : begin_ (written_types emitted.whole.types) (begun_module one other unseen) (store_with one other unseen (remains.before emitted.whole)) beginner.body = some (store_with one other unseen remains, []) :=
  begin_parts (n := remains.half) (of_decide_eq_true (by computed)) (start_halfway one other unseen) (by computed)
/-- The store after the start, and the module in it. -/
noncomputable abbrev left : store × moduleinst :=
  ((unseen_of (host_store one other) emitted.whole host_functions).store (host_store one other) emitted.whole remains, (unseen_of (host_store one other) emitted.whole host_functions).module (host_store one other) emitted.whole host_functions)
theorem left_is : leaves (host_store one other) emitted.whole host_functions = some ((left one other).1, (left one other).2) :=
  leaves_written (f := beginner) types_written (by computed) (by computed) (by computed) (by computed) (fun _ => by computed) (by computed) fun unseen => start_ends one other unseen
theorem program_startable : startable emitted.whole 2 = true := by computed
/-- Each finished run of the module's instantiation leaves it, or traps as the table did not grow. -/
theorem program_loaded {steps : Nat} {start stop : config} {result : result} (loads : Instantiate (host_store one other) emitted.whole host_functions start) (run : Takes steps start stop) (final : stop.2 = result_to_instrs result) :
    result = .TRAP ∨ (stop.1 = ((left one other).1, ⟨#[], (left one other).2⟩) ∧ result = .VALS []) := leaves_is loads (left_is one other) types_written program_startable run final
rests_on program_loaded

theorem program_shapes : shapes_written (written_types emitted.whole.types) module.program.places = true := by computed
theorem runtime_shapes : shapes_written (written_types emitted.whole.types) module.runtime.places = true := by computed
/-- Where the module has a text's struct and the array of its bytes. -/
noncomputable def spelling : Listing := module.program.places.spelling.getD ⟨0, 0⟩
theorem program_began : Began (left one other).1 (left one other).2 module.program.places where
  texts := by computed
  few := by computed
  spelled := by computed
  cases := by computed
  functions := by computed
  alone := by computed
  within := by computed
  literals := by computed
  base := by computed
  tabled := by computed
  listed := by computed
  flags := by computed
theorem runtime_began : Began (left one other).1 (left one other).2 module.runtime.places where
  texts := by computed
  few := by computed
  spelled := by computed
  cases := by computed
  functions := by computed
  alone := by computed
  within := by computed
  literals := by computed
  base := by computed
  tabled := by computed
  listed := by computed
  flags := by computed
theorem begins : Begins (left one other).1 (left one other).2 module.program.places module.runtime.places where
  separate := separated_left types_written (by computed)
  globals := by computed
  there := by computed
  started := by computed
  same := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  known := by computed
  memory := memory_left rfl rfl (by computed)
  one := program_began one other
  two := runtime_began one other
rests_on begins
theorem program_installed : Installed (left one other).1.FUNCS (left one other).2 module.program.entries := entries_installed (left_is one other) types_written (by computed) (by computed)
theorem runtime_installed : Installed (left one other).1.FUNCS (left one other).2 module.runtime.entries := entries_installed (left_is one other) types_written (by computed) (by computed)
rests_on program_installed

/-- The function that raises a text, its type and the type of the tag it throws with. -/
noncomputable def raiser : funcidx := module.program.places.raise.getD 0
noncomputable def raiserType : typeidx := ((emitted.whole.funcs[raiser.toNat - 2]?).map (·.typeidx_)).getD 0
noncomputable def thrownType : typeidx := match emitted.whole.tags with | ⟨._IDX x⟩ :: _ => x | _ => 0
theorem raising : Layout.Raising (left one other).1.FUNCS (left one other).2 (left one other).1 raiser :=
  raising_from (left_is one other) types_written (place := raiserType) (q := thrownType) (thrown := 0) (gives := 0) (of_decide_eq_true (by computed)) (by computed) (by computed) (tag_left types_written rfl rfl (by computed) (of_decide_eq_true (by computed))) (by computed)
theorem raises_at {place : funcidx} : module.program.places.raise = some place ∨ module.runtime.places.raise = some place → place = raiser := by
  rintro (is | is)
  · exact Option.some.inj (is.symm.trans (by rfl : module.program.places.raise = some raiser))
  · exact Option.some.inj (is.symm.trans (by rfl : module.runtime.places.raise = some raiser))
theorem outward_at (served : Served one other) {places : Places} (is : places.outward = [("fd_write", 0), ("proc_exit", 1)]) : Layout.Outward (left one other).1.FUNCS (left one other).2 places := by
  intro name x known
  have there := lookup_mem known
  rw [is] at there
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at there
  rcases there with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, one, by computed, served.first, host_left rfl, served.writes⟩
  · exact ⟨1, other, by computed, served.second, host_left rfl, served.exits⟩
/-- The function that joins two texts, and the one it copies their bytes with. -/
noncomputable def joiner : funcidx := module.program.places.join.getD 0
noncomputable def joining : func := (emitted.whole.funcs[joiner.toNat - 2]?).getD ⟨0, [], []⟩
noncomputable def copier : funcidx := (joining.body.findSome? fun | .CALL x => some x | _ => none).getD 0
noncomputable def copying : func := (emitted.whole.funcs[copier.toNat - 2]?).getD ⟨0, [], []⟩
/-- The function that gives a text its own bytes before they are written over. -/
noncomputable def owner : funcidx := (copying.body.findSome? fun | .IF _ [_, .CALL x] _ => some x | _ => none).getD 0
noncomputable abbrev textStruct : Listing := module.program.places.spelling.getD ⟨0, 0⟩
theorem joins : Joining (left one other).1.FUNCS (left one other).2 textStruct joiner :=
  ⟨module.program.places.slow .sum, copier, module.program.places.slow .difference, owner,
   coded_from (left_is one other) types_written (place := joining.typeidx_) (declared := joining.locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := copying.typeidx_) (declared := copying.locals) (of_decide_eq_true (by computed)) (by computed) (by computed)⟩
rests_on joins
theorem program_joined : Layout.Joined (left one other).1.FUNCS (left one other).2 module.program.places :=
  fun _ is => ⟨textStruct, by rfl, Option.some.inj (is.symm.trans (by rfl : module.program.places.join = some joiner)) ▸ joins one other⟩
theorem runtime_joined : Layout.Joined (left one other).1.FUNCS (left one other).2 module.runtime.places :=
  fun _ is => ⟨textStruct, by rfl, Option.some.inj (is.symm.trans (by rfl : module.runtime.places.join = some joiner)) ▸ joins one other⟩
/-- The first function a code calls, and the one it ends in a call of, outside of its blocks. -/
def calledFirst (code : List instr) : funcidx := (code.findSome? fun | .CALL x => some x | _ => none).getD 0
def calledLast (code : List instr) : funcidx := (code.findSome? fun | .RETURN_CALL x => some x | _ => none).getD 0
noncomputable def bodyOf (place : funcidx) : func := (emitted.whole.funcs[place.toNat - 2]?).getD ⟨0, [], []⟩
/-- The branches of the last choice of a code. -/
def choiceOf (code : List instr) : List instr × List instr := match code.getLast? with
  | some (.IF _ yes no) => (yes, no)
  | _ => ([], [])
def choiceType (code : List instr) : valtype := (code.findSome? fun | .IF (._RESULT (some gives)) _ _ => some gives | _ => none).getD (.numtype (.inn .I64))
/-- The function that spells an int, and those it does so by. -/
noncomputable def teller : funcidx := module.program.places.tells.getD 0
noncomputable abbrev choice : List instr × List instr := choiceOf (bodyOf teller).body
noncomputable def opposite : funcidx := calledFirst (bodyOf teller).body
noncomputable def digitsWriter : funcidx := calledFirst (choiceOf choice.2).1
/-- The two loops of the function that writes digits: one counts them, one writes them. -/
noncomputable def digitLoops : List (List instr) := (bodyOf digitsWriter).body.filterMap fun | .BLOCK _ (.LOOP _ round :: _) => some round | _ => none
noncomputable abbrev writingLoop : List instr := digitLoops.getLastD []
noncomputable def lastDigit : funcidx := calledFirst writingLoop
noncomputable def withoutLast : funcidx := calledFirst (digitLoops.headD [])
noncomputable def digitsOwner : funcidx := (writingLoop.findSome? fun | .IF _ [_, .CALL x] _ => some x | _ => none).getD 0
noncomputable def remaindering : funcidx := calledLast (bodyOf lastDigit).body
noncomputable def quotienting : funcidx := calledLast (bodyOf withoutLast).body
noncomputable abbrev quotientChoice : List instr × List instr := ((bodyOf quotienting).body.findSome? fun | .IF _ yes no => some (yes, no) | _ => none).getD ([], [])
theorem tens_told : Tens (left one other).1.FUNCS (left one other).2 module.program.places.slow lastDigit withoutLast :=
  ⟨(choiceOf (bodyOf remaindering).body).1, quotientChoice.1, remaindering, quotienting, calledLast quotientChoice.2,
   coded_from (left_is one other) types_written (place := (bodyOf lastDigit).typeidx_) (declared := (bodyOf lastDigit).locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := (bodyOf remaindering).typeidx_) (declared := (bodyOf remaindering).locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := (bodyOf withoutLast).typeidx_) (declared := (bodyOf withoutLast).locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := (bodyOf quotienting).typeidx_) (declared := (bodyOf quotienting).locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := (bodyOf (calledLast quotientChoice.2)).typeidx_) (declared := (bodyOf (calledLast quotientChoice.2)).locals) (of_decide_eq_true (by computed)) (by computed) (by computed)⟩
theorem tells : Telling (left one other).1.FUNCS (left one other).2 module.program.places teller :=
  ⟨textStruct, module.program.places.slow, module.program.places.slow, lastDigit, withoutLast, digitsOwner, opposite, calledLast choice.1, digitsWriter, joiner,
   (module.program.places.literals.lookup "-").getD 0, (module.program.places.texts.lookup "0123456789").getD 0, choiceType (bodyOf teller).body, choiceType (bodyOf opposite).body,
   by rfl, by rfl, by rfl, by rfl, tens_told one other,
   coded_from (left_is one other) types_written (place := (bodyOf opposite).typeidx_) (declared := (bodyOf opposite).locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := (bodyOf digitsWriter).typeidx_) (declared := (bodyOf digitsWriter).locals) (of_decide_eq_true (by computed)) (by computed) (by computed),
   coded_from (left_is one other) types_written (place := (bodyOf teller).typeidx_) (declared := (bodyOf teller).locals) (of_decide_eq_true (by computed)) (by computed) (by computed)⟩
rests_on tells
theorem program_told : ∀ place, module.program.places.tells = some place → Telling (left one other).1.FUNCS (left one other).2 module.program.places place :=
  fun _ is => Option.some.inj (is.symm.trans (by rfl : module.program.places.tells = some teller)) ▸ tells one other
/-- The two halves of the loaded module, whichever way their words are read. -/
theorem program_half (served : Served one other) (numbers : (begins one other).layout.Numbers (begins one other).mine (begins one other).other (left one other).1.FUNCS (left one other).1.fresh) :
    (begins one other).layout.Half numbers (left one other).2 module.program.places :=
  (begins one other).half (outward_at one other served rfl) numbers (leaves_typed (left_is one other) types_written) program_shapes (fun _ is => raises_at (.inl is) ▸ raising one other) (catching_from (left_is one other) types_written (by computed)) program_refusing.1 (program_joined one other) (program_told one other)
theorem runtime_half (served : Served one other) (numbers : (begins one other).layout.Numbers (begins one other).other (begins one other).mine (left one other).1.FUNCS (left one other).1.fresh.turned) :
    (begins one other).layout.Half numbers (left one other).2 module.runtime.places :=
  (begins one other).other_half (outward_at one other served rfl) numbers (leaves_typed (left_is one other) types_written) runtime_shapes (fun _ is => raises_at (.inr is) ▸ raising one other) (catching_from (left_is one other) types_written (by computed)) program_refusing.2 (runtime_joined one other) (fun _ is => by cases is)

/-- The heap the program of the loaded module has, on a machine that keeps these ints past a word. -/
noncomputable abbrev programHeap (kept : List Int) : Heap (left one other).1.FUNCS :=
  (begins one other).layout.heap (Layout.machine (first := (left one other).1.fresh) (functions := (left one other).1.FUNCS) kept (begins one other).apart)
/-- The function that compares two texts. -/
noncomputable def comparer : funcidx := module.program.places.equal.getD 0
noncomputable def comparison : func := (emitted.whole.funcs[comparer.toNat - 2]?).getD ⟨0, [], []⟩
theorem comparison_is : emitted.whole.funcs[comparer.toNat - 2]? = some ⟨comparison.typeidx_, comparison.locals, oneText ++ comparison.body.drop 4⟩ := by computed
theorem compares : Layout.Compares (left one other).1.FUNCS (left one other).2 (moduleOf exported module.runtime.places module.runtime.entries) comparer :=
  compares_from (left_is one other) types_written (of_decide_eq_true (by computed)) comparison_is (by computed) (by decide +kernel)
rests_on compares
/-- It has all that the program's functions ask of a heap. -/
theorem loaded_serves (served : Served one other) {kept : List Int} (allowed : Layout.Allowed kept) (large : ∀ n ∈ module.program.places.large, n ∈ kept) :
    (programHeap one other kept).Serves (left one other).2 module.program.places (.machine kept) :=
  program_serves allowed (begins one other).apart (runtime_installed one other) (runtime_half one other served _) (program_half one other served _) large fun _ is => Option.some.inj (is.symm.trans (by rfl : module.program.places.equal = some comparer)) ▸ compares one other
rests_on loaded_serves

/-- The module is given its two host functions, and its runtime keeps at most these ints past a word, those the program writes among them. -/
structure Hosting (one other : funcinst) (kept : List Int) : Prop where
  served : Served one other
  allowed : Layout.Allowed kept
  written : ∀ n ∈ module.program.places.large, n ∈ kept
theorem fits_short {n : Nat} (short : n < 1000000000 ^ 100) : Kernel.Runtime.Fits n := fun _ is =>
  Nat.lt_trans ((Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt is short)) (by decide)
/-- The ints the program writes are such: a module that is given its host's functions may keep those. -/
theorem hosting_own {one other : funcinst} (served : Served one other) : Hosting one other module.program.places.large where
  served
  allowed :=
    have short : module.program.places.large.all (fun n => decide (n.natAbs * 1000000000 * 1000000000 < 1000000000 ^ 100)) = true := by computed
    ⟨of_decide_eq_true (by computed), fun n is => fits_short (of_decide_eq_true (List.all_eq_true.mp short n is))⟩
  written _ is := is
rests_on hosting_own
/-- A finished call of one of the loaded module's functions. -/
abbrev LoadedCall (kept : List Int) (before : State) (key : String) (takes : List Ty) (values : List Value) (stop : config) (result : _root_.Wasm.result) : Prop :=
  Came module.program.entries (programHeap one other kept) (left one other).2 before key takes values stop result
theorem called_finished {one other : funcinst} {kept : List Int} {before : State} {key : String} {takes : List Ty} {values : List Value} {stop : config} {result : _root_.Wasm.result} (hosting : Hosting one other kept)
    (call : LoadedCall one other kept before key takes values stop result) : Finished (programHeap one other kept) (left one other).2 kept before key takes values stop result :=
  ⟨program_installed one other, loaded_serves one other hosting.served hosting.allowed hosting.written, call⟩
rests_on called_finished
end Language.Wasm
