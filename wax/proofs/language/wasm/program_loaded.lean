/- The program's module as its host loads it: its instantiation and its start leave the store the theorems about its emitted functions ask for.
   The module is the emitted file read whole, and each equation about it is computed by Lean's kernel. -/
import program_read
import whole
import halves
import traced
import loading
import serving
namespace Language.Wasm
open _root_.Wasm Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
whole_module emitted "program.mod.wasm"
module_remains remains "program.mod.wasm" of 2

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
/-- The store after the start, and the module in it. -/
noncomputable abbrev left : store × moduleinst :=
  ((unseen_of (host_store one other) emitted.whole host_functions).store (host_store one other) emitted.whole remains, (unseen_of (host_store one other) emitted.whole host_functions).module (host_store one other) emitted.whole host_functions)
theorem left_is : leaves (host_store one other) emitted.whole host_functions = some ((left one other).1, (left one other).2) :=
  leaves_traced (f := beginner) (tabled := remains.tabled) types_written (by computed) (by computed) (by computed) (by computed) (fun _ => by computed) (by computed) (of_decide_eq_true (by computed)) (fun _ => by computed)
    (fun _ => rfl) (fun _ => rfl) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by computed) (by computed) (by computed)
theorem installs : Installation (left one other).1 (left one other).2 emitted.whole 2 := leaves_installs (left_is one other) types_written
theorem program_startable : startable emitted.whole 2 = true := by computed
/-- Each finished run of the module's instantiation leaves it, or traps as the table did not grow. -/
theorem program_loaded {steps : Nat} {start stop : config} {result : result} (loads : Instantiate (host_store one other) emitted.whole host_functions start) (run : Takes steps start stop) (final : stop.2 = result_to_instrs result) :
    result = .TRAP ∨ (stop.1 = ((left one other).1, ⟨#[], (left one other).2⟩) ∧ result = .VALS []) := leaves_is loads (left_is one other) types_written program_startable run final
rests_on program_loaded

theorem program_shapes : shapes_written (written_types emitted.whole.types) module.program.places = true := by computed
theorem runtime_shapes : shapes_written (written_types emitted.whole.types) module.runtime.places = true := by computed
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
theorem program_installed : Installed (left one other).1.FUNCS (left one other).2 module.program.entries := entries_installed (installs one other) (by computed) (by computed)
theorem runtime_installed : Installed (left one other).1.FUNCS (left one other).2 module.runtime.entries := entries_installed (installs one other) (by computed) (by computed)
rests_on program_installed

/-- The function that raises a text. -/
noncomputable def raiser : funcidx := module.program.places.raise.headD 0
theorem raising : Layout.Raising (left one other).1.FUNCS (left one other).2 (left one other).1 raiser :=
  raising_from (installs one other) (place := (own_function emitted.whole 2 raiser).typeidx_) (q := thrown_type emitted.whole) (thrown := 0) (gives := 0) (of_decide_eq_true (by computed)) (by computed) (by computed) (tag_left types_written rfl rfl (by computed) (of_decide_eq_true (by computed))) (by computed)
theorem raises_at {place : funcidx} : place ∈ module.program.places.raise ∨ place ∈ module.runtime.places.raise → place = raiser := by
  rintro (is | is)
  · exact (List.mem_singleton.mp ((by rfl : module.program.places.raise = [raiser]) ▸ is))
  · exact (List.mem_singleton.mp ((by rfl : module.runtime.places.raise = [raiser]) ▸ is))
theorem outward_at (served : Served one other) {places : Places} (is : places.outward = [("fd_write", 0), ("proc_exit", 1)]) : Layout.Outward (left one other).1.FUNCS (left one other).2 places := by
  intro name x known
  rw [is] at known
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at known
  rcases known with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, one, by computed, served.first, host_left rfl, served.writes⟩
  · exact ⟨1, other, by computed, served.second, host_left rfl, served.exits⟩
/-- Each half joins texts by one function, and the program spells an int by one. -/
theorem program_joiner : Joiner emitted.whole 2 module.program.places (joiner module.program.places) := ⟨⟨by computed, by computed, by computed, by rfl⟩, ⟨by computed, by computed, by computed, by rfl⟩⟩
theorem runtime_joiner : Joiner emitted.whole 2 module.runtime.places (joiner module.runtime.places) := ⟨⟨by computed, by computed, by computed, by rfl⟩, ⟨by computed, by computed, by computed, by rfl⟩⟩
noncomputable def teller : funcidx := module.program.places.tells.headD 0
theorem program_speller : Speller emitted.whole 2 module.program.places teller where
  spelled := by rfl
  joined := by computed
  minus := lookup_mem (by rfl)
  numerals := by rfl
  last := ⟨by computed, by computed, by computed, by rfl⟩
  remainder := ⟨by computed, by computed, by computed, by rfl⟩
  tenth := ⟨by computed, by computed, by computed, by rfl⟩
  quotient := ⟨by computed, by computed, by computed, by rfl⟩
  opposes := ⟨by computed, by computed, by computed, by rfl⟩
  writes := ⟨by computed, by computed, by computed, by rfl⟩
  tells := ⟨by computed, by computed, by computed, by rfl⟩
/-- What each half has, whichever way its words are read. -/
theorem program_told (served : Served one other) : HalfTold (left one other).1 (left one other).2 emitted.whole 2 module.program.places where
  shapes := program_shapes
  outward := outward_at one other served rfl
  raising _ is := raises_at (.inl is) ▸ raising one other
  catching := catching_from (installs one other) (by computed)
  refusing := program_refusing.1
  spelled := by rfl
  joining _ is := (List.mem_singleton.mp ((by rfl : module.program.places.join = [joiner module.program.places]) ▸ is)) ▸ program_joiner
  telling _ is := (List.mem_singleton.mp ((by rfl : module.program.places.tells = [teller]) ▸ is)) ▸ program_speller
theorem runtime_told (served : Served one other) : HalfTold (left one other).1 (left one other).2 emitted.whole 2 module.runtime.places where
  shapes := runtime_shapes
  outward := outward_at one other served rfl
  raising _ is := raises_at (.inr is) ▸ raising one other
  catching := catching_from (installs one other) (by computed)
  refusing := program_refusing.2
  spelled := by rfl
  joining _ is := (List.mem_singleton.mp ((by rfl : module.runtime.places.join = [joiner module.runtime.places]) ▸ is)) ▸ runtime_joiner
  telling _ is := by cases is
/-- The function that compares two texts. -/
noncomputable def comparer : funcidx := module.program.places.equal.headD 0
noncomputable def comparison : func := own_function emitted.whole 2 comparer
theorem comparison_is : emitted.whole.funcs[comparer.toNat - 2]? = some ⟨comparison.typeidx_, comparison.locals, oneText ++ comparison.body.drop 4⟩ := by computed
theorem compares : Layout.Compares (left one other).1.FUNCS (left one other).2 (moduleOf exported module.runtime.places module.runtime.entries) comparer :=
  compares_from (installs one other) (of_decide_eq_true (by computed)) comparison_is (by computed) (by decide +kernel)
rests_on compares
theorem serving (served : Served one other) : Serving (left one other).1 (left one other).2 emitted.whole 2 module.program.places module.runtime.places module.runtime.entries where
  installs := installs one other
  begins := begins one other
  own := program_told one other served
  runs := runtime_told one other served
  installed := runtime_installed one other
  compiled := runtime_compiles
  alone := ⟨rfl, rfl⟩
  answered := program_answered
  digits := program_spelled.1
  spellable := program_spelled.2
  compares _ is := (List.mem_singleton.mp ((by rfl : module.program.places.equal = [comparer]) ▸ is)) ▸ compares one other
/-- The heap the program of the loaded module has, on a machine that keeps these ints past a word. -/
noncomputable abbrev programHeap (kept : List Int) : Heap (left one other).1.FUNCS :=
  (begins one other).layout.heap (Layout.machine (first := (left one other).1.fresh) (functions := (left one other).1.FUNCS) kept (begins one other).apart)
/-- It has all that the program's functions ask of a heap. -/
theorem loaded_serves (served : Served one other) {kept : List Int} (allowed : Layout.Allowed kept) (large : ∀ n ∈ module.program.places.large, n ∈ kept) :
    (programHeap one other kept).Serves (left one other).2 module.program.places (.machine kept) := (serving one other served).serves allowed large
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
