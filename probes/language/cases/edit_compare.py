#!/usr/bin/env python3
from pathlib import Path
def change(name, pairs):
    path = Path(name); text = path.read_text()
    for old, new in pairs:
        assert text.count(old) == 1, (name, text.count(old), old[:90])
        text = text.replace(old, new)
    path.write_text(text)
START = "theorem equates {callee : funcinst}"
text = Path("equating.lean").read_text()
head = text[text.index(START):text.index("  refine ⟨address, at_address, fun")]
change("equating.lean", [
 (head, """/-- The program's function at this place compares two texts: it asks the machine whether they are one, and goes on as the wax past that does, in the
    runtime's half of the module. -/
def Compares (functions : Array funcinst) (m : moduleinst) (signatures : Module) (x : funcidx) : Prop := ∃ address callee takes gives place declared code type after,
  m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = 2 ∧ gives.length = 1 ∧
  callee.CODE = .wasm ⟨place, declared, oneText ++ code⟩ ∧ Ty.truth.or_never type ∧
  Compiled signatures (2 + declared.length) .truth true [] (entered 0 [firstText, secondText] [.text, .text]) [Kernel.comparing] [type] code after
/-- So it answers whether their bytes are the same. -/
theorem equates (carries : ∀ start, Carries Kernel.inWords functions m (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) start)) signatures)
    (compares : Compares functions m signatures x) : (layout.heap (machine (functions := functions) (first := first) kept apart)).Equates m x := by
  obtain ⟨address, callee, takes, gives, place, declared, code, type, after, at_address, found, home, typed, two, one, code_known, fits, compiled⟩ := compares
"""),
])
change("loaded.lean", [
 ("    (equal : ∀ place, program.equal = some place → (layout.heap (machine (first := first) (functions := functions) kept apart)).Equates m place) :\n    (layout.heap (machine",
  "    (compares : ∀ place, program.equal = some place → Compares functions m (moduleOf Language.Forms.exported run entries) place) :\n    (layout.heap (machine"),
 (""".Serves m program (.machine kept) :=
  own.serves (fun ints""", """.Serves m program (.machine kept) := by
  have carries := fun start => compiles_carries (room := .words) check installed ((half.alike (one := runtime) (two := runtime_from start) rfl).serves (fun _ is => by cases is) fun _ is => by rw [alone] at is; cases is)
  exact own.serves (fun ints"""),
 ("    exact slow_is allowed (fun start => compiles_carries (room := .words) check installed ((half.alike (one := runtime) (two := runtime_from start) rfl).serves (fun _ is => by cases is) fun _ is => by rw [alone] at is; cases is)) is at_address known takes gives) equal",
  "    exact slow_is allowed carries is at_address known takes gives) fun place is => equates carries (compares place is)"),
])
change("terms.lean", [
 ("    (equal : ∀ place, module.program.places.equal = some place → (layout.heap (Layout.machine (first := first) (functions := functions) kept apart)).Equates m place) :",
  "    (compares : ∀ place, module.program.places.equal = some place → Layout.Compares functions m (moduleOf exported module.runtime.places module.runtime.entries) place) :"),
 ("terms_answered runs own equal", "terms_answered runs own compares"),
])
change("beginning.lean", [
 ("/-- It has all that the program's functions ask of a heap, once its function that compares texts does. -/", """/-- The function that compares two texts. -/
noncomputable def comparer : funcidx := module.program.places.equal.getD 0
noncomputable def comparison : func := (terms.whole.funcs[comparer.toNat - 2]?).getD ⟨0, [], []⟩
theorem comparison_is : terms.whole.funcs[comparer.toNat - 2]? = some ⟨comparison.typeidx_, comparison.locals, Layout.oneText ++ comparison.body.drop 4⟩ := by computed
noncomputable def compared : Option Read := reads (moduleOf exported module.runtime.places module.runtime.entries) (2 + comparison.locals.length) .truth 1000 true [] (entered 0 [Layout.firstText, Layout.secondText] [.text, .text]) [Kernel.comparing] (comparison.body.drop 4)
theorem compared_there : (match compared with | some ([type], _, []) => decide (Ty.truth.or_never type.plain) | _ => false) = true := by decide +kernel
theorem compares : Layout.Compares (left one other).1.FUNCS (left one other).2 (moduleOf exported module.runtime.places module.runtime.entries) comparer := by
  obtain ⟨address, type, at_address, found, known⟩ := left_function (left_is one other) (of_decide_eq_true (by computed)) comparison_is
  obtain ⟨takes, gives, expands, b, a⟩ := function_is (takes := 2) (gives := 1) (leaves_typed (left_is one other) types_written) (by computed) known
  have there := compared_there
  split at there <;> try cases there
  next ended after is =>
  obtain ⟨_, same, compiled⟩ := reads_compiled _ is
  rw [List.append_nil] at same; subst same
  exact ⟨address, _, takes, gives, _, _, _, _, after, at_address, found, rfl, expands, a, b, rfl, of_decide_eq_true there, .fitted _ Ty.fits_plain compiled⟩
rests_on compares
/-- It has all that the program's functions ask of a heap. -/"""),
 (" (equal : ∀ place, module.program.places.equal = some place → (programHeap one other kept).Equates (left one other).2 place) :", " :"),
 ("(program_half one other _) equal", "(program_half one other _) fun _ is => Option.some.inj (is.symm.trans (by rfl : module.program.places.equal = some comparer)) ▸ compares one other"),
])
