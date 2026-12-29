/- The program's function that compares two texts, `equal` of wax/types/texts.wax: its first line asks the machine whether they are one text, and
   the rest is wax the runtime's theorem is about. -/
import runtime
import equality
namespace Language.Wasm
open _root_.Wasm Language.Words Language.Forms
variable [Hosted]
set_option linter.unusedSectionVars false

/-- What the first line is compiled to. -/
abbrev oneText : List instr := [.LOCAL_GET 0, .LOCAL_GET 1, .REF_EQ, .IF (._RESULT none) [.CONST (.I32 1), .RETURN] []]

/-- A value spells one text. -/
theorem Layout.spells.one {layout : Layout} {s : Memory} {v : val} {t t' : String} (h : layout.spells s v t) (g : layout.spells s v t') : t = t' := by
  obtain ⟨address, type, array, start, size, more, held, rfl, at_struct, count, _, at_array, bytes, _⟩ := h
  obtain ⟨address', type', array', start', size', more', held', same, at_struct', count', _, at_array', bytes', _⟩ := g
  cases same
  cases at_struct.symm.trans at_struct'
  cases at_array.symm.trans at_array'
  refine Kernel.Runtime.same_text (List.ext_getElem ?_ fun i one other => ?_)
  · rw [Kernel.byte_size, Kernel.byte_size, ← count, ← count']
  · have same := (bytes i _ (List.getElem?_eq_getElem one)).symm.trans (bytes' i _ (List.getElem?_eq_getElem other))
    simp only [Option.some.injEq, fieldval.pack.injEq, packval.PACK.injEq, true_and] at same
    have a := (t.toUTF8.toList[i]).toNat_lt; have b := (t'.toUTF8.toList[i]).toNat_lt
    have := congrArg UInt64.toNat same
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact UInt8.toNat_inj.mp this
theorem Layout.spells.few {layout : Layout} {s : Memory} {v : val} {t : String} (h : layout.spells s v t) : t.toUTF8.size < 2 ^ 32 := by
  obtain ⟨_, _, _, _, size, _, _, _, _, count, _⟩ := h
  exact count ▸ size.toNat_lt

namespace Layout
variable {layout : Layout} {mine other : layout.Side} {functions : Array funcinst} {first : Memory} {m : moduleinst} {signatures : Module} {kept : List Int}
  {apart : ∀ address, mine.has address → ¬ other.has address}
abbrev firstText : String := variable% "a" ∈ "equal (text, text) -> bool"
abbrev secondText : String := variable% "b" ∈ "equal (text, text) -> bool"

/-- The program's function at this place compares two texts: it asks the machine whether they are one, and goes on as the wax past that does, in the
    runtime's half of the module. -/
def Compares (functions : Array funcinst) (m : moduleinst) (signatures : Module) (x : funcidx) : Prop := ∃ address callee takes gives place declared code type after,
  m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = 2 ∧ gives.length = 1 ∧
  callee.CODE = .wasm ⟨place, declared, oneText ++ code⟩ ∧ Ty.truth.or_never type ∧
  Compiled signatures (2 + declared.length) .truth true [] (entered 0 [firstText, secondText] [.text, .text]) [Kernel.Runtime.comparing] [type] code after
/-- So it answers whether their bytes are the same. -/
theorem equates (carries : ∀ start, Carries Kernel.inWords functions m (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) start)) signatures)
    (compares : Compares functions m signatures x) : (layout.heap (machine (functions := functions) (first := first) kept apart)).Equates m x := by
  obtain ⟨address, callee, takes, gives, place, declared, code, type, after, at_address, found, home, typed, two, one, code_known, fits, compiled⟩ := compares
  refine ⟨address, at_address, fun {d s own under v w a b type rest final outcome} short ready is_a is_b h => ?_⟩
  obtain ⟨_, _, state, ready', held, numbering, _⟩ := id ready
  have callee_known : s.FUNCS[address]? = some callee := by rw [Heap.functions_kept _ ready]; exact found
  obtain ⟨height, between, inside, less, ends, fallen, valued, called⟩ := reference_ends (arguments := [w, v].reverse) callee_known typed code_known (by simp [two]) h
  rw [home] at ends
  /- the machine is asked whether the two are one -/
  have ends := straight_ends (code := [.LOCAL_GET 0, .LOCAL_GET 1]) (rest := .REF_EQ :: .IF (._RESULT none) [.CONST (.I32 1), .RETURN] [] :: code) (stack := []) (stack' := [w, v]) rfl ends
  obtain ⟨under', _, _, given, shape, ⟨one', two', r, r', rfl, is_r, is_r', rfl, which⟩, ends⟩ := follows.ends rfl rfl ends
  obtain ⟨rfl, same⟩ := List.append_inj' (s₁ := []) shape rfl
  cases same
  rcases which with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
  · have one_value : v = w := by
      obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := id is_a
      obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := id is_b
      cases is_r.trans is_r'.symm; rfl
    subst one_value
    have := is_a.one is_b; subst this
    obtain ⟨_, _, _, yes, leaves, ends⟩ := choice_ends (stack := []) (c := 1) (by exact values_within (given := [.CONST (.I32 1)]) (values_cons (by simp [instr_is_val]) values_nil) ends)
    obtain ⟨rfl, rfl⟩ := ends_returned (values_within (given := [.CONST (.I32 1)]) (rest := [.RETURN]) (values_cons (by simp [instr_is_val]) values_nil) yes)
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_returned (values_within (given := [.CONST (.I32 1)]) (rest := .RETURN :: _) (values_cons (by simp [instr_is_val]) values_nil) (by simpa using ends))
    exact ⟨s, .same ready, by simpa [boolToU32] using (valued [number (.I32 1)] one.symm (.inr ⟨[], rfl⟩)).higher (Nat.le_of_lt less)⟩
  · obtain ⟨_, _, _, no, leaves, ends⟩ := choice_ends (stack := []) (c := 0) (by exact values_within (given := [.CONST (.I32 0)]) (values_cons (by simp [instr_is_val]) values_nil) ends)
    obtain ⟨rfl, rfl⟩ := ends_done no
    cases leaves
    have stand : StandAll (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) s.turned)) s.turned [.text, .text] [.text a, .text b] [w, v] :=
      .cons (one := [v]) (more := [w]) (.text is_a.turned) (.cons (one := [w]) (more := []) (.text is_b.turned) .nil)
    have ready2 : (layout.heap (runtime_from (mine := mine) (other := other) (functions := functions) (first := first) s.turned)).ready s.turned := ⟨ready'.1, ready'.2.1, Spares.same⟩
    have start := stand.entered (declared := declared) (names := [firstText, secondText]) (state := state) (by simp) rfl rfl (by decide) (held_alike (one := runtime) (two := runtime_from s.turned) rfl held)
    have returned := body_meets (d := d) (under := under) (rest := rest) (own := own) (final := final) (outcome := outcome) (gives := .truth) (carries s.turned) (by omega) (fun e low => (calls_meet (carries s.turned) e (by omega)).1) (fun e low => (calls_meet (carries s.turned) e (by omega)).2)
      one fits compiled ready2 start (by exact ends) (Nat.le_of_lt less) fallen valued called
    obtain ⟨last, out, ends, is, objects, globals⟩ := (Kernel.Runtime.comparing_is (state := { state with locals := [(firstText, .text a), (secondText, .text b)] }) is_a.few is_b.few rfl (by simp [State.read, List.lookup, firstText, secondText])).ends
    obtain ⟨s', vs, value, quiet, rfl, stands, h⟩ := runtime_returned (s := s) (good := fun _ value => value = .truth (a = b)) (inner := { state with locals := [(firstText, .text a), (secondText, .text b)] }) (held.outside.as rfl rfl) ready ⟨last, out, _, [], ends, is, by simpa using numbering.grown ⟨[], by simp [objects]⟩ globals, nofun, rfl⟩ returned
    cases stands
    exact ⟨s', quiet, h⟩
rests_on equates
end Layout
end Language.Wasm
