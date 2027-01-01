/- Every finished run of code that stands for forms does what the forms mean. The specification knows no run that stops for
   want of room: that a machine may do so is said where wasmtime is said to keep to the specification. -/
import compiled
import spans
import closures
import texts
import WasmPi.Execution.Modules
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (limitOf Form Value State Pattern Program Give Stops Sieve Taken unmeant_much naming_much operate_much)

variable {functions : Array funcinst}

/-- A function's parameters in its first locals. -/
def entered (from_place : Nat) : List String → List Ty → Slots
  | name :: names, type :: types => (name, UInt32.ofNat from_place, type) :: entered (from_place + 1) names types
  | _, _ => []

/-- A program's functions as a module has them: each at its place, its code standing for its body; and what they share. -/
structure Carries (program : Program) (functions : Array funcinst) (m : moduleinst) (heap : Heap functions) (signatures : Module) : Prop where
  /-- the forms are run on a machine, which has only so much room -/
  machine : program.room ≠ .endless
  serves : heap.Serves m signatures.toPlaces program.room
  tagged : heap.Tagged
  unwraps : ∀ word, ∀ x ∈ signatures.unwrapping word, heap.Unwraps m word x
  slices : ∀ item, ∀ x ∈ signatures.slicing item, heap.Operates m x "list_slice" [.list item, .int, .int] (.list item)
  /-- a call that stands in the code as what the function does ends as that does -/
  operator : ∀ key forms form, signatures.operator key forms = some form → ∀ state after ending, Language.Forms.Ends program state form after ending → Language.Forms.Ends program state (.call key forms) after ending
  constant : ∀ key form, signatures.constant key = some form → (∃ value, ∀ state, Language.Forms.Ends program state form state (.value value)) ∧ ∃ name, program.function key = some ⟨name, [], form⟩
  defined : ∀ key body, signatures.defined key = some body → program.function key = some body
  helpers : ∀ operation takes, ∀ signature ∈ signatures.helpers operation takes, heap.Operates m signature.place operation takes signature.gives
  /-- a function's code does what its forms say, or calls another that has them -/
  function : ∀ key signature, signature ∈ signatures.functions key → ∃ address callee body place declared code takes gives,
    m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.CODE = .wasm ⟨place, declared, code⟩ ∧ callee.MODULE = m ∧
    expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length ∧ (∀ type ∈ signature.takes, type ≠ .nothing) ∧
    program.function key = some body ∧ body.parameters.length = signature.takes.length ∧ signature.takes.length < 2 ^ 32 ∧
    ∃ form type after, (form = body.body ∨ form = .give body.body ∨ body.parameters.Nodup ∧ form = .call key (body.parameters.map .name)) ∧ signature.gives.or_never type ∧
      Compiled signatures (takes.length + declared.length) signature.gives true [] (entered 0 body.parameters signature.takes) [form] [type] code after
  /-- a function that keeps some variables is given the struct of these and takes them out of it first -/
  keeping : ∀ key made inner, signatures.closures.lookup key = some made → made.kept = some inner → ∀ own ∈ made.owns, ∃ taken address callee body place declared code takes gives places,
    own.takes = .inner key :: taken ∧ (∀ type ∈ taken, type ≠ .nothing) ∧ taken.length + 1 < 2 ^ 32 ∧ m.FUNCS[own.place.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧
    expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = taken.length + 1 ∧ gives.length = own.gives.size ∧ callee.CODE = .wasm ⟨place, declared, retrieved inner 0 places ++ code⟩ ∧
    program.function key = some body ∧ body.parameters.length = taken.length ∧
    places.length = made.captured.length ∧ places.length < 2 ^ 32 ∧ places.Nodup ∧ (∀ place ∈ places, taken.length < place.toNat ∧ place.toNat < takes.length + declared.length) ∧
    ∃ type after, own.gives.or_never type ∧
      Compiled signatures (takes.length + declared.length) own.gives true [] (kept_slots made.captured places ++ entered 1 body.parameters taken) [body.body] [type] code after
  /-- the function that stands in the table for one used as a value hands its parameters on to that function itself, with the struct of what it keeps where it keeps some -/
  applied : ∀ key made slot word, signatures.closures.lookup key = some made → (slot, word) ∈ made.slots → ∃ kind x address callee place takes gives, signatures.kinds.lookup word = some kind ∧ signatures.table.items[slot]? = some x ∧
    m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ callee.MODULE = m ∧ m.TYPES[kind.place.toNat]? = some callee.TYPE ∧ Deftype_ok {} callee.TYPE ∧
    expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = kind.takes.length + 1 ∧ gives.length = kind.gives.size ∧ (∀ type ∈ kind.takes, type ≠ .nothing) ∧ kind.takes.length + 1 < 2 ^ 32 ∧
    match made.kept with
    | none => ∃ own ∈ signatures.functions key, own.takes = kind.takes ∧ own.gives = kind.gives ∧ callee.CODE = .wasm ⟨place, [], passed 1 kind.takes.length ++ [.CALL own.place]⟩
    | some inner => ∃ own ∈ made.owns, own.takes = .inner key :: kind.takes ∧ own.gives = kind.gives ∧
      callee.CODE = .wasm ⟨place, [], .LOCAL_GET 0 :: .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX inner)), rfl⟩ :: (passed 1 kind.takes.length ++ [.CALL own.place])⟩

variable {program : Program} {m : moduleinst} {heap : Heap functions} {signatures : Module}

theorem Carries.sieves (carries : Carries program functions m heap signatures) : Sieving.Serves { signatures.toSieving with called } heap m program.room := ⟨carries.serves, carries.tagged, carries.unwraps, carries.slices⟩

theorem StandAll.length (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) : vs.length = types.length ∧ values.length = types.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons one _ ih =>
    obtain ⟨v, rfl⟩ := one.single (known _ (by simp))
    have := ih fun type member => known type (by simp [member])
    simp [this.1, this.2]

theorem Module.signed_keeping {m : Module} (h : signature ∈ m.signed (.keeping key)) : ∃ made inner, m.closures.lookup key = some made ∧ made.kept = some inner ∧ signature ∈ made.owns := by
  simp only [signed] at h
  split at h
  · next made known =>
    split at h
    · next kept => obtain ⟨inner, kept⟩ := Option.isSome_iff_exists.mp kept; exact ⟨made, inner, known, kept, by simpa using h⟩
    · cases h
  · cases h
/-- Each function the code calls is there and takes what its signature says. -/
theorem Carries.signed (carries : Carries program functions m heap signatures) {called : Called} (known : signature ∈ signatures.signed called) :
    ∃ address callee takes gives, m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = signature.takes.length ∧
      ∀ type ∈ signature.takes, type ≠ .nothing := by
  cases called with
  | named key =>
    obtain ⟨address, callee, _, _, _, _, takes, gives, at_address, found, _, _, type, _, count, some_values, _⟩ := carries.function _ _ known
    exact ⟨address, callee, takes, gives, at_address, found, type, count, some_values⟩
  | keeping key =>
    obtain ⟨made, inner, is_made, kept, among⟩ := Module.signed_keeping known
    obtain ⟨taken, address, callee, _, _, _, _, takes, gives, _, is, some_values, _, at_address, found, _, type, count, _⟩ := carries.keeping _ _ _ is_made kept _ among
    exact ⟨address, callee, takes, gives, at_address, found, type, by simp [is, count], by simpa [is] using some_values⟩

/-- A part of several values. -/
theorem StandAll.part (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) :
    ∀ (i : Nat) type part v, types[i]? = some type → values[i]? = some part → vs.reverse[i]? = some v → Stands heap s type part [v] := by
  induction h with
  | nil => intro i _ _ _ none; simp at none
  | cons one _ ih =>
    intro i type part v is_type is_part is_v
    obtain ⟨w, rfl⟩ := one.single (known _ (by simp))
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at is_v
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at is_type is_part is_v; subst is_type is_part is_v; exact one
    | succ i => exact ih (fun type member => known type (by simp [member])) i _ _ _ (by simpa using is_type) (by simpa using is_part) (by simpa using is_v)

/-- The arguments of a call are what its parameters hold. -/
theorem entered_holds (h : StandAll heap s types values vs) (known : ∀ type ∈ types, type ≠ .nothing) : ∀ {names : List String} {from_place} {locals : Locals}, names.length = types.length →
    from_place + types.length < 2 ^ 32 → (∀ i v, vs.reverse[i]? = some v → locals[from_place + i]? = some (some v)) →
    ∀ key place type, (entered from_place names types).lookup key = some (place, type) → ∃ name value v, key = .own name ∧ (names.zip values).lookup name = some value ∧ At locals place v ∧ Stands heap s type value [v] := by
  induction h with
  | nil => intro names _ _ size; cases names <;> simp [entered] at size ⊢
  | cons one more ih =>
    intro names from_place locals size few there key place type found
    cases names with
    | nil => simp at size
    | cons name names =>
      obtain ⟨v, rfl⟩ := one.single (known _ (by simp))
      simp only [List.length_cons] at few size
      rw [entered, List.lookup_cons] at found
      split at found
      · next is =>
        cases found
        refine ⟨name, _, v, by simpa using is, by simp, ?_, one⟩
        have := there 0 v (by simp)
        rw [At, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact this
      · next is =>
        obtain ⟨other, value, w, same, read, more⟩ := ih (fun type member => known type (by simp [member])) (by omega) (by omega)
          (fun i v h => by have := there (i + 1) v (by simpa using h); rw [← this]; congr 1; omega) key place type found
        subst same
        have apart : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => by simp [same] at is
        exact ⟨other, value, w, rfl, by rw [List.zip_cons_cons, List.lookup_cons, apart]; exact read, more⟩

theorem ends_pushed (h : Within d z (pushed stack) (pushed vs ++ rest) after outcome) : Within d z (pushed (vs ++ stack)) rest after outcome := by
  rw [pushed_append]; exact values_within pushed_values h

/-- A place below a small limit is small, and so is the next. -/
theorem low_words {i n : Int} (h : Language.Forms.inWord n = true) (low : 0 ≤ i) (small : n < 2 ^ 62 → i < 2 ^ 62) : Language.Forms.inWord i = true ∧ Language.Forms.inWord n = true := by
  simp [Language.Forms.inWord] at h ⊢; omega
theorem in_word_from {i : Int} (low : 0 ≤ i) (less : i < 2 ^ 62) : Language.Forms.inWord i = true := by
  simp [Language.Forms.inWord]; omega
/-- On a machine an operation needs more room than it is said to have, or does what it does. -/
theorem operate_cases (_ : program.room ≠ .endless) (state : State) (operation : String) (values : List Value) :
    program.operate state operation values = (state, .stuck Language.Forms.unsaid) ∨ program.outgrown state operation values = false ∧ program.operate state operation values = state.operate operation values := by
  unfold Program.operate
  cases outgrown : program.outgrown state operation values <;> simp
theorem said_on_machine (machine : program.room ≠ .endless) {state : State} (fits : program.outgrown state operation values = false) : state.outgrown operation values = false := by
  unfold Program.outgrown at fits; split at fits
  · next is => exact absurd is machine
  all_goals exact (Bool.or_eq_false_iff.mp fits).1

theorem byte_said {state : State} {text : String} {place : Int} (low : 0 ≤ place) (there : text.toUTF8.toList[place.toNat]? = some b) :
    state.operate "array.get_u" [.text text, .int place] = (state, .value (.int b.toNat)) := by
  show (state, if place < 0 then _ else _) = _
  rw [ite_eq_right (Int.not_lt.mpr low), there]
/-- A byte a machine is said to read stands in its text. -/
theorem byte_inside {state : State} {text : String} {place : Int} (fits : state.outgrown "array.get_u" [.text text, .int place] = false) : 0 ≤ place ∧ place.toNat < text.toUTF8.size := by
  have length : text.toUTF8.toList.length = text.toUTF8.size := by rw [_root_.Wasm.ByteArray.toList_eq_data_toList]; rfl
  have means : state.operate "array.get_u" [.text text, .int place] = (state, if place < 0 then .stuck Language.Forms.pastText else match text.toUTF8.toList[place.toNat]? with | some byte => .value (.int byte.toNat) | none => .stuck Language.Forms.pastText) := rfl
  rw [State.outgrown, means] at fits
  · refine ⟨Int.not_lt.mp fun low => by simp [low] at fits, Nat.not_le.mp fun past => ?_⟩
    rw [List.getElem?_eq_none (by omega)] at fits
    split at fits <;> simp_all
  all_goals nofun
/-- A part a machine is said to take of a text stands in it. -/
theorem view_inside {state : State} {text : String} {start stop : Int} (fits : state.outgrown "text.view" [.text text, .int start, .int stop] = false) :
    ∃ part, Language.Forms.viewed text start stop = some part ∧ state.operate "text.view" [.text text, .int start, .int stop] = (state, .value (.text part)) := by
  have means : state.operate "text.view" [.text text, .int start, .int stop] = (state, match Language.Forms.viewed text start stop with | some part => .value (.text part) | none => .stuck Language.Forms.pastText) := rfl
  rw [State.outgrown, means] at fits
  · cases is : Language.Forms.viewed text start stop with
    | some part => exact ⟨part, rfl, by rw [means, is]⟩
    | none => simp [is] at fits
  all_goals nofun
/-- What a machine word's own operation is said to give is a value. -/
theorem worded_said (known : wordMachine operation = some machine) {state : State} (fits : state.outgrown operation [x, y] = false) :
    ∃ value, state.operate operation [x, y] = (state, .value value) ∧ Language.Forms.worded operation [x, y] = .value value := by
  have means : state.operate operation [x, y] = (state, Language.Forms.worded operation [x, y]) := by
    clear fits; unfold wordMachine at known; split at known <;> first | rfl | (cases known; done)
  have fits : (match Language.Forms.worded operation [x, y] with | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2) | .stuck why => decide (why = Language.Forms.pastText ∨ why = Language.Forms.pastWord ∨ why = Language.Forms.pastMemory ∨ why = Language.Forms.noMeaning) | _ => false) = false := by
    refine Eq.trans ?_ fits; clear fits means; unfold wordMachine at known; split at known <;> first | rfl | (cases known; done)
  obtain ⟨own, listed⟩ : ∃ own, Language.Forms.wordRows.lookup operation = some own := by
    clear fits means; unfold wordMachine at known; split at known <;> first | exact ⟨_, rfl⟩ | (cases known; done)
  simp only [Language.Forms.worded, listed] at means fits ⊢
  cases a : x.inside with
  | none => simp [a] at fits
  | some a' => cases b : y.inside with
    | none => simp [a, b] at fits
    | some b' => exact ⟨_, by rw [means, a, b], rfl⟩
/-- An operation on ints says nothing of a word that is the word of none. -/
theorem row_much (known : rowOf operation = some row) (one : Stands heap s .int x vs) (two : Stands heap s .int y ws) (state : State) :
    state.outgrown operation [x, y] = true ∨ ∃ a b u v, x = .int a ∧ y = .int b ∧ vs = [int64 u] ∧ ws = [int64 v] ∧ heap.holds s u a ∧ heap.holds s v b := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  rcases one.whole with ⟨a, u, rfl, rfl, is_a⟩ | ⟨a, rfl⟩ <;> rcases two.whole with ⟨b, v, rfl, rfl, is_b⟩ | ⟨b, rfl⟩
  · exact .inr ⟨a, b, u, v, rfl, rfl, rfl, rfl, is_a, is_b⟩
  all_goals exact .inl (by cases row <;> rfl)
theorem equal_much (apart : Bool) (one : Stands heap s .int x vs) (two : Stands heap s .int y ws) (state : State) :
    state.outgrown (if apart then "i64.ne" else "i64.eq") [x, y] = true ∨ ∃ a b u v, x = .int a ∧ y = .int b ∧ vs = [int64 u] ∧ ws = [int64 v] ∧ heap.holds s u a ∧ heap.holds s v b := by
  rcases one.whole with ⟨a, u, rfl, rfl, is_a⟩ | ⟨a, rfl⟩ <;> rcases two.whole with ⟨b, v, rfl, rfl, is_b⟩ | ⟨b, rfl⟩
  · exact .inr ⟨a, b, u, v, rfl, rfl, rfl, rfl, is_a, is_b⟩
  all_goals exact .inl (by cases apart <;> rfl)
/-- What a machine has room for and its words hold, any program is said to do. -/
theorem said_of_inside (program : Program) {state : State} (fits : state.outgrown operation values = false) (small : Language.Forms.inside operation values = true) : program.outgrown state operation values = false := by
  unfold Program.outgrown; split <;> simp_all
/-- A row's value is what the operation gives. -/
theorem row_operates (known : rowOf operation = some row) (some_divisor : row.divides = true → b ≠ 0) (state : State) : state.operate operation [.int a, .int b] = (state, .value (row.gives a b)) := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  cases row <;> first | rfl | simp [Row.name, State.operate, Language.Forms.outside, Language.Forms.operation, Row.gives, some_divisor rfl]
/-- Where the machine's own instruction does not do a row, a machine keeps its result. -/
theorem Carries.slow {slow : funcidx} (carries : Carries program functions m heap signatures) (known : rowOf operation = some row) (among : slow ∈ signatures.slow row) (some_divisor : row.divides = true → b ≠ 0) {state : State}
    (fits : program.outgrown state operation [.int a, .int b] = false) :
    Language.Forms.inside row.name [.int a, .int b] = true ∨ ∃ ints, heap.Slow ints m row slow ∧ row.kept ints a b := by
  have named : row.name = operation := by simpa using List.find?_some known
  have means := row_operates (a := a) known some_divisor state
  subst named
  unfold Program.outgrown at fits
  split at fits
  · next is => exact absurd is carries.machine
  · next ints is =>
    simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true, means] at fits
    refine fits.2.imp id fun kept => ?_
    simp only [Language.Forms.keeps, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at kept
    exact ⟨ints, carries.serves.slow ints is row kept.1 _ among, fun n gives => by simpa [gives] using kept.2⟩
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at fits
    exact .inl fits.2
theorem outgrown_is (known : rowOf operation = some row) (state : State) : state.outgrown operation [.int a, .int b] = match (state.operate operation [.int a, .int b]).2 with | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2) | _ => false := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named; cases row <;> first | rfl | (by_cases zero : b = 0 <;> simp [Row.name, State.outgrown, State.operate, Language.Forms.outside, Language.Forms.operation, zero])
theorem row_asked (known : rowOf operation = some row) (some_divisor : row.divides = true → b ≠ 0) {state : State} (fits : state.outgrown operation [.int a, .int b] = false) : row.asked a b := by
  refine ⟨some_divisor, fun n is => ?_⟩
  have means := row_operates (a := a) known some_divisor state
  rw [outgrown_is known, means, is] at fits
  simpa using fits
/-- What words alone do touches nothing that is shared with the host. -/
theorem outside_inside {world : Language.Host.World} (small : Language.Forms.inside operation values = true) : Language.Forms.outside world operation values = (world, Language.Forms.operation operation values) := by
  unfold Language.Forms.outside
  split <;> first | rfl | exact nomatch small
/-- Of a value that is no int, neither whether its box is an int's nor what that box holds has a meaning. -/
theorem no_int_much {state : State} {value : Value} (none : ∀ n, value ≠ .int n) :
    state.outgrown "boxed_test" [value, .text "int"] = true ∧ state.outgrown "held_value" [value, .text "int"] = true := by
  cases value <;> first | exact ⟨rfl, rfl⟩ | exact (none _ rfl).elim
/-- The texts an operation names after its operands. -/
theorem gives_named {program : Program} {state after : State} {forms : List Form} {values : List Value} (h : Give program state forms after values) (words : List String) :
    Give program state (forms ++ words.map .text) after (values ++ words.map .text) := by
  have texts : ∀ words : List String, Give program after (words.map .text) after (words.map .text) := fun words => by
    induction words with
    | nil => exact .nil
    | cons _ _ ih => exact .cons .text ih
  exact h.append (texts words)
/-- What is computed ahead is what the operation gives, in any state, where anything is said of it. -/
theorem computed_is (h : computed operation values = some value) (machine : program.room ≠ .endless) (state : State) :
    program.operate state operation values = (state, .value value) ∨ program.operate state operation values = (state, .stuck Language.Forms.unsaid) := by
  refine (operate_cases machine state operation values).symm.imp_left fun ⟨_, same⟩ => same.trans ?_
  unfold computed at h
  split at h <;> try cases h
  next numbers =>
  obtain ⟨small, numbers⟩ := Bool.and_eq_true_iff.mp numbers
  have means : state.operate operation values = (state, Language.Forms.operation operation values) := by
    rcases Bool.or_eq_true_iff.mp small with small | rowed
    · unfold State.operate
      split <;> first | (rw [outside_inside small]; done) | simp at numbers
    · obtain ⟨row, known⟩ := Option.isSome_iff_exists.mp rowed
      clear rowed small
      have named : row.name = operation := by simpa using List.find?_some known
      subst named
      cases row <;> (unfold State.operate; split <;> first | rfl | simp_all [Row.name])
  rw [means]
  split at h <;> cases h
  all_goals next is => rw [is]
/-- What stands for a constant is what its global may hold, and the other way round. -/
theorem Stands.fills (h : Stands heap s (kept_type value) value vs) : ∃ v, vs = [v] ∧ Fills heap.holds heap.text s v value := by
  cases value
  case text => cases h with | text is => exact ⟨_, rfl, is⟩
  all_goals obtain ⟨word, rfl, holds⟩ := h.is_word; exact ⟨_, rfl, word, rfl, holds⟩
theorem Stands.filled (h : Fills heap.holds heap.text s v value) : Stands heap s (kept_type value) value [v] := by
  cases value
  case text => exact .text h
  all_goals obtain ⟨word, rfl, holds⟩ := h; exact .of_word holds
/-- A form of numbers alone gives its number, a text itself, where anything is said of it; only a function's body gives names values. -/
theorem numbered_ends (carries : Carries program functions m heap signatures) : ∀ fuel {own known form value}, numbered signatures own fuel known form = some value → ∀ state : State, (∀ key value, known.lookup key = some value → state.read key = some value) →
    ∃ after ending, { after with locals := state.locals } = state ∧ (own = false → after = state ∧ ending = .value value) ∧ (ending = .value value ∨ ending = .given value) ∧
      (Language.Forms.Ends program state form after ending ∨ Language.Forms.Ends program state form after (.stuck Language.Forms.unsaid)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro own known form value h state reads
    refine ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, ?_⟩
    cases form <;> simp only [numbered, Option.some.injEq, reduceCtorEq] at h
    · subst h; exact .inl .number
    · subst h; exact .inl .text
    · exact .inl (.name (reads _ _ h))
  | succ fuel ih =>
    intro own known form value h state reads
    have still : ∀ {form value}, numbered signatures false fuel known form = some value → Language.Forms.Ends program state form state (.value value) ∨ Language.Forms.Ends program state form state (.stuck Language.Forms.unsaid) := by
      intro form value is
      obtain ⟨after, ending, _, same, _, ends⟩ := ih is state reads
      obtain ⟨rfl, rfl⟩ := same rfl; exact ends
    have all : ∀ {forms values}, forms.mapM (numbered signatures false fuel known) = some values → Give program state forms state values ∨ Stops program state forms state (.stuck Language.Forms.unsaid) := by
      intro forms
      induction forms with
      | nil => intro _ h; cases h; exact .inl .nil
      | cons form forms more =>
        intro values h
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨one, is, rest, are, rfl⟩ := h
        rcases still is with gives | much
        · exact (more are).imp (.cons gives) (Stops.later (.cons gives .nil))
        · exact .inr (much.stops (by simp)).here
    unfold numbered at h
    split at h
    · cases h; exact ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, .inl .number⟩
    · cases h; exact ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, .inl .text⟩
    · exact ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, .inl (.name (reads _ _ h))⟩
    · next same =>
      cases same
      split at h <;> try cases h
      next are =>
      refine ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, ?_⟩
      rcases all are with are | much
      · exact (computed_is h carries.machine state).imp (.prim are · (by simp)) (.prim are · (by simp))
      · exact .inr much.prim.ends
    · next same =>
      cases same
      split at h <;> try cases h
      all_goals
        next is =>
        rcases still is with chosen | much
        · obtain ⟨after, ending, back, same, called, ends⟩ := ih h state reads
          exact ⟨after, ending, back, same, called, ends.imp (.choose chosen) (.choose chosen)⟩
        · exact ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, .inr (much.stops (by simp)).choose.ends⟩
    · next same =>
      cases same
      split at h <;> try cases h
      next defined are =>
      split at h <;> try cases h
      next sizes =>
      rcases all are with are | much
      · obtain ⟨after, ending, back, _, gives_it, ends⟩ := ih h { state with locals := _ } fun _ _ is => is
        have back : { after with locals := state.locals } = state := congrArg (fun now : State => { now with locals := state.locals }) back
        exact ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, ends.imp (fun gives => by
            have is : Language.Forms.called ending = .value value := by rcases gives_it with rfl | rfl <;> rfl
            have := Language.Forms.Ends.call are (carries.defined _ _ defined) sizes gives (by simp [is])
            rw [back, is] at this; exact this) fun much => by
            have := Language.Forms.Ends.call are (carries.defined _ _ defined) sizes much (by simp [Language.Forms.called])
            rw [back] at this; exact this⟩
      · exact ⟨state, _, rfl, fun _ => ⟨rfl, rfl⟩, .inl rfl, .inr much.call.ends⟩
    · cases ‹fuel + 1 = _›
      obtain ⟨after, ending, back, _, gives_it, ends⟩ := ih h state reads
      refine ⟨after, ending, back, nofun, gives_it, ends.imp (fun gives => ?_) fun much => (much.stops (by simp)).block.ends⟩
      rcases gives_it with rfl | rfl
      · exact .block (.cons gives .nil)
      · exact (gives.stops (by simp)).block.ends
    · cases ‹fuel + 1 = _›
      split at h <;> try cases h
      next is =>
      rcases still is with gives_first | much
      · obtain ⟨after, ending, back, _, gives_it, ends⟩ := ih h (state.write _ _) fun key value there => by
          rw [Language.Forms.read_write]
          simp only [List.lookup] at there
          split at there
          · next same => rw [ite_eq_left (by simpa using same)]; exact there
          · next other => rw [ite_eq_right (by simpa using other)]; exact reads _ _ there
        refine ⟨after, ending, congrArg (fun now : State => { now with locals := state.locals }) back, nofun, gives_it, ends.imp (fun gives => ?_) fun much => (stops_block (.cons gives_first.set .nil) (much.stops (by simp))).ends⟩
        rcases gives_it with rfl | rfl
        · exact (give_block (.cons gives_first.set .nil) (.cons gives .nil)).ends
        · exact (stops_block (.cons gives_first.set .nil) (gives.stops (by simp))).ends
      · exact ⟨state, _, rfl, nofun, .inl rfl, .inr (much.stops (by simp)).set.here.block.ends⟩
    · cases ‹fuel + 1 = _›
      split at h <;> try cases h
      · next is =>
        rcases still is with yes | much
        · rcases still h with gives | much
          · have leaves : Language.Forms.Ends program state _ state (.given value) := ((gives.give.stops (by simp)).block).ends
            exact ⟨state, _, rfl, nofun, .inr rfl, .inl ((yes.choose (no := .nothing) leaves).stops (by simp)).here.block.ends⟩
          · have leaves : Language.Forms.Ends program state _ state (.stuck Language.Forms.unsaid) := ((much.stops (by simp)).give.block).ends
            exact ⟨state, _, rfl, nofun, .inl rfl, .inr ((yes.choose (no := .nothing) leaves).stops (by simp)).here.block.ends⟩
        · exact ⟨state, _, rfl, nofun, .inl rfl, .inr (much.stops (by simp)).choose.here.block.ends⟩
      · next is =>
        rcases still is with no | much
        · obtain ⟨after, ending, back, _, gives_it, ends⟩ := ih h state reads
          refine ⟨after, ending, back, nofun, gives_it, ends.imp (fun gives => ?_) fun much => (stops_block (.cons (no.choose Language.Forms.Ends.nothing) .nil) (much.stops (by simp))).ends⟩
          rcases gives_it with rfl | rfl
          · exact (give_block (.cons (no.choose Language.Forms.Ends.nothing) .nil) (.cons gives .nil)).ends
          · exact (stops_block (.cons (no.choose Language.Forms.Ends.nothing) .nil) (gives.stops (by simp))).ends
        · exact ⟨state, _, rfl, nofun, .inl rfl, .inr (much.stops (by simp)).choose.here.block.ends⟩
    · cases h
theorem numbered_is (carries : Carries program functions m heap signatures) (fuel : Nat) (h : numbered signatures false fuel known form = some value) (state : State) (reads : ∀ key value, known.lookup key = some value → state.read key = some value) :
    Language.Forms.Ends program state form state (.value value) ∨ Language.Forms.Ends program state form state (.stuck Language.Forms.unsaid) := by
  obtain ⟨after, ending, _, same, _, ends⟩ := numbered_ends carries fuel h state reads
  obtain ⟨rfl, rfl⟩ := same rfl; exact ends
theorem row_means {row : Row} (right : row.right heap a b s value) : Stands heap s row.ty (row.gives a b) [value] := by
  cases row
  case below | not_above | above | not_below => rw [show value = _ from right]; exact .truth
  all_goals obtain ⟨word, rfl, holds⟩ := right; exact .int holds

/-- A row that divides by 0 stops. -/
theorem row_stops {a : Int} (known : rowOf operation = some row) (divides : row.divides = true) : ∃ why, ∀ state : State, state.operate operation [.int a, .int 0] = (state, .stopped why) := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  cases row <;> first | cases divides; done | exact ⟨_, fun _ => rfl⟩

/-- Where no guard of a row can fail its machine instruction alone does the row's operation, or traps where the row stops. -/
theorem bare_ends {m : moduleinst} {locals : Locals} {stack : List val} (known : rowOf operation = some row) (bare : row.bare x y = some type) (ready : heap.ready s) (one : heap.holds s u a) (few : a.natAbs < 2 ^ x) (two : heap.holds s v b) (few' : b.natAbs < 2 ^ y)
    (h : Within d (s, ⟨locals, m⟩) (pushed (int64 v :: int64 u :: stack)) (row.machine :: rest) after outcome) :
    (∃ gives value, (∀ state : State, state.operate operation [.int a, .int b] = (state, .value gives)) ∧ Stands heap s type gives [value] ∧ Within d (s, ⟨locals, m⟩) (pushed (value :: stack)) rest after outcome) ∨
    row.divides = true ∧ b = 0 ∧ after = ((s : store), ⟨locals, m⟩) ∧ outcome = .trap := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  have within {bits more n} (few : n < 2 ^ bits) (less : bits ≤ more) : n < 2 ^ more := Nat.lt_of_lt_of_le few (Nat.pow_le_pow_right (by decide) less)
  have read {word : u64} {n : Int} {bits : Nat} (holds : heap.holds s word n) (few : n.natAbs < 2 ^ bits) (less : bits ≤ 62) (apart : bits ≠ 62) : word.toBitVec.toInt = n ∧ Small n := by
    have := within few (show bits ≤ 61 by omega)
    have small : Small n := by unfold Small; omega
    exact ⟨heap.small_word ready holds small, small⟩
  have gives {word : u64} {n : Int} {bits : Nat} (is : word.toBitVec.toInt = n) (few : n.natAbs < 2 ^ bits) (less : bits < 62) : Stands heap s (.small bits) (.int n) [int64 word] := by
    have := within few (show bits ≤ 61 by omega)
    exact .small ((heap.small ready (by rw [is]; unfold Small; omega)).mpr is) few
  have twice {bits : Nat} : 2 ^ (bits + 1) = 2 * 2 ^ bits := by rw [Nat.pow_succ]; omega
  have most_x : x ≤ max x y := Nat.le_max_left ..
  have most_y : y ≤ max x y := Nat.le_max_right ..
  have compared (operation : irelop) (yes : Bool) (machine : row.machine = .RELOP (.inn .I64) (.int operation)) (is : irelop_i64 operation u v = boolToU32 yes) :
      Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 yes)) :: stack)) rest after outcome := by
    rw [← is]; rw [machine] at h; exact straight_ends (code := [.RELOP (.inn .I64) (.int operation)]) rfl h
  have computed (operation : ibinop) (word : u64) (machine : row.machine = .BINOP (.inn .I64) (.int operation)) (is : binopTyped (.inn .I64) (.int operation) (.I64 u) (.I64 v) = [.I64 word]) :
      Within d (s, ⟨locals, m⟩) (pushed (int64 word :: stack)) rest after outcome := by
    rw [machine] at h; exact straight_ends (code := [.BINOP (.inn .I64) (.int operation)]) (by rw [straight]; simp only [is]; rfl) h
  cases row <;> simp only [Row.bare, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at bare <;> obtain ⟨room, rfl⟩ := bare
  case sum =>
    obtain ⟨p, p'⟩ := read one few (by omega) (by omega)
    obtain ⟨q, q'⟩ := read two few' (by omega) (by omega)
    have := within few most_x; have := within few' most_y
    exact .inl ⟨_, _, fun _ => rfl, gives (word := u + v) (by rw [UInt64.toBitVec_add, sum_exact (p ▸ p') (q ▸ q'), p, q]) (by rw [twice]; omega) (by omega), computed .ADD _ rfl rfl⟩
  case difference =>
    obtain ⟨p, p'⟩ := read one few (by omega) (by omega)
    obtain ⟨q, q'⟩ := read two few' (by omega) (by omega)
    have := within few most_x; have := within few' most_y
    exact .inl ⟨_, _, fun _ => rfl, gives (word := u - v) (by rw [UInt64.toBitVec_sub, difference_exact (p ▸ p') (q ▸ q'), p, q]) (by rw [twice]; omega) (by omega), computed .SUB _ rfl rfl⟩
  case product =>
    obtain ⟨p, _⟩ := read one few (by omega) (by omega)
    obtain ⟨q, _⟩ := read two few' (by omega) (by omega)
    have size : (a * b).natAbs < 2 ^ (x + y) := by rw [Int.natAbs_mul, Nat.pow_add]; exact Nat.mul_lt_mul'' few few'
    have := within size (show x + y ≤ 61 by omega)
    exact .inl ⟨_, _, fun _ => rfl, gives (word := u * v) (by rw [UInt64.toBitVec_mul, BitVec.toInt_mul, p, q]; exact fits (by omega) (by omega)) size room, computed .MUL _ rfl rfl⟩
  case remainder =>
    obtain ⟨p, p'⟩ := read one few (by omega) (by omega)
    obtain ⟨q, _⟩ := read two few' (by omega) (by omega)
    by_cases zero : b = 0
    · subst zero
      refine .inr ⟨rfl, rfl, ?_⟩
      exact machine_traps rfl (.inr rfl) q h
    · obtain ⟨w, computes, is⟩ := remainder_word (u := u) (v := v) (by rw [q]; exact zero)
      rw [p, q] at is
      have divisor_size := Int.natAbs_tmod a b
      have small := Nat.mod_le a.natAbs b.natAbs
      have := within few (show x ≤ 61 by omega)
      exact .inl ⟨_, _, fun _ => by simp [Row.name, State.operate, Language.Forms.outside, Language.Forms.operation, zero], .int ((heap.small ready (by rw [is]; unfold Small; omega)).mpr is), computed (.REM .S) w rfl computes⟩
  all_goals
    obtain ⟨p, p'⟩ := read one few (by omega) (by omega)
    obtain ⟨q, q'⟩ := read two few' (by omega) (by omega)
  case both =>
    exact .inl ⟨_, _, fun _ => rfl, .int ((heap.small (word := u &&& v) ready (by rw [UInt64.toBitVec_and]; exact and_small (p ▸ p') (q ▸ q'))).mpr (by rw [UInt64.toBitVec_and, and_exact, p, q])), computed .AND _ rfl rfl⟩
  case either =>
    exact .inl ⟨_, _, fun _ => rfl, .int ((heap.small (word := u ||| v) ready (by rw [UInt64.toBitVec_or]; exact or_small (p ▸ p') (q ▸ q'))).mpr (by rw [UInt64.toBitVec_or, or_exact, p, q])), computed .OR _ rfl rfl⟩
  case differing =>
    exact .inl ⟨_, _, fun _ => rfl, .int ((heap.small (word := u ^^^ v) ready (by rw [UInt64.toBitVec_xor]; exact xor_small (p ▸ p') (q ▸ q'))).mpr (by rw [UInt64.toBitVec_xor, xor_exact, p, q])), computed .XOR _ rfl rfl⟩
  case below => exact .inl ⟨_, _, fun _ => rfl, .truth, compared (.LT .S) (decide (a < b)) rfl (by rw [← p, ← q, ← signed_int, ← signed_int]; rfl)⟩
  case not_above => exact .inl ⟨_, _, fun _ => rfl, .truth, compared (.LE .S) (decide (a ≤ b)) rfl (by rw [← p, ← q, ← signed_int, ← signed_int]; rfl)⟩
  case above => exact .inl ⟨_, _, fun _ => rfl, .truth, compared (.GT .S) (decide (a > b)) rfl (by rw [← p, ← q, ← signed_int, ← signed_int]; rfl)⟩
  case not_below => exact .inl ⟨_, _, fun _ => rfl, .truth, compared (.GE .S) (decide (a ≥ b)) rfl (by rw [← p, ← q, ← signed_int, ← signed_int]; rfl)⟩

/-! ### What a run of code comes to -/

/-- The run leaves the code as the forms do: it returns a value of the function's type, or jumps to a loop's exit or its next
    round with the loop's names in their places. Where it raises or stops, `start`, the names known when it began, still hold. -/
inductive Left (heap : Heap functions) (pins : Pins) (size : Nat) (gives : Ty) (start : Slots) (labels : List Label) (state : State) (s : Memory) (locals : Locals) : Language.Forms.Outcome → Outcome → Prop where
  | given : Stands heap s gives value vs → Held heap state.objects state.globals state.world s → Left heap pins size gives start labels state s locals (.given value) (.returned (below ++ pushed vs))
  | left : first Label.exits labels = some (place, known, true) → label.toNat = place → Good heap pins size known state s locals → Left heap pins size gives start labels state s locals .left (.branch label below)
  | falls : Falls heap s ending outcome → Good heap pins size start state s locals → Left heap pins size gives start labels state s locals ending outcome
  | next : first Label.rounds labels = some (place, known) → label.toNat = place → Good heap pins size known state s locals → Left heap pins size gives start labels state s locals .next (.branch label below)

/-- The run ends in a call that takes the function's place: the called function stands there with its arguments, and what it
    gives is the answer; or in the one that spells a number. Or nothing is said of the forms, so nothing of the run. -/
def Hands (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (gives : Ty) (labels : List Label) (answers : State → Language.Forms.Outcome → Prop) (s : Memory)
    (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  ((Label.tried ∉ labels ∧ ∃ (state' : State) (s' : Memory), final.1 = s' ∧ ∃ called signature address values vs kind below, signature ∈ signatures.signed called ∧ signature.gives.fits gives ∧ m.FUNCS[signature.place.toNat]? = some address ∧
    StandAll heap s' signature.takes values vs ∧ Held heap state'.objects state'.globals state'.world s' ∧ heap.Later s s' ∧ outcome = .tail kind (below ++ pushed vs ++ [.REF_FUNC_ADDR address]) ∧
    ∀ body locals done ending out, program.function called.key = some body → called.starts body.parameters values locals →
      Language.Forms.Ends program { state' with locals := locals } body.body done ending → Language.Forms.called ending = out → Language.Forms.Comes out →
      ∃ done', (done'.objects = done.objects ∧ done'.globals = done.globals ∧ done'.world = done.world) ∧ answers done' out) ∨
    Label.tried ∉ labels ∧ Ty.text.fits gives ∧ ∃ (state' : State) (s' : Memory) (x : funcidx) (address : funcaddr) (word : u64) (n : Int) (kind : typeuse) (below : List instr), final.1 = s'.tostore ∧ m.FUNCS[x.toNat]? = some address ∧ heap.Tells m x Small toString ∧ Small n ∧
      heap.holds s' word n ∧ Held heap state'.objects state'.globals state'.world s' ∧ heap.Later s s' ∧ outcome = .tail kind (below ++ pushed [int64 word] ++ [.REF_FUNC_ADDR address]) ∧ answers state' (.value (.text (toString n)))) ∨ ∃ done, answers done (.stuck Language.Forms.unsaid)

theorem Hands.from {answers answers' : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives labels answers s1 final outcome) (later : heap.Later s s1)
    (is : ∀ {done out}, answers done out → answers' done out) : Hands program heap m signatures gives labels answers' s final outcome := by
  rcases hands with ((⟨free, state', s', at_final, key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later', same, go⟩ | ⟨free, fits, state', s', x, address, word, n, kind, below, at_final, at_address, tells, low_n, holds, held, later', same, h⟩) | ⟨done, h⟩)
  rotate_left
  · exact .inl (.inr ⟨free, fits, state', s', x, address, word, n, kind, below, at_final, at_address, tells, low_n, holds, held, later.trans later', same, is h⟩)
  · exact .inr ⟨done, is h⟩
  · refine .inl (.inl ⟨free, state', s', at_final, key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later.trans later', same, fun body locals done ending out defined fits ends gives comes => ?_⟩)
    obtain ⟨done', objects, h⟩ := go body locals done ending out defined fits ends gives comes
    exact ⟨done', objects, is h⟩

theorem Hands.same {answers answers' : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives labels answers s final outcome)
    (is : ∀ {done out}, answers done out → answers' done out) : Hands program heap m signatures gives labels answers' s final outcome := by
  rcases hands with ((⟨free, state', s', at_final, key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later, same, go⟩ | ⟨free, fits, state', s', x, address, word, n, kind, below, at_final, at_address, tells, low_n, holds, held, later, same, h⟩) | ⟨done, h⟩)
  rotate_left
  · exact .inl (.inr ⟨free, fits, state', s', x, address, word, n, kind, below, at_final, at_address, tells, low_n, holds, held, later, same, is h⟩)
  · exact .inr ⟨done, is h⟩
  · refine .inl (.inl ⟨free, state', s', at_final, key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later, same, fun body locals done ending out defined fits ends gives comes => ?_⟩)
    obtain ⟨done', objects, h⟩ := go body locals done ending out defined fits ends gives comes
    exact ⟨done', objects, is h⟩

/-- The forms answer for their function: by a return, a raise or a stop, or in its last place by their own value. -/
def Answers (program : Program) (last : Bool) (state : State) (forms : List Form) (done : State) (out : Language.Forms.Outcome) : Prop :=
  (∃ ending, Stops program state forms done ending ∧ Language.Forms.called ending = out ∧ Language.Forms.Comes out) ∨
    last = true ∧ ∃ value, out = .value value ∧ Give program state forms done [value]
/-- Where some forms' answers are others'. -/
theorem Answers.of {inner outer : List Form} {state mid : State} (answer : Answers program last mid inner done out)
    (stops : ∀ {ending}, Stops program mid inner done ending → Stops program state outer done ending)
    (gives : ∀ {value}, last = true → Give program mid inner done [value] → Answers program last' state outer done (.value value)) : Answers program last' state outer done out := by
  rcases answer with ⟨ending, stop, is⟩ | ⟨yes, value, rfl, give⟩
  · exact .inl ⟨ending, stops stop, is⟩
  · exact gives yes give

/-- The run does not go on after the code: it leaves as the forms do, or hands over to another function. -/
def Leaves (program : Program) (heap : Heap functions) (pins : Pins) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (start : Slots) (last : Bool) (labels : List Label)
    (forms : List Form) (state : State) (s : Memory) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ (state' : State) (s' : Memory) (locals' : Locals) (ending : Language.Forms.Outcome), Stops program state forms state' ending ∧ heap.Later s s' ∧ final = ((s' : store), ⟨locals', m⟩) ∧
    Left heap pins size gives start labels state' s' locals' ending outcome) ∨
  Hands program heap m signatures gives labels (Answers program last state forms) s final outcome
/-- What a run of code for these forms comes to: the forms' values on the stack, and the code after goes on; or it leaves as
    the forms do; or it hands over to another function. -/
def Meets (program : Program) (heap : Heap functions) (pins : Pins) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (start : Slots) (last : Bool) (labels : List Label)
    (forms : List Form) (types : List Ty) (after : Slots) (state : State) (s : Memory) (d : Nat) (stack : List val) (rest : List instr) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ (state' : State) (s' : Memory) (locals' : Locals) (values : List Value) (vs : List val), Give program state forms state' values ∧ StandAll heap s' types values vs ∧ heap.Later s s' ∧
    Good heap pins size after state' s' locals' ∧ Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome) ∨
  Leaves program heap pins m signatures size gives start last labels forms state s final outcome

/-- Names known at the start are fewer where the start is earlier. -/
theorem Leaves.earlier {state : State} (leaves : Leaves program heap pins m signatures size gives between last labels forms state s final outcome) (grows : ∀ {key entry}, start.lookup key = some entry → between.lookup key = some entry) :
    Leaves program heap pins m signatures size gives start last labels forms state s final outcome := by
  refine leaves.imp_left fun ⟨state', s', locals', ending, stop, later, at_final, left⟩ => ⟨state', s', locals', ending, stop, later, at_final, ?_⟩
  cases left with
  | given stands held => exact .given stands held
  | falls fell good => exact .falls fell (good.fewer grows)
  | left found is good => exact .left found is good
  | next found is good => exact .next found is good
theorem Meets.earlier {state : State} (meets : Meets program heap pins m signatures size gives between last labels forms types after state s d stack rest final outcome) (grows : ∀ {key entry}, start.lookup key = some entry → between.lookup key = some entry) :
    Meets program heap pins m signatures size gives start last labels forms types after state s d stack rest final outcome := meets.imp_right fun leaves => leaves.earlier grows
/-- Code that aims at no label outside of it leaves alike wherever it stands, once what waited for it is waited for no more. -/
theorem Leaves.anywhere {state : State} (leaves : Leaves program heap pins' m signatures size gives between last (catchers labels) forms state s final outcome)
    (same : ∀ {state s locals}, Good heap pins' size between state s locals → Good heap pins size start state s locals) : Leaves program heap pins m signatures size gives start last labels forms state s final outcome := by
  refine leaves.imp (fun ⟨state', s', locals', ending, stop, later, at_final, left⟩ => ⟨state', s', locals', ending, stop, later, at_final, ?_⟩) (.imp_left (.imp (fun ⟨free, more⟩ => ⟨fun no => free (catchers_tried.mpr no), more⟩) fun ⟨free, more⟩ => ⟨fun no => free (catchers_tried.mpr no), more⟩))
  cases left with
  | given stands held => exact .given stands held
  | falls fell good => exact .falls fell (same good)
  | left no => rw [(catchers_first _).1] at no; cases no
  | next no => rw [(catchers_first _).2] at no; cases no

/-- Forms that run others first: where those leave, so do they; where those give values, the run is followed on from there. -/
theorem StandAll.some_value (stand : StandAll heap s types values vs) : types.any Ty.empty = false := by
  induction stand with
  | nil => rfl
  | cons one _ ih => rw [List.any_cons, ih, Bool.or_false]; cases one <;> rfl
theorem Meets.then {state : State} (meets : Meets program heap pins m signatures size gives start false labels inner types between state s d stack rest final outcome)
    (stops : ∀ {done ending}, Stops program state inner done ending → Stops program state outer done ending)
    (goes : ∀ {state' s' locals' values vs}, Give program state inner state' values → StandAll heap s' types values vs → heap.Later s s' → Good heap pins size between state' s' locals' →
      Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome → Meets program heap pins m signatures size gives start last labels outer types' after state s d' stack' rest' final outcome) :
    Meets program heap pins m signatures size gives start last labels outer types' after state s d' stack' rest' final outcome := by
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ | ⟨state', s', locals', ending, stop, more⟩ | hands
  · exact goes give stand later good h
  · exact .inr (.inl ⟨state', s', locals', ending, stops stop, more⟩)
  · exact .inr (.inr (hands.same fun answer => answer.of stops nofun))

/-- A return whose value's code leaves, or hands over to another function, does the same. -/
theorem Meets.returning {state : State} {value : Form} (meets : Meets program heap pins m signatures size gives start true labels [value] types between state s d stack rest final outcome)
    (goes : ∀ {state' s' locals' values vs}, Give program state [value] state' values → StandAll heap s' types values vs → heap.Later s s' → Good heap pins size between state' s' locals' →
      Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome → Meets program heap pins m signatures size gives start last labels [.give value] types' after state s d stack rest' final outcome) :
    Meets program heap pins m signatures size gives start last labels [.give value] types' after state s d stack rest' final outcome := by
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ | ⟨state', s', locals', ending, stop, more⟩ | hands
  · exact goes give stand later good h
  · exact .inr (.inl ⟨state', s', locals', ending, .give stop, more⟩)
  · exact .inr (.inr (hands.same fun answer => answer.of .give fun _ give => .inl ⟨_, (Language.Forms.Ends.give give.ends).stops (by simp), rfl, .value⟩))

/-- Forms that end as others do, run from a later state. -/
theorem Meets.from {state mid : State} (meets : Meets program heap pins m signatures size gives start last labels inner types after mid s1 d stack rest final outcome) (later : heap.Later s s1)
    (gives' : ∀ {done value}, Give program mid inner done [value] → Give program state outer done [value])
    (stops : ∀ {done ending}, Stops program mid inner done ending → Stops program state outer done ending) (one : types = [type]) :
    Meets program heap pins m signatures size gives start last labels outer types after state s d stack rest final outcome := by
  subst one
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later', good, h⟩ | ⟨state', s', locals', ending, stop, later', more⟩ | hands
  · cases stand with | cons value none =>
    cases none
    exact .inl ⟨state', s', locals', _, _, gives' give, value.all, later.trans later', good, by simpa using h⟩
  · exact .inr (.inl ⟨state', s', locals', ending, stops stop, later.trans later', more⟩)
  · exact .inr (.inr (hands.from later fun answer => answer.of stops fun yes give => .inr ⟨yes, _, rfl, gives' give⟩))

theorem Meets.higher {state : State} (meets : Meets program heap pins m signatures size gives start last labels forms types after state s d stack rest final outcome) (more : d ≤ e) :
    Meets program heap pins m signatures size gives start last labels forms types after state s e stack rest final outcome :=
  meets.imp_left fun ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ => ⟨state', s', locals', values, vs, give, stand, later, good, h.higher more⟩

/-- Code that never goes on stands for any type and any names. -/
theorem Meets.never {state : State} (meets : Meets program heap pins m signatures size gives start last labels forms [.never] after state s d stack rest final outcome) :
    Meets program heap pins m signatures size gives start last labels forms types after' state s d' stack' rest' final outcome := by
  rcases meets with ⟨_, _, _, _, _, _, stand, _⟩ | more
  · cases stand with | cons value _ => cases value
  · exact .inr more

/-- An operation that needs too much room says nothing. -/
theorem Meets.unsaid {state state1 : State} (give : Give program state forms state1 values) (much : program.operate state1 operation values = (state1, .stuck Language.Forms.unsaid)) :
    Meets program heap pins m signatures size gives start last labels [.prim operation forms] types after state s d stack rest final outcome :=
  .inr (.inr (.inr ⟨_, .inl ⟨_, (Language.Forms.Ends.prim (outcome := .stuck Language.Forms.unsaid) give much (by simp)).stops (by simp), rfl, .unsaid rfl⟩⟩))

/-- Out of a block: the jump was to its label, or goes on outward. -/
theorem Left.out {state : State} (left : Left heap pins size gives start (label :: labels) state s locals ending inside) (known : Values inside.stack)
    (leaves : LeavesLabel arity continuation inside code) (h : Within d z stack (code ++ rest) final outcome) :
    (∃ names, (label = .exit names true ∧ ending = .left ∨ label = .round names ∧ ending = .next) ∧ Good heap pins size names state s locals ∧ ∃ below, inside = .branch 0 below) ∨
      final = z ∧ Left heap pins size gives start labels state s locals ending outcome := by
  have outward {place : labelidx} {n : Nat} (is : place.toNat = n + 1) : place ≠ 0 ∧ (place - 1).toNat = n := by
    have some : 1 ≤ place := by rw [UInt32.le_iff_toNat_le]; simp [is]
    exact ⟨fun no => by simp [no] at is, by rw [UInt32.toNat_sub_of_le _ _ some, is]; rfl⟩
  cases left with
  | given stands held =>
    cases leaves
    rw [List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := ends_returned (values_within (rest := .RETURN :: rest) known h)
    refine .inr ⟨rfl, ?_⟩
    show Left _ _ _ _ _ _ _ _ _ _ (.returned (stack ++ (_ ++ pushed _)))
    rw [← List.append_assoc]; exact .given stands held
  | falls fell held =>
    obtain ⟨rfl, fell⟩ := fell.out leaves h
    exact .inr ⟨rfl, .falls fell held⟩
  | left found is good | next found is good =>
    unfold first at found
    split at found
    · next names kind =>
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      refine .inl ⟨_, ?_, good, _, by rw [show _ = (0 : labelidx) from UInt32.toNat_inj.mp is]⟩
      cases label <;> simp_all [Label.exits, Label.rounds]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
      obtain ⟨⟨n, names⟩, found, rfl, same⟩ := found
      cases same
      obtain ⟨some, is⟩ := outward is
      cases leaves with
      | here => exact absurd rfl some
      | outer =>
        rw [List.append_assoc] at h
        obtain ⟨rfl, rfl⟩ := ends_branch (values_within known h)
        first | exact .inr ⟨rfl, .left found is good⟩ | exact .inr ⟨rfl, .next found is good⟩

/-- Out of a handler: a raised text is caught there, and everything else goes on outward. -/
theorem Left.handled {state : State} (left : Left heap pins size gives start labels state s locals ending inside) (known : Values inside.stack)
    (leaves : LeavesHandler z arity handlers inside code) (h : Within d z [] (code ++ rest) final outcome) :
    (∃ t exception, ending = .raised (.text t) ∧ inside = .thrown exception ∧ heap.raised s exception t ∧ Good heap pins size start state s locals) ∨
      ending.caught = none ∧ final = z ∧ Left heap pins size gives start labels state s locals ending outcome := by
  cases left with
  | given stands held =>
    cases leaves
    rw [List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := ends_returned (values_within (rest := .RETURN :: rest) known h)
    exact .inr ⟨rfl, rfl, .given stands held⟩
  | falls fell good =>
    cases fell with
    | stopped => cases leaves; obtain ⟨rfl, rfl⟩ := ends_trap h; exact .inr ⟨rfl, rfl, .falls .stopped good⟩
    | raised is => exact .inl ⟨_, _, rfl, rfl, is, good⟩
  | left found is good | next found is good =>
    cases leaves
    rw [List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := ends_branch (values_within known h)
    first | exact .inr ⟨rfl, rfl, .left found is good⟩ | exact .inr ⟨rfl, rfl, .next found is good⟩

/-- A call in the function's place passes every block. -/
theorem Hands.out {answers : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives labels answers s between inside) (known : Values inside.stack)
    (leaves : LeavesLabel arity continuation inside given) (h : Within d between stack (given ++ rest) final outcome) (outward : .tried ∉ labels → .tried ∉ labels' := by simp) : Hands program heap m signatures gives labels' answers s final outcome := by
  rcases hands with ((⟨free, state', s', at_final, key, signature, address, values, vs, kind, below, is, is_type, at_address, stand, held, later, rfl, go⟩ | ⟨free, fits, state', s', x, address, word, n, kind, below, at_final, at_address, tells, low_n, holds, held, later, rfl, h'⟩) | said)
  rotate_left
  · cases leaves
    rw [List.append_assoc] at h
    obtain ⟨rfl, rfl⟩ := ends_tail (values_within known h)
    exact .inl (.inr ⟨outward free, fits, state', s', x, address, word, n, kind, stack ++ below, at_final, at_address, tells, low_n, holds, held, later, by simp [Outcome.stack], h'⟩)
  · exact .inr said
  cases leaves
  rw [List.append_assoc] at h
  obtain ⟨rfl, rfl⟩ := ends_tail (values_within known h)
  exact .inl (.inl ⟨outward free, state', s', at_final, key, signature, address, values, vs, kind, stack ++ below, is, is_type, at_address, stand, held, later, by simp [Outcome.stack], go⟩)

theorem Stands.size (h : Stands heap s type value vs) : vs.length = type.size := by cases h <;> rfl

/-- What was raised is in the handler's variable. -/
theorem Caught.ends {signatures : Module} {key : String} {state : State} {instance_ : moduleinst} (caught : Caught signatures size slots x place held taking) (serves : heap.Serves instance_ signatures.toPlaces room) (ready : heap.ready s) (is : heap.text s v t)
    (good : Good heap pins size slots state s locals) (takes : slots.takes (.own key) place size held) (h : Within d (s, ⟨locals, instance_⟩) (pushed [v, v]) (taking ++ rest) after outcome) :
    ∃ locals', Good heap pins size ((.own key, place, held) :: slots) (state.write key (.text t)) s locals' ∧ Within d (s, ⟨locals', instance_⟩) (pushed []) rest after outcome := by
  have sizes := good.size_is
  cases caught with
  | text spelled value_free said_free =>
    exact ⟨_, ((good.scratch (v := some v) value_free.1).scratch (v := some v) said_free.1).write takes.1 takes.2.1 (.text is),
      caught_ends serves spelled ready is (by rw [sizes]; exact ⟨value_free.2, said_free.2, takes.2.1⟩) h⟩
  | any => exact ⟨_, good.write takes.1 takes.2.1 ((Stands.text is).any_of rfl), straight_ends (code := [.LOCAL_SET place, .DROP]) (stack' := []) (by have := takes.2.1; simp [straight, sizes, this]) h⟩

/-- An arm of a choice, seen from after the choice. -/
theorem Meets.arm {state : State} {result : Option valtype} (meets : Meets program heap pins m signatures size gives start last (.arm :: labels) [form] [one] names state s d [] [] between inside)
    (known : Values inside.stack) (leaves : LeavesLabel result.toList.length [] inside given) (h : Within d between (pushed stack) (given ++ rest) final outcome)
    (grows : ∀ {key entry}, slots.lookup key = some entry → names.lookup key = some entry) :
    Meets program heap pins m signatures size gives start last labels [form] [one] slots state s d stack rest final outcome := by
  rcases meets with ⟨state', s', locals', values, vs, give, stand, later, good, arm⟩ | ⟨state', s', locals', ending, stop, later, rfl, left⟩ | hands
  · obtain ⟨rfl, rfl⟩ := ends_done arm
    cases leaves
    rw [List.append_nil] at h
    exact .inl ⟨state', s', locals', values, vs, give, stand, later, good.fewer grows, ends_pushed h⟩
  · rcases left.out known leaves h with ⟨_, no, _⟩ | ⟨rfl, left⟩
    · simp at no
    · exact .inr (.inl ⟨state', s', locals', ending, stop, later, rfl, left⟩)
  · exact .inr (.inr (hands.out known leaves h))

/-- The same seen as forms of another type, where the code never goes on or the type is its own, and with fewer names. -/
theorem Meets.fitted {state : State} (meets : Meets program heap pins m signatures size gives start last labels [form] [one] names state s d stack rest final outcome) (fits : type.or_never one)
    (grows : ∀ {key entry}, slots.lookup key = some entry → names.lookup key = some entry) : Meets program heap pins m signatures size gives start last labels [form] [type] slots state s d stack rest final outcome := by
  rcases fits with fits | rfl
  · exact meets.imp_left fun ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ => ⟨state', s', locals', values, vs, give, stand.fitted ⟨fits, trivial⟩, later, good.fewer grows, h⟩
  · exact Meets.never (meets.imp_left fun ⟨state', s', locals', values, vs, give, stand, later, good, h⟩ => ⟨state', s', locals', values, vs, give, stand, later, good.fewer grows, h⟩)

/-- What a finished run with a call in it comes to, by the called function's body: that gives a value which stands in the call's place,
    and the code after goes on; or the body raises or stops, and the run with it; or nothing is said of the body. -/
def Returned (program : Program) (heap : Heap functions) (gives : Ty) (state : State) (body : Form) (s : Memory) (own : frame) (under rest : List instr) (d : Nat) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  ∃ (state' : State) (s' : Memory) (ending : Language.Forms.Outcome), Language.Forms.Ends program state body state' ending ∧ (Language.Forms.called ending = .stuck Language.Forms.unsaid ∨ heap.Later s s' ∧ Held heap state'.objects state'.globals state'.world s' ∧
    ((∃ value vs', Language.Forms.called ending = .value value ∧ Stands heap s' gives value vs' ∧ Within d (s', own) (under ++ pushed vs') rest final outcome) ∨
      final = ((s' : store), own) ∧ Falls heap s' (Language.Forms.called ending) outcome))
/-- A finished run with a call of a function in it comes to that. -/
def CallsMeet (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (d : Nat) : Prop :=
  ∀ {called signature address s own under values vs type rest final outcome} {state : State}, signature ∈ signatures.signed called →
    m.FUNCS[signature.place.toNat]? = some address → heap.ready s → Held heap state.objects state.globals state.world s → StandAll heap s signature.takes values vs →
    Within d (s, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome →
    ∃ body locals, program.function called.key = some body ∧ called.starts body.parameters values locals ∧ Returned program heap signature.gives { state with locals := locals } body.body s own under rest d final outcome
/-- And so does one with a call of what the table holds for a function's value, which is given what the value keeps before the arguments. -/
def AppliesMeet (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (d : Nat) : Prop :=
  ∀ {key made slot word kind x address s own under held beside values vs type rest final outcome} {state : State}, signatures.closures.lookup key = some made → (slot, word) ∈ made.slots → signatures.kinds.lookup word = some kind → signatures.table.items[slot]? = some x →
    m.FUNCS[x.toNat]? = some address → heap.ready s → Held heap state.objects state.globals state.world s → Stands heap s (.inner key) (.function key held) [beside] → StandAll heap s kind.takes values vs →
    Within d (s, own) (under ++ pushed (vs ++ [beside]) ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) final outcome →
    ∃ body, program.function key = some body ∧ body.parameters.length = values.length ∧ Returned program heap kind.gives { state with locals := held ++ body.parameters.zip values } body.body s own under rest d final outcome

/-- A form that is a call of this function on what these forms give. -/
structure Called.In (called : Called) (program : Program) (given : List Form) (form : Form) : Prop where
  stops : ∀ {state done ending}, Stops program state given done ending → Stops program state [form] done ending
  ends : ∀ {state after done : State} {values body locals ending}, Give program state given after values → program.function called.key = some body → called.starts body.parameters values locals →
    Language.Forms.Ends program { after with locals := locals } body.body done ending → Language.Forms.called ending ≠ .deeper → Language.Forms.Ends program state form { done with locals := after.locals } (Language.Forms.called ending)
theorem Called.In.call {key : String} : (Called.named key).In program forms (.call key forms) where
  stops := .call
  ends give defined starts ends := by obtain ⟨fits, rfl⟩ := starts; exact .call give defined fits ends
theorem Called.In.apply {key : String} : (Called.keeping key).In program (function :: arguments) (.apply function arguments) where
  stops := .apply
  ends {_ _ _ values _ _ _} give defined starts ends := match values, starts with
    | .function _ _ :: _, ⟨rfl, fits, is⟩ => by subst is; exact .apply give defined fits ends

/-- Every finished run through this code, no higher than `top`, comes to what these forms do. -/
def Does (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (top : Nat) (last : Bool) (labels : List Label)
    (slots : Slots) (forms : List Form) (types : List Ty) (code : List instr) (after : Slots) : Prop :=
  ∀ {pins : Pins} {d state s locals stack rest final outcome}, d ≤ top → heap.ready s → Good heap pins size slots state s locals →
    Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) final outcome → Meets program heap pins m signatures size gives slots last labels forms types after state s d stack rest final outcome

/-- What the rounds of a loop come to: they end by a jump to the loop's exit, where the loop is done, or leave for further out. -/
def Rounds (program : Program) (heap : Heap functions) (pins : Pins) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (slots : Slots) (last isOpen : Bool) (labels : List Label) (form : Form)
    (state : State) (s : Memory) (d : Nat) (final : _root_.Wasm.state) (inside : Outcome) : Prop :=
  (isOpen = true ∧ ∃ (state' : State) (s' : Memory) (locals' : Locals), Language.Forms.Ends program state form state' (.value .nothing) ∧ heap.Later s s' ∧ Good heap pins size slots state' s' locals' ∧
    final = ((s' : store), ⟨locals', m⟩) ∧ ∃ below, inside = .branch 0 below) ∨
  Meets program heap pins m signatures size gives slots last (.arm :: labels) [form] [if isOpen then .nothing else .never] slots state s d [] [] final inside

/-- Every finished run of a loop comes to that, by its height: the next round is lower. The code before a round puts the opposite
    of the loop's condition on the stack. `kept`: what holds before each round, where the run is no higher than so much. -/
theorem loop_meets {condition body : Form} {test round : List instr} (kept entered : Nat → State → Prop) (lowered : ∀ {d e state}, e ≤ d → kept d state → kept e state)
    (asks : ∀ {d state s locals rest final outcome}, d ≤ top → heap.ready s → Good heap pins size slots state s locals → kept d state → Within d (s, ⟨locals, m⟩) [] (test ++ rest) final outcome →
      (∃ (yes : Bool) (state' : State) (s' : Memory) (locals' : Locals), Language.Forms.Ends program state condition state' (.value (.truth yes)) ∧ heap.Later s s' ∧ Good heap pins size between state' s' locals' ∧
        Within d (s', ⟨locals', m⟩) (pushed [number (.I32 (boolToU32 !yes))]) rest final outcome) ∨
      Leaves program heap pins m signatures size gives slots false (.arm :: .arm :: labels) [condition] state s final outcome)
    (runs : ∀ {d state s locals rest final outcome}, d ≤ top → heap.ready s → Good heap pins size between state s locals → entered (d + 1) state → Within d (s, ⟨locals, m⟩) (pushed []) (round ++ rest) final outcome →
      Meets program heap pins m signatures size gives between false (.round slots :: .exit slots isOpen :: labels) [body] [type] after state s d [] rest final outcome)
    (asked_keeps : ∀ {d state state'}, kept d state → Language.Forms.Ends program state condition state' (.value (.truth true)) → entered d state')
    (round_keeps : ∀ {d state state' ending}, entered (d + 1) state → Language.Forms.Ends program state body state' ending → kept d state')
    (shut : isOpen = false → condition = .truth true) (asked_grows : ∀ {key entry}, slots.lookup key = some entry → between.lookup key = some entry) (round_grows : ∀ {key entry}, between.lookup key = some entry → after.lookup key = some entry) :
    ∀ d ≤ top, ∀ {state : State} {s locals final inside}, heap.ready s → Good heap pins size slots state s locals → kept d state →
      Within d (s, ⟨locals, m⟩) [] [.LOOP (._RESULT none) (test ++ (.BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))] final inside →
      Rounds program heap pins m signatures size gives slots last isOpen labels (.loop condition body) state s d final inside := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d lower =>
  intro low state s locals final outcome ready good keeps h
  obtain ⟨least, mid, inside, given, less, run, leaves, h⟩ := loop_ends h
  have known := kept_values run values_nil
  have low : least ≤ top := by omega
  rcases asks low ready good (lowered (Nat.le_of_lt less) keeps) run with ⟨yes, state1, s1, locals1, asked1, later1, good1, run⟩ | ⟨state1, s1, locals1, ending, stop, later1, rfl, left⟩ | hands
  · have run := jump_ends run
    cases yes with
    | false =>
      obtain ⟨rfl, rfl⟩ : mid = ((s1 : store), ⟨locals1, m⟩) ∧ inside = .branch 1 (pushed []) := by simpa [boolToU32] using run
      cases leaves
      obtain ⟨rfl, rfl⟩ := ends_branch h
      have unshut : isOpen = true := by
        cases isOpen with
        | true => rfl
        | false => cases shut rfl; cases (asked1.same .truth).2
      exact .inl ⟨unshut, state1, s1, locals1, .loop_done asked1, later1, good1.fewer asked_grows, rfl, [], rfl⟩
    | true =>
      have keeps1 := asked_keeps (lowered less keeps) asked1
      replace run : Within least (s1, ⟨locals1, m⟩) (pushed []) (round ++ (dropped type ++ [.BR 0])) mid inside := by simpa [boolToU32] using run
      /- one more round from where the body ended -/
      have again : ∀ {state2 s2 locals2 ending}, Language.Forms.Ends program state1 body state2 ending → Language.Forms.roundEnds ending = .inl true → heap.Later s1 s2 → Good heap pins size slots state2 s2 locals2 →
          mid = ((s2 : store), ⟨locals2, m⟩) → given = [.LOOP (._RESULT none) (test ++ (.BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))] →
          Rounds program heap pins m signatures size gives slots last isOpen labels (.loop condition body) state s d final outcome := by
        intro state2 s2 locals2 ending ends goes later2 good2 at_mid is
        subst at_mid is
        have more {done outcome} (next : Language.Forms.Ends program state2 (.loop condition body) done outcome) : Language.Forms.Ends program state (.loop condition body) done outcome :=
          .loop_round asked1 ends (by rw [goes]; exact next)
        rcases lower least less low later2.1 good2 (round_keeps keeps1 ends) (by simpa using h) with ⟨unshut, state', s', locals', ends', later', rest⟩ | meets
        · exact .inl ⟨unshut, state', s', locals', more ends', (later1.trans later2).trans later', rest⟩
        · exact .inr (Meets.higher (meets.from (later1.trans later2) (fun give => .cons (more give.ends) .nil) (fun stop => (more stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl) (by omega))
      rcases (runs low later1.1 good1 keeps1 run).earlier asked_grows with ⟨state2, s2, locals2, _, _, give2, stand2, later2, good2, run⟩ | ⟨state2, s2, locals2, ending, stop, later2, rfl, left⟩ | hands
      · cases stand2 with | cons value none =>
        cases none
        obtain ⟨rfl, rfl⟩ := ends_branch (drops value run)
        refine again give2.ends rfl later2 (good2.fewer fun h => round_grows (asked_grows h)) rfl ?_
        generalize is : pushed [] = stack at leaves
        cases leaves with
        | here none => simp [List.length_eq_zero_iff.mp none]
        | outer no => simp at no
      · cases left with
        | given stands held =>
          cases leaves
          simp only [Outcome.stack] at known
          obtain ⟨rfl, rfl⟩ := ends_returned (values_within (rest := [.RETURN]) known (by simpa using h))
          exact .inr (.inr (.inl ⟨state2, s2, locals2, _, (Language.Forms.Ends.loop_round asked1 stop.ends ⟨rfl, rfl⟩).stops (by simp), later1.trans later2, rfl, by simpa using .given stands held⟩))
        | falls fell held =>
          obtain ⟨rfl, out⟩ := fell.out leaves h
          exact .inr (.inr (.inl ⟨state2, s2, locals2, _, (Language.Forms.Ends.loop_round asked1 stop.ends
            (by rw [Language.Forms.round_ends fell.comes.called fell.comes fell.no_value]; exact ⟨rfl, rfl⟩)).stops fell.no_value, later1.trans later2, rfl, .falls out held⟩))
        | left found is good2 =>
          simp only [first, Label.exits, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl⟩ := found
          rw [show _ = (1 : labelidx) from UInt32.toNat_inj.mp is] at leaves known
          cases leaves
          simp only [Outcome.stack] at known
          obtain ⟨rfl, rfl⟩ := ends_branch (values_within (rest := [.BR _]) known (by simpa using h))
          exact .inl ⟨rfl, state2, s2, locals2, .loop_round asked1 stop.ends ⟨rfl, rfl⟩, later1.trans later2, good2, rfl, _, rfl⟩
        | next found is good2 =>
          simp only [first, Label.rounds, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          rw [show _ = (0 : labelidx) from UInt32.toNat_inj.mp is] at leaves known
          refine again stop.ends rfl later2 good2 rfl ?_
          cases leaves with
          | here none => simp [List.length_eq_zero_iff.mp none]
          | outer no => simp at no
      · refine .inr (.inr (.inr ((hands.out known leaves h).from later1 fun answer => ?_)))
        rcases answer with ⟨ending, stop, is, comes⟩ | ⟨no, _⟩
        · have none := fun value (same : ending = .value value) => Stops.no_value (value := value) (same ▸ stop)
          exact .inl ⟨ending, (Language.Forms.Ends.loop_round asked1 stop.ends (by rw [Language.Forms.round_ends is comes none]; exact ⟨rfl, rfl⟩)).stops none, is, comes⟩
        · cases no
  · rcases left.out known leaves h with ⟨_, no, _⟩ | ⟨rfl, left⟩
    · simp at no
    · exact .inr (.inr (.inl ⟨state1, s1, locals1, ending, .loop stop, later1, rfl, left⟩))
  · exact .inr (.inr (.inr ((hands.out known leaves h).same fun answer => answer.of .loop nofun)))

/-- A run of a match's arms is one of the result of the first whose pattern the subject fits, its names holding their parts. -/
theorem arms_meet {state : State} {values : Option valtype} {ty : Ty} (short : top ≤ 2 ^ 62) (serves : heap.Serves m places room) (tagged : heap.Tagged) (code_is : Arms places size subject of values slots taken labels patterns arms code)
    (does : ∀ arm ∈ arms, Does program heap m signatures size gives top last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after ∧ (∀ {key entry}, arm.slots.lookup key = some entry → arm.after.lookup key = some entry))
    (fits : ∀ arm ∈ arms, ty.or_never arm.type) :
    ∀ {d stack rest final outcome} {locals : Locals}, d ≤ top → heap.ready s → Good heap pins size slots state s locals → At locals subject v → Stands heap s of value [v] → (∀ word ∈ taken, ∀ parts, value ≠ .case word parts) →
      Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) final outcome →
      ∃ held picked, Language.Forms.chosen patterns (arms.map (·.result)) value = some (held, picked) ∧ Meets program heap pins m signatures size gives slots last labels [picked] [ty] slots (state.hold held) s d stack rest final outcome := by
  induction code_is generalizing s with
  | last opens covered same =>
    intro d stack rest final outcome locals low ready good there stands left h
    subst same
    rw [serves.cases] at opens covered
    obtain ⟨held, holds⟩ := Option.isSome_iff_exists.mp (covers_holds stands covered left)
    obtain ⟨locals1, _, good1, h⟩ := opened_ends ready serves.typed _ opens holds stands fetches_subject there good h
    obtain ⟨does, grows⟩ := does _ List.mem_cons_self
    exact ⟨held, _, by simp [Language.Forms.chosen, holds], ((does low ready good1 h).earlier (opened_grows _ opens)).fitted (fits _ List.mem_cons_self) fun known => grows (opened_grows _ opens known)⟩
  | arm tests opens same _ ih =>
    intro d stack rest final outcome locals low ready good there stands left h
    rw [serves.cases] at opens ih
    rw [List.append_assoc] at h
    obtain ⟨s1, later1, h⟩ := tested_ends serves tagged _ tests (Nat.le_trans low short) ready stands fetches_subject there h
    obtain ⟨mid, inside, given, body, leaves, h⟩ := choice_ends h
    have known := kept_values body values_nil
    cases fit : Pattern.held _ value with
    | some held =>
      obtain ⟨does, grows⟩ := does _ List.mem_cons_self
      have body := opened_ends (rest := []) (stack := []) later1.later.1 serves.typed _ opens fit (stands.later later1.later) fetches_subject there (good.quiet later1) (by simpa [fit, boolToU32] using body)
      obtain ⟨locals1, _, good1, body⟩ := body
      rw [same] at does
      exact ⟨held, _, by simp [Language.Forms.chosen, fit], (((does low later1.later.1 good1 body).earlier (opened_grows _ opens)).fitted (fits _ List.mem_cons_self) fun known => grows (opened_grows _ opens known)).arm known leaves h id |>.from later1.later id id rfl⟩
    | none =>
      obtain ⟨held, picked, first, meets⟩ := ih (fun arm member => does arm (List.mem_cons_of_mem _ member)) (fun arm member => fits arm (List.mem_cons_of_mem _ member)) (stack := []) (rest := []) low later1.later.1 (good.quiet later1) there (stands.later later1.later)
        (fun word member parts is => by
          subst is
          rcases List.mem_append.mp member with here | before
          · have := taken_holds (fun is => by
              subst is; unfold takes_all at here
              split at here
              · unfold tested at tests; split at tests <;> simp [Ty.there] at tests
              · cases here) stands here
            simp [fit] at this
          · exact left _ before parts rfl) (by simpa [fit, boolToU32] using body)
      exact ⟨held, picked, by simp [Language.Forms.chosen, fit, first], meets.arm known leaves h id |>.from later1.later id id rfl⟩

/-- A run of the arms of a match of sieves is one of the result of the first that fits, its names taken, or gives nothing where none does. -/
theorem sifts_meet {state : State} {places : Sieving} {result : Option valtype} {ty : Ty} {full : Bool} (short : top ≤ 2 ^ 62) (serves : places.Serves heap m room) (code_is : Sifts places size subject of result slots full labels sieves arms code) (nothing_left : full = false → ty = .nothing)
    (does : ∀ arm ∈ arms, Does program heap m signatures size gives top last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after ∧ (∀ {key entry}, arm.slots.lookup key = some entry → arm.after.lookup key = some entry))
    (fits : ∀ arm ∈ arms, ty.or_never arm.type) :
    ∀ {d stack rest final outcome} {locals : Locals}, d ≤ top → heap.ready s → Good heap pins size slots state s locals → At locals subject v → Stands heap s of value [v] → (full = true → ∃ sieve ∈ sieves, (sieve.held state.objects value).says = some true) →
      Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) final outcome →
      ∃ taken picked, (Language.Forms.sifted state.objects sieves (arms.map (·.result)) value = (.fits taken, picked) ∨ (Language.Forms.sifted state.objects sieves (arms.map (·.result)) value = (.no, picked) ∧ taken = [] ∧ picked = .nothing)) ∧
        Meets program heap pins m signatures size gives slots last labels [picked] [ty] slots (state.takes taken) s d stack rest final outcome := by
  have binding {sieve : Sieve} {arm : Arm} {s used code left locals d stack rest final outcome} (known : binds places size sieve.apart of [subject] [.LOCAL_GET subject] slots used = some (code, arm.slots, left)) (one_fits : ty.or_never arm.type)
      (does : Does program heap m signatures size gives top last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after ∧ (∀ {key entry}, arm.slots.lookup key = some entry → arm.after.lookup key = some entry))
      (low : d ≤ top) (ready : heap.ready s) (good : Good heap pins size slots state s locals) (there : At locals subject v) (stands : Stands heap s of value [v]) (says : (sieve.held state.objects value).says = some true)
      (h : Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ arm.code ++ rest) final outcome) :
      ∃ taken, sieve.held state.objects value = .fits taken ∧ Meets program heap pins m signatures size gives slots last arm.labels [arm.result] [ty] slots (state.takes taken) s d stack rest final outcome := by
    obtain ⟨taken, holds⟩ : ∃ taken, sieve.held state.objects value = .fits taken := by
      cases is : sieve.held state.objects value with
      | fits taken => exact ⟨taken, rfl⟩
      | no => rw [is] at says; cases says
      | unsaid => rw [is] at says; cases says
    rw [List.append_assoc] at h
    obtain ⟨s1, locals1, later1, good1, _, h⟩ := binds_ends serves _ known (more := []) (by simp) ((apart_held sieve).trans holds) ready good (fetched_local stands there List.mem_cons_self) h
    exact ⟨taken, holds, (((does.1 low later1.1 good1 h).earlier (binds_grows _ known)).fitted one_fits fun is => does.2 (binds_grows _ known is)).from later1 id id rfl⟩
  induction code_is generalizing s with
  | last _ known same =>
    intro d stack rest final outcome locals low ready good there stands some_fits h
    subst same
    obtain ⟨sieve, among, says⟩ := some_fits ‹_›
    cases List.mem_singleton.mp among
    obtain ⟨taken, holds, meets⟩ := binding known (fits _ List.mem_cons_self) (does _ List.mem_cons_self) low ready good there stands says h
    exact ⟨taken, _, .inl (by simp [Language.Forms.sifted, holds]), meets⟩
  | over yes =>
    intro d stack rest final outcome locals low ready good there stands some_fits h
    obtain ⟨_, no, _⟩ := some_fits yes
    cases no
  | nothing no none =>
    intro d stack rest final outcome locals low ready good there stands some_fits h
    cases nothing_left no
    exact ⟨[], .nothing, .inr ⟨rfl, rfl, rfl⟩, .inl ⟨state, s, locals, [.nothing], [], .cons ⟨by simp, 1, rfl⟩ .nil, .cons .nothing .nil, .same ready, good, h⟩⟩
  | arm tests known same _ ih =>
    intro d stack rest final outcome locals low ready good there stands some_fits h
    rw [List.append_assoc] at h
    obtain ⟨s1, locals1, yes, quiet, good1, unmoved, says, h⟩ := asks_ends serves _ tests (Nat.le_trans low short) ready good (fetched_local stands there List.mem_cons_self) h
    rw [apart_held] at says
    have there1 : At locals1 subject v := (unmoved _ List.mem_cons_self).trans there
    obtain ⟨mid, inside, given, body, leaves, onward_⟩ := choice_ends h
    have ends := kept_values body values_nil
    cases yes with
    | true =>
      obtain ⟨taken, holds, meets⟩ := binding (stack := []) (rest := []) known (fits _ List.mem_cons_self) (does _ List.mem_cons_self) low quiet.later.1 good1 there1 (stands.later quiet.later) says (by simpa [boolToU32] using body)
      rw [same] at meets
      exact ⟨taken, _, .inl (by simp [Language.Forms.sifted, holds]), (meets.arm ends leaves onward_ id).from quiet.later id id rfl⟩
    | false =>
      have holds := says_no says
      obtain ⟨taken, picked, first, meets⟩ := ih (fun arm member => does arm (List.mem_cons_of_mem _ member)) (fun arm member => fits arm (List.mem_cons_of_mem _ member)) (stack := []) (rest := []) low quiet.later.1 good1 there1 (stands.later quiet.later)
        (fun yes => by
          obtain ⟨sieve, among, fit⟩ := some_fits yes
          rcases List.mem_cons.mp among with rfl | among
          · rw [holds] at fit; cases fit
          · exact ⟨sieve, among, fit⟩) (by simpa [boolToU32] using body)
      exact ⟨taken, picked, by simpa [Language.Forms.sifted, holds] using first, (meets.arm ends leaves onward_ id).from quiet.later id id rfl⟩

theorem optional_there {state : State} (there : value ≠ .nothing) : state.operate "optional_value" [value] = (state, .value value) := by
  cases value <;> first | rfl | exact absurd rfl there

theorem null_there {state : State} (there : value ≠ .nothing) : state.operate "ref.is_null" [value] = (state, .value (.truth false)) := by
  cases value <;> first | rfl | exact absurd rfl there

theorem Does.calling {called : Called} {given : List Form} (does : Does program heap m signatures size gives top false labels slots given signature.takes code after) (carries : Carries program functions m heap signatures)
    (calls : ∀ d ≤ top, CallsMeet program heap m signatures d) (is_call : called.In program given form) (known : signature ∈ signatures.signed called)
    (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry) :
    Does program heap m signatures size gives top last labels slots [form] [signature.gives] (code ++ [.CALL signature.place]) after := by
  intro pins d state s locals stack rest final outcome low ready good h
  rw [List.append_assoc] at h
  refine (does low ready good h).then is_call.stops fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
  obtain ⟨address, _, _, _, at_address, _⟩ := carries.signed known
  rw [pushed_append] at h
  obtain ⟨_, h⟩ := call_reference at_address h
  obtain ⟨body, _, defined, starts, state2, s2, ending, ends, said | ⟨later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩⟩ := calls _ low known at_address later1.1 good1.objects stand1 h
  · have called := is_call.ends give1 defined starts ends (by simp [said])
    exact .inr (.inr (.inr ⟨_, .inl ⟨_, (said ▸ called).stops (by simp), rfl, .unsaid rfl⟩⟩))
  · rw [← pushed_append] at h
    have called := is_call.ends give1 defined starts ends (by simp [is])
    rw [is] at called
    exact .inl ⟨_, s2, locals1, _, vs2, .cons called .nil, stands.all, later1.trans later2, ⟨good1.size_is, held2, good1.holds_later later2⟩, h⟩
  · have called := is_call.ends give1 defined starts ends fell.comes.ends
    exact .inr (.inl ⟨_, s2, locals1, _, called.stops fell.no_value, later1.trans later2, rfl, .falls fell (Good.fewer ⟨good1.size_is, held2, good1.holds_later later2⟩ grows)⟩)
/-- A call in place of the running function hands over to the called one. -/
theorem Does.handing {called : Called} {given : List Form} (does : Does program heap m signatures size gives top false labels slots given signature.takes code after) (carries : Carries program functions m heap signatures)
    (is_call : called.In program given form) (known : signature ∈ signatures.signed called) (same : signature.gives.fits gives) (free : .tried ∉ labels) :
    Does program heap m signatures size gives top true labels slots [form] [.never] (code ++ [.RETURN_CALL signature.place]) after := by
  intro pins d state s locals stack rest final outcome low ready good h
  rw [List.append_assoc] at h
  refine (does low ready good h).then is_call.stops fun {state1 _ _ _ _} give1 stand1 later1 good1 h => ?_
  obtain ⟨address, _, _, _, at_address, _⟩ := carries.signed known
  obtain ⟨rfl, kind, rfl⟩ := return_call_ends at_address h
  refine .inr (.inr (.inl (.inl ⟨free, state1, _, rfl, _, _, address, _, _, kind, pushed stack, known, same, at_address, stand1, good1.objects, later1, by rw [pushed_append],
    fun body locals done ending out defined starts ends is comes => ⟨{ done with locals := state1.locals }, ⟨rfl, rfl, rfl⟩, ?_⟩⟩)))
  have called := is_call.ends give1 defined starts ends (by rw [is]; exact comes.ends)
  rw [is] at called
  cases comes with
  | value => exact .inr ⟨rfl, _, rfl, .cons called .nil⟩
  | raised => exact .inl ⟨_, called.stops (by simp), rfl, .raised⟩
  | stopped => exact .inl ⟨_, called.stops (by simp), rfl, .stopped⟩
  | unsaid there => exact .inl ⟨_, called.stops (by simp), rfl, .unsaid there⟩

/-- What a number is spelled of where a machine is said to spell it: a small int. -/
theorem Stands.to_tell {state : State} (one : Stands heap s .int value vs) (fits : state.outgrown "int.text" [value] = false) :
    ∃ n word, value = .int n ∧ vs = [int64 word] ∧ heap.holds s word n ∧ Small n ∧ state.operate "int.text" [value] = (state, .value (.text (toString n))) := by
  rcases one.whole with ⟨n, word, rfl, rfl, holds⟩ | ⟨n, rfl⟩
  · have means : state.operate "int.text" [.int n] = (state, if Language.Forms.inWord n then .value (.text (toString n)) else .stuck Language.Forms.pastWord) := rfl
    by_cases low : Language.Forms.inWord n = true
    · exact ⟨n, word, rfl, rfl, holds, by simpa [Language.Forms.inWord, Small] using low, by rw [means, ite_eq_left low]⟩
    · rw [State.outgrown, means, ite_eq_right low] at fits
      · simp at fits
      all_goals nofun
  · have means : state.operate "int.text" [.bare n] = (state, .stuck Language.Forms.pastWord) := rfl
    rw [State.outgrown, means] at fits
    · simp at fits
    all_goals nofun

/-- An int a word is taken for is one the word holds. -/
theorem taken_int {state : State} {value : Value} (is : Worded holds s word value) (known : operation = "int.of_i64" ∨ operation = "i64.of_int") (fits : state.outgrown operation [value] = false) :
    ∃ n : Int, value = .int n ∧ Small n ∧ state.operate operation [value] = (state, .value (.int n)) := by
  cases value
  case int n =>
    have means : state.operate operation [.int n] = (state, if Language.Forms.inWord n then .value (.int n) else .stuck Language.Forms.pastWord) := by rcases known with rfl | rfl <;> rfl
    by_cases small : Language.Forms.inWord n = true
    · exact ⟨n, rfl, by simpa [Language.Forms.inWord, Small] using small, by rw [means, ite_eq_left small]⟩
    · have much : state.outgrown operation [.int n] = true := by
        rw [ite_eq_right small] at means
        rcases known with rfl | rfl <;> (rw [State.outgrown, means]; · simp) <;> nofun
      rw [much] at fits; cases fits
  case bare n =>
    have much : state.outgrown operation [.bare n] = true := by rcases known with rfl | rfl <;>
      simp [State.outgrown, State.operate, Language.Forms.outside, Language.Forms.operation, Language.Forms.of_word, Language.Forms.worded, Language.Forms.wordRows, List.lookup, Language.Forms.unmeant, Language.Forms.naming]
    rw [much] at fits; cases fits
  all_goals exact is.elim
/-- The lower half of a word read with its sign, of an int that half can hold. -/
theorem signed_half {state : State} {value : Value} (is : Worded holds s word value) (fits : state.outgrown "i64.extend_i32_s" [value] = false) :
    ∃ n : Int, value = .int n ∧ -2 ^ 31 ≤ n ∧ n < 2 ^ 32 ∧ state.operate "i64.extend_i32_s" [value] = (state, .value (.int (n.bmod (2 ^ 32)))) := by
  cases value
  case int n =>
    have means : state.operate "i64.extend_i32_s" [.int n] = (state, if -2 ^ 31 ≤ n ∧ n < 2 ^ 32 then .value (.int (n.bmod (2 ^ 32))) else .stuck Language.Forms.pastWord) := rfl
    by_cases low : -2 ^ 31 ≤ n ∧ n < 2 ^ 32
    · exact ⟨n, rfl, low.1, low.2, by rw [means, ite_eq_left low]⟩
    · have much : state.outgrown "i64.extend_i32_s" [.int n] = true := by
        rw [ite_eq_right low] at means
        (rw [State.outgrown, means]; · simp) <;> nofun
      rw [much] at fits; cases fits
  case bare n =>
    have much : state.outgrown "i64.extend_i32_s" [.bare n] = true := by
      simp [State.outgrown, State.operate, Language.Forms.outside, Language.Forms.operation, Language.Forms.of_word, Language.Forms.worded, Language.Forms.wordRows, List.lookup, Language.Forms.unmeant, Language.Forms.naming]
    rw [much] at fits; cases fits
  all_goals exact is.elim
/-- The lower half of a small int's word, read with its sign, stands for the number it says. -/
theorem widened_signed {s : Memory} (ready : heap.ready s) (is : heap.holds s word n) (low : -2 ^ 31 ≤ n) (high : n < 2 ^ 32) :
    Stands heap s (.small 32) (.int (n.bmod (2 ^ 32))) [int64 (signed_wide word.toUInt32)] := by
  have whole : word.toBitVec.toInt = n := heap.small_word ready is (by unfold Small; omega)
  have half : word.toUInt32.toBitVec.toInt = n.bmod (2 ^ 32) := by
    rw [← whole, UInt64.toBitVec_toUInt32, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (by decide)]
  have least := Int.le_bmod (x := n) (m := 2 ^ 32) (by decide)
  have most := Int.bmod_lt (x := n) (m := 2 ^ 32) (by decide)
  have same : (signed_wide word.toUInt32).toBitVec.toInt = n.bmod (2 ^ 32) := by
    rw [signed_wide, UInt64.toBitVec_ofBitVec, BitVec.toInt_ofInt, half, Int.bmod_eq_of_le (by omega) (by omega)]
  exact .small ((heap.small ready (by rw [same]; unfold Small; omega)).mpr same) (by omega)
/-- An int that is the lower half of its word, where a machine is said to halve or to widen it. -/
theorem halved_int {state : State} {value : Value} (is : Worded holds s word value) (known : operation = "i32.wrap_i64" ∨ operation = "i64.extend_i32_u") (fits : state.outgrown operation [value] = false) :
    ∃ n : Int, value = .int n ∧ 0 ≤ n ∧ n < 2 ^ 32 ∧ state.operate operation [value] = (state, .value (.int n)) := by
  cases value
  case int n =>
    have means : state.operate operation [.int n] = (state, if 0 ≤ n ∧ n < 2 ^ 32 then .value (.int n) else .stuck Language.Forms.pastWord) := by rcases known with rfl | rfl <;> rfl
    by_cases low : 0 ≤ n ∧ n < 2 ^ 32
    · exact ⟨n, rfl, low.1, low.2, by rw [means, ite_eq_left low]⟩
    · have much : state.outgrown operation [.int n] = true := by
        rw [ite_eq_right low] at means
        rcases known with rfl | rfl <;> (rw [State.outgrown, means]; · simp) <;> nofun
      rw [much] at fits; cases fits
  case bare n =>
    have much : state.outgrown operation [.bare n] = true := by rcases known with rfl | rfl <;>
      simp [State.outgrown, State.operate, Language.Forms.outside, Language.Forms.operation, Language.Forms.of_word, Language.Forms.worded, Language.Forms.wordRows, List.lookup, Language.Forms.unmeant, Language.Forms.naming]
    rw [much] at fits; cases fits
  all_goals exact is.elim

theorem compiled_meets {gives : Ty} (carries : Carries program functions m heap signatures) (short : top ≤ 2 ^ 62) (calls : ∀ d ≤ top, CallsMeet program heap m signatures d) (applies : ∀ d ≤ top, AppliesMeet program heap m signatures d) :
    ∀ {last labels slots forms types code after}, Compiled signatures size gives last labels slots forms types code after →
    Does program heap m signatures size gives top last labels slots forms types code after := by
  intro last labels slots forms types code after compiled
  induction compiled with
  | nil => intro pins d state s locals stack rest final outcome _ ready good h; exact .inl ⟨state, s, locals, [], [], .nil, .nil, .same ready, good, h⟩
  | cons first _ one two =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (one low ready good h).then .here fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    refine ((two low later1.1 good1 h).earlier first.grows).elim ?_ (Or.elim · ?_ ?_ |> .inr)
    · intro ⟨state2, s2, locals2, values2, vs2, give2, stand2, later2, good2, h⟩
      exact .inl ⟨state2, s2, locals2, _, _, .cons give1.ends give2, .cons (value.later later2) stand2, later1.trans later2, good2, by simpa using h⟩
    · intro ⟨state2, s2, locals2, ending, stop, later2, more⟩
      exact .inl ⟨state2, s2, locals2, ending, .later give1 stop, later1.trans later2, more⟩
    · intro hands
      exact .inr (hands.from later1 fun answer => answer.of (.later give1) nofun)
  | number is small few =>
    intro pins d state s locals stack rest final outcome _ ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I64 _)]) rfl h
    exact .inl ⟨state, s, locals, _, [_], .cons .number .nil, .cons (.small ((heap.small ready (is ▸ small)).mpr is) few) .nil, .same ready, good, h⟩
  | folded number_is is small few =>
    intro pins d state s locals stack rest final outcome _ ready good h
    rcases numbered_is carries _ number_is state (fun _ _ none => by cases none) with means | much
    rotate_left; · exact .inr (.inr (.inr ⟨state, .inl ⟨_, much.stops (by simp), rfl, .unsaid rfl⟩⟩))
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I64 _)]) rfl h
    exact .inl ⟨state, s, locals, _, [_], .cons means .nil, .cons (.small ((heap.small ready (is ▸ small)).mpr is) few) .nil, .same ready, good, h⟩
  | half_number is small =>
    intro pins d state s locals stack rest final outcome _ ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) rfl h
    exact .inl ⟨state, s, locals, _, [_], .cons .number .nil, .cons (.narrow (value := .int _) (show heap.holds s _ _ from (heap.small ready (is ▸ small)).mpr is)) .nil, .same ready, good, h⟩
  | @digits _ _ _ _ _ _ n at_place written _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨ints, _, ⟨address, at_address, counts⟩, all⟩ := carries.serves.digits _ at_place
    have means : Language.Forms.Ends program state (.text (toString n)) state (.value (.text (toString n))) := .text
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (fun stop => absurd ((means.same stop.ends).2 ▸ stop) Stops.no_value) fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons stands none =>
    cases none
    obtain ⟨rfl, same⟩ := give1.ends.same means
    cases same
    cases stands with | text is =>
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, word, quiet, holds, h⟩ := counts (Nat.le_trans low short) (all _ written).1 (all _ written).2 later1.1 is h
    rw [← pushed_append] at h
    exact .inl ⟨state1, s2, locals1, _, [int64 word], .cons .number .nil, .cons (.int holds) .nil, later1.trans quiet.later, good1.quiet quiet, h⟩
  | fitted fits _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rcases ih low ready good h with ⟨state', s', locals', values, vs, give, stand, done⟩ | meets
    · exact .inl ⟨state', s', locals', values, vs, give, stand.fitted fits, done⟩
    · exact .inr meets
  | constant known _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨⟨value, literal⟩, name, known⟩ := carries.constant _ _ known
    refine (ih low ready good h).then (fun stop => absurd (((literal state).same stop.ends).2 ▸ stop) Stops.no_value) fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons stands none =>
    cases none
    obtain ⟨rfl, same⟩ := give1.ends.same (literal state)
    cases same
    exact .inl ⟨state1, s1, locals1, _, _, .cons (Language.Forms.Ends.call (values := []) .nil known rfl (literal _) (by simp [Language.Forms.called])) .nil, stands.all, later1, good1, by simpa using h⟩
  | kept known number_is _ inner ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨c, member, is_value, at_held, at_filled⟩ := carries.serves.kept _ known
    obtain ⟨apart, one, two, yes, is_held, is_filled, is_yes, stands⟩ := heap.kept ready c member
    rcases numbered_is carries _ number_is state (fun _ _ none => by cases none) with means | much
    rotate_left; · exact .inr (.inr (.inr ⟨state, .inl ⟨_, much.stops (by simp), rfl, .unsaid rfl⟩⟩))
    have h := global_ends at_filled is_filled h
    rw [is_yes] at h
    obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
    refine Meets.arm ?_ (kept_values body values_nil) leaves h id
    split at body
    · refine (ih (stack := []) low ready good body).then id fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
      cases stand1 with | cons value none =>
      cases none
      obtain ⟨rfl, same⟩ := give1.ends.same means
      cases same
      obtain ⟨v, rfl, holds⟩ := value.fills
      obtain ⟨_, one, two, _, is_held, is_filled, _⟩ := heap.kept later1.1 c member
      have own : Own heap.frozen heap.holder heap.types heap.constants heap.shared heap.holds heap.text s1 (s1.keeping c one two v) := .keep member (is_value ▸ holds) is_held is_filled
      have later : heap.Later s1 (s1.keeping c one two v) := Own.later later1.1 own (fun _ _ there _ => there) ⟨[], (List.append_nil _).symm⟩
      have quiet : heap.Quiet s1 (s1.keeping c one two v) := ⟨⟨later, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun entry shares address there => by
        have ⟨a, b⟩ := heap.constants_apart entry shares address there c member
        simp [Memory.keeping, Array.set!_eq_setIfInBounds, Ne.symm a, Ne.symm b]⟩, fun _ is => is.as rfl rfl⟩
      have h := global_put (stack := []) at_held is_held h
      have h := straight_ends (code := [.CONST (.I32 1)]) (stack := []) (stack' := [number (.I32 1)]) (locals := locals1) rfl h
      have h := global_put (stack := []) (kept := two) at_filled (by simp [Array.set!_eq_setIfInBounds, apart, is_filled]) h
      have h := global_ends (stack := []) (kept := { one with VALUE := v }) at_held (by
        have inside := (Array.getElem?_eq_some_iff.mp is_held).1
        simp [Array.set!_eq_setIfInBounds, Ne.symm apart, inside]) h
      exact .inl ⟨_, s1.keeping c one two v, locals1, _, [_], give1, (value.later later).all, later1.trans later, (good1.quiet quiet).fewer inner.grows, h⟩
    · next there =>
      have body := global_ends (stack := []) at_held is_held body
      exact .inl ⟨state, s, locals, _, [_], .cons means .nil, (Stands.filled (is_value ▸ stands there)).all, .same ready, good, body⟩
  | @shared key _ _ _ _ known =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨shared, there, type_is, at_held, _⟩ := carries.serves.shared _ _ known
    cases given : List.lookup key state.globals with
    | none => exact .inr (.inr (.inr ⟨_, .inl ⟨_, (Language.Forms.Ends.unset carries.machine given).stops (by simp), rfl, .unsaid rfl⟩⟩))
    | some value =>
      obtain ⟨kept, is_kept, stands⟩ := (good.objects.shared _ _ there).held _ given
      exact .inl ⟨state, s, locals, _, [_], .cons (.shared given) .nil, (type_is ▸ stands).all, .same ready, good, global_ends at_held is_kept h⟩
  | share known unfilled some_type inner ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨shared, there, type_is, at_held, _⟩ := carries.serves.shared _ _ known
    have never_filled := carries.serves.unfilled _ _ _ known there unfilled
    rw [List.append_assoc] at h
    refine (ih low ready good h).then Stops.share fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons stands none =>
    cases none
    obtain ⟨v, rfl⟩ := stands.single some_type
    obtain ⟨old, is_old⟩ := heap.shared_there later1.1 _ (lookup_mem there) shared.held (by simp [Shared.places])
    have later := global_later (v := v) later1.1 (lookup_mem there) (by simp [Shared.places]) is_old
    have h := global_ends (stack := stack) at_held (global_there is_old) (global_put (stack := stack) at_held is_old (by simpa using h))
    have held := good1.objects.shares (value := _) later there rfl rfl rfl rfl (fun _ is => is.as rfl rfl) (fun address no => global_else (by rintro rfl; exact no (by simp [Shared.places])))
      ⟨fun given is => ⟨_, global_there is_old, by cases is; exact (type_is ▸ stands).later later⟩, fun _ is => by simp [never_filled] at is⟩
    exact .inl ⟨_, _, locals1, _, [_], .cons (.share give1.ends) .nil, (stands.later later).all, later1.trans later, ⟨good1.size_is, held, good1.holds_later later⟩, h⟩
  | @keeping key _ _ _ _ _ _ _ _ result known has_flag some_type one_long inner ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨shared, there, type_is, at_held, flagged⟩ := carries.serves.shared _ _ known
    obtain ⟨flag, is_flag, at_flag⟩ := flagged _ has_flag
    obtain ⟨kept_flag, there_flag, says⟩ := (good.objects.shared _ _ there).filled _ is_flag
    have h := global_ends at_flag there_flag h
    rw [says] at h
    obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
    refine Meets.arm ?_ (kept_values body values_nil) (show LeavesLabel (Option.toList result).length [] inside given from one_long ▸ leaves) h id
    cases known_value : List.lookup key state.globals with
    | none =>
      simp only [known_value] at body
      refine (ih (stack := []) low ready good (by simpa [boolToU32] using body)).then (Stops.kept known_value) fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
      cases stand1 with | cons stands none =>
      cases none
      obtain ⟨v, rfl⟩ := stands.single some_type
      have two_places := heap.shared_two _ (lookup_mem there)
      have apart : flag ≠ shared.held := fun same => two_places (same ▸ is_flag)
      obtain ⟨old, is_old⟩ := heap.shared_there later1.1 _ (lookup_mem there) shared.held (by simp [Shared.places])
      have later2 := global_later (v := v) later1.1 (lookup_mem there) (by simp [Shared.places]) is_old
      obtain ⟨old_flag, is_old_flag⟩ := heap.shared_there later2.1 _ (lookup_mem there) flag (by simp [Shared.places, is_flag])
      have later3 := global_later (v := number (.I32 1)) later2.1 (lookup_mem there) (by simp [Shared.places, is_flag]) is_old_flag
      have later := later2.trans later3
      have h := global_put (stack := []) at_held is_old h
      have h := straight_ends (code := [.CONST (.I32 1)]) (stack := []) (stack' := [number (.I32 1)]) (locals := locals1) rfl h
      have h := global_put (stack := []) at_flag is_old_flag h
      have held_there := (global_else (s := { s1 with GLOBALS := s1.GLOBALS.set! shared.held { old with VALUE := v } }) (new := { old_flag with VALUE := number (.I32 1) }) (Ne.symm apart)).trans (global_there (new := { old with VALUE := v }) is_old)
      have h := global_ends (stack := []) at_held held_there h
      have held := good1.objects.shares (value := _) later there rfl rfl rfl rfl (fun _ is => is.as rfl rfl)
        (fun address no => (global_else (by rintro rfl; exact no (by simp [Shared.places, is_flag]))).trans (global_else (by rintro rfl; exact no (by simp [Shared.places]))))
        ⟨fun given is => ⟨_, held_there, by cases is; exact (type_is ▸ stands).later later⟩, fun _ is => ⟨_, by cases is_flag.symm.trans is; exact global_there is_old_flag, rfl⟩⟩
      have good2 : Good heap pins size _ (State.share _ key _) _ locals1 := ⟨good1.size_is, held, good1.holds_later later⟩
      exact .inl ⟨_, _, locals1, _, [_], .cons (.keeps_first known_value give1.ends) .nil, (stands.later later).all, later1.trans later, good2.fewer inner.grows, h⟩
    | some value =>
      simp only [known_value] at body
      obtain ⟨kept, is_kept, stands⟩ := (good.objects.shared _ _ there).held _ known_value
      exact .inl ⟨state, s, locals, _, [_], .cons (.kept known_value) .nil, (type_is ▸ stands).all, .same ready, good, global_ends (stack := []) at_held is_kept (by simpa [boolToU32] using body)⟩
  | text known =>
    intro pins d state s locals stack rest final outcome _ ready good h
    obtain ⟨v, is, h⟩ := text_ends carries.serves known ready h
    exact .inl ⟨state, s, locals, _, [v], .cons .text .nil, .cons (.text is) .nil, .same ready, good, h⟩
  | @written made t _ n _ _ _ spelled known size_is =>
    intro pins d state s locals stack rest final outcome _ ready good h
    rw [carries.serves.spelling] at spelled
    obtain ⟨items, place, items_is, place_is, arrays, structs, _⟩ := carries.serves.spelled _ spelled
    obtain ⟨segment, at_data, there⟩ := carries.serves.literals _ _ known s ready
    obtain ⟨quiet, is⟩ := written_quiet (t := t) ready spelled items_is place_is size_is
    have h := written_ends (stack := stack) arrays structs at_data there rfl (by rw [size_is, _root_.Wasm.ByteArray.toList_eq_data_toList]; rfl) h
    exact .inl ⟨state, _, locals, _, [_], .cons .text .nil, .cons (.text is) .nil, quiet.later, good.quiet quiet, h⟩
  | built is typed fixed =>
    intro pins d state s locals stack rest final outcome _ ready good h
    obtain ⟨address, kept, at_address, at_kept, stands⟩ := carries.serves.built _ _ fixed s ready
    obtain ⟨under, held, between, given, shape, ⟨got, found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
    simp only [global_z, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.some.injEq] at found
    subst found
    rw [List.append_nil] at shape
    exact .inl ⟨state, s, locals, _, [kept.VALUE], prebuilt_gives is, (stands _ (carries.serves.cases ▸ carries.serves.closures ▸ typed)).all, .same ready, good, by
      rw [List.singleton_append, pushed_cons, shape]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h⟩
  | @made word shaped labels slots forms code _ last known some_values _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) (rest := code ++ [.STRUCT_NEW _] ++ rest) rfl (by simpa using h)
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .case fun {state1 s1 locals1 values vs} give1 stand1 later1 good1 h => ?_
    rw [carries.serves.cases] at known
    have lengths := stand1.length some_values
    obtain ⟨new, at_type, holds, h⟩ := made_ends (front := [_]) carries.serves.typed (.inl ⟨known, rfl⟩) lengths.1 h
    have at_new : ({ s1 with STRUCTS := s1.STRUCTS ++ #[new] } : Memory).STRUCTS[s1.STRUCTS.size]? = some new := by simp
    have shape : new = ⟨new.TYPE, (.val (number (.I32 shaped.tag)) :: vs.reverse.map .val).toArray⟩ := congrArg (structinst.mk new.TYPE) holds
    have quiet := grown_quiet (new := new) later1.1 (Heap.case_frozen known) at_type
    exact .inl ⟨_, _, locals1, _, [.ref (.REF_STRUCT_ADDR s1.STRUCTS.size)], .cons (.case give1) .nil, Stands.all (.case known at_type (at_new.trans (congrArg some shape)) lengths.2 (by simp [lengths.1]) fun i type part v one two three =>
      (stand1.part some_values i type part v one two three).later quiet.later), later1.trans quiet.later, good1.quiet quiet, h⟩
  | @record word shaped labels slots forms code _ last known apart sizes some_values _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    have h := straight_ends (stack := stack) (stack' := shaped.front ++ stack) (locals := locals) (code := shaped.start) (rest := code ++ [.STRUCT_NEW _] ++ rest) (by unfold Class.start Class.front; split <;> rfl) (by simpa using h)
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .record fun {state1 s1 locals1 values vs} give1 stand1 later1 good1 h => ?_
    rw [carries.serves.classes] at known
    have lengths := stand1.length some_values
    have makes : heap.makes word shaped.toShape shaped.front := .inr ⟨_, known, rfl, rfl⟩
    obtain ⟨new, at_type, holds, h⟩ := made_ends carries.serves.typed makes lengths.1 h
    have later := object_later (new := new) (type := .record word) later1.1 (by simp [Heap.holder, holder, known]) at_type
    have at_new : (s1.STRUCTS ++ #[new])[s1.STRUCTS.size]? = some new := by simp
    have shape : new = ⟨new.TYPE, ((shaped.front ++ vs.reverse).map .val).toArray⟩ := by rw [← holds]
    have objects := good1.objects.made (object := .record word (shaped.fields.zip values)) later rfl rfl (fun entry member => let ⟨_, _, _, there, _⟩ := heap.placed later1.1 entry member; kept_grown there) (fun _ member => ⟨member, rfl⟩) (.record known at_type (at_new.trans (congrArg some shape)) (by simp [lengths.1]) fun i name type one two => by
      have inside := (List.getElem?_eq_some_iff.mp two).1
      have value := List.getElem?_eq_getElem (l := values) (i := i) (lengths.2 ▸ inside)
      have v := List.getElem?_eq_getElem (l := vs.reverse) (i := i) (by simpa [lengths.1] using inside)
      exact ⟨_, _, zip_finds apart one value, v, (stand1.part some_values i type _ _ two value v).later later⟩) (fun _ is => is.as rfl rfl) nofun
    exact .inl ⟨_, _, locals1, _, [.ref (.REF_STRUCT_ADDR s1.STRUCTS.size)], .cons (.record give1) .nil, Stands.all (.record (by rw [← good1.objects.size]; simp)), later1.trans later,
      ⟨good1.size_is, objects, good1.holds_later later⟩, h⟩
  | @get _ _ _ _ _ _ shaped i field type _ _ known field_is type_is ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .get fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rw [carries.serves.classes] at known
    obtain ⟨v, rfl⟩ := value.single nofun
    obtain ⟨place, address, kept, vs, fields, rfl, is, typed, there, object, at_address, size, holds⟩ := good1.objects.instance_ value known
    cases is
    obtain ⟨part, v, found, at_i, stands⟩ := holds i field type field_is type_is
    have few := few_parts carries.serves.typed (.inr ⟨_, known, rfl, rfl⟩) type_is
    have h := get_ends (v := v) at_address (by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]; simp [List.getElem?_append_right, at_i]) h
    exact .inl ⟨_, s1, locals1, _, [v], .cons (.get give1.ends (by simp [State.part, object, Language.Forms.Object.fields, found])) .nil, stands.all, later1, good1, h⟩
  | @put _ _ _ _ _ _ _ _ shaped i field _ _ known apart field_is type_is some_value ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .put fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons subject more =>
    cases more with | cons value none =>
    cases none
    rw [carries.serves.classes] at known
    obtain ⟨v, rfl⟩ := subject.single nofun
    obtain ⟨w, rfl⟩ := value.single some_value
    obtain ⟨place, address, kept, vs, fields, rfl, is, typed, there, object, at_address, size, holds⟩ := good1.objects.instance_ subject known
    cases is
    have makes : heap.makes _ shaped.toShape shaped.front := .inr ⟨_, known, rfl, rfl⟩
    have h := put_ends carries.serves.typed makes typed at_address h
    obtain ⟨later, objects⟩ := good1.objects.written later1.1 known typed there at_address size holds apart field_is type_is value (few_parts carries.serves.typed makes type_is)
    exact .inl ⟨_, _, locals1, _, [], .cons (.put give1 (changed_is object) (by simp)) .nil, .cons .nothing .nil, later1.trans later,
      ⟨good1.size_is, objects, good1.holds_later later⟩, h⟩
  | raise first known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | text is =>
    obtain ⟨address, at_address, raises⟩ := carries.serves.raise _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, exception, later2, raised, rfl, rfl⟩ := raises later1.1 is h
    exact .inr (.inl ⟨state1, s2, locals1, _, (Language.Forms.Ends.prim (outcome := .raised (.text _)) give1 (by simp [Program.operate, said_of_inside program (operation := "raise_text") (state := state1) (values := [.text _]) rfl rfl, State.operate, Language.Forms.outside, Language.Forms.operation]) (by simp)).stops (by simp), later1.trans later2.later, rfl, .falls (.raised raised) ((good1.quiet later2).fewer first.grows)⟩)
  | @tried labels slots body one body_code after_body x caught place held taking last handler other handler_code after_handler type key result _ body_is catching taken takes handler_is one_fits other_fits shape body_ih handler_ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨_, _, _, _, less, run, leaves, h⟩ := block_ends h
    obtain ⟨at_tag, _, a, b, is_type, expands⟩ := carries.serves.catching _ _ catching
    obtain ⟨_, _, _, _, less1, run1, leaves1, run⟩ := typed_block_ends (results := [a, b]) (caught_type is_type expands) run
    obtain ⟨_, _, _, _, _, less2, run2, leaves2, run1⟩ := try_ends run1
    obtain ⟨lowest, _, _, _, less3, run3, leaves3, run2⟩ := label_ends run2
    rw [← List.append_nil body_code] at run3
    have known := kept_values run values_nil
    have known1 := kept_values run1 values_nil
    have known2 := kept_values run2 values_nil
    have known3 := kept_values run3 values_nil
    rcases (body_ih (stack := []) (d := lowest) (by omega) ready good run3).fitted one_fits body_is.grows with ⟨state1, s1, locals1, values, vs, give1, stand1, later1, good1, run3⟩ | ⟨state1, s1, locals1, ending, stop, later1, rfl, left⟩ | (⟨free, _⟩ | ⟨free, _⟩) | ⟨done, answer⟩
    · cases stand1 with | cons stands none =>
      cases none
      obtain ⟨rfl, rfl⟩ := ends_done run3
      cases leaves3
      obtain ⟨rfl, rfl⟩ := ends_done (values_within (rest := []) known3 run2)
      cases leaves2
      obtain ⟨rfl, rfl⟩ := ends_branch (values_within known2 run1)
      cases leaves1 with | outer some =>
      rw [List.append_assoc] at run
      obtain ⟨rfl, rfl⟩ := ends_branch (values_within known1 run)
      have sized : result.toList.length = type.size := shape.resolve_left (by rintro rfl; cases stands)
      dsimp only [Outcome.stack] at leaves
      generalize is : ([] ++ _ : List instr) = left at leaves
      cases leaves with
      | outer no => exact absurd no (by decide)
      | @here under given count =>
        have := congrArg List.length is
        simp only [List.nil_append, List.append_nil, pushed_size, List.length_append, count, sized, stands.size] at this
        cases List.length_eq_zero_iff.mp (show under.length = 0 by omega)
        simp only [List.nil_append, List.append_nil] at is
        subst is
        exact .inl ⟨state1, s1, locals1, _, _, .cons (.untried give1.ends rfl) .nil, stands.all, later1, good1, ends_pushed (by rw [List.append_nil] at h; exact h.higher (Nat.le_of_lt less))⟩
    · obtain ⟨rfl, left⟩ := (left.out known3 leaves3 run2).resolve_left (by rintro ⟨_, no, _⟩; simp at no)
      rcases left.handled known2 leaves2 run1 with ⟨t, exception, rfl, rfl, ⟨v, there, is⟩, good1⟩ | ⟨uncaught, rfl, left⟩
      · cases catches (by exact at_tag) there leaves2
        rw [List.append_assoc] at run1
        obtain ⟨rfl, rfl⟩ := ends_branch (values_within (given := pushed [v, v]) pushed_values run1)
        generalize is_two : ([] ++ pushed [v, v] : List instr) = left at leaves1
        cases leaves1 with
        | outer no => exact absurd no (by decide)
        | @here under given count =>
        have := congrArg List.length is_two
        simp only [List.nil_append, pushed_size, List.length_append, count, List.length_cons, List.length_nil] at this
        cases List.length_eq_zero_iff.mp (show under.length = 0 by omega)
        subst is_two
        obtain ⟨locals2, good2, run⟩ := taken.ends carries.serves later1.1 is good1 takes (rest := handler_code ++ []) (ends_pushed (stack := []) (vs := [v, v]) (by simpa using run))
        have meets := ((handler_ih (stack := []) (by omega) later1.1 good2 (run.higher (Nat.le_of_lt less1))).earlier (lookup_grows takes.2.2)).fitted other_fits handler_is.grows
        exact ((meets.arm known leaves h (lookup_grows takes.2.2)).higher (Nat.le_of_lt less)).from later1 (outer := [.tried body key handler]) (fun give => .cons (.caught stop.ends rfl give.ends) .nil)
          (fun more => (Language.Forms.Ends.caught stop.ends rfl more.ends).stops fun value same => Stops.no_value (value := value) (same ▸ more)) rfl
      · obtain ⟨rfl, left⟩ := (left.out known1 leaves1 run).resolve_left (by rintro ⟨_, no, _⟩; simp at no)
        obtain ⟨rfl, left⟩ := (left.out known leaves h).resolve_left (by rintro ⟨_, no, _⟩; simp at no)
        exact .inr (.inl ⟨state1, s1, locals1, ending, (Language.Forms.Ends.untried stop.ends uncaught).stops fun value same => Stops.no_value (value := value) (same ▸ stop), later1, rfl, left⟩)
    · exact absurd (List.mem_cons_self) free
    · exact absurd (List.mem_cons_self) free
    · rcases answer with ⟨ending, stop, is, comes⟩ | ⟨no, _⟩
      · have uncaught : ending.caught = none := by cases ending <;> first | rfl | cases is
        exact .inr (.inr (.inr ⟨done, .inl ⟨ending, (Language.Forms.Ends.untried stop.ends uncaught).stops fun value same => Stops.no_value (value := value) (same ▸ stop), is, comes⟩⟩))
      · cases no
  | truth =>
    intro pins d state s locals stack rest final outcome _ ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 _)]) rfl h
    exact .inl ⟨state, s, locals, _, [_], .cons .truth .nil, .cons .truth .nil, .same ready, good, h⟩
  | nothing =>
    intro pins d state s locals stack rest final outcome _ ready good h
    exact .inl ⟨state, s, locals, _, [], .cons .nothing .nil, .cons .nothing .nil, .same ready, good, h⟩
  | name known =>
    intro pins d state s locals stack rest final outcome _ ready good h
    obtain ⟨value, v, read, there, stands⟩ := good.holds _ _ _ known
    have h := straight_ends (stack := stack) (locals := locals) (code := [.LOCAL_GET _]) (by rw [straight_get there]; rfl) h
    exact .inl ⟨state, s, locals, _, [v], .cons (.name (show state.locals.lookup _ = _ from read)) .nil, stands.all, .same ready, good, h⟩
  | @set _ _ _ _ _ _ place _ _ _ some_value free inside _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .set fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    have h := straight_ends (code := [.LOCAL_TEE place]) (locals' := locals1.set! place.toNat (some v)) (stack' := v :: stack) (by simp [straight, good1.size_is, inside]) h
    exact .inl ⟨_, s1, _, _, [v], .cons (.set give1.ends) .nil, value.all, later1, good1.write free inside value, h⟩
  | only _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    exact (ih low ready good h).from (.same ready) (fun give => .cons (.block give) .nil) .block rfl
  | block first _ one two =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc, List.append_assoc] at h
    refine (one low ready good h).then (fun stop => .block stop.here) fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    exact ((two low later1.1 good1 (drops value h)).earlier first.grows).from later1 (give_block give1) (stops_block give1) rfl
  | @choose labels slots condition _ between last yes_form _ _ _ no_form _ _ _ type _ asked yes_code no_code yes_fits no_fits _ cond_ih yes_ih no_ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (cond_ih low ready good h).then .choose fun {state1 s1 _ _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | @truth yes =>
    obtain ⟨mid, inside, given, arm, leaves, h⟩ := choice_ends h
    have known := kept_values arm values_nil
    have finish : ∀ {names : Slots} {one}, (∀ {key entry}, between.lookup key = some entry → names.lookup key = some entry) → type.or_never one →
        Meets program heap pins m signatures size gives slots last (.arm :: labels) [if yes then yes_form else no_form] [one] names state1 s1 d [] [] mid inside →
        Meets program heap pins m signatures size gives slots last labels [.choose condition yes_form no_form] [type] between state s d stack rest final outcome := by
      intro names one grows fits meets
      have meets := (meets.arm known leaves h grows).from later1 (outer := [.choose condition yes_form no_form]) (fun give => .cons (.choose give1.ends give.ends) .nil) (stops_choose give1) rfl
      exact meets.fitted fits id
    cases yes with
    | true => exact finish yes_code.grows yes_fits ((yes_ih (stack := []) (rest := []) low later1.1 good1 (by simpa [boolToU32] using arm)).earlier asked.grows)
    | false => exact finish no_code.grows no_fits ((no_ih (stack := []) (rest := []) low later1.1 good1 (by simpa [boolToU32] using arm)).earlier asked.grows)
  | fits asked some_value unused inside code_is arms_are fits one ih arms_ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .fits fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    have written {x : localidx} (less : x.toNat < size) : straight locals1 (v :: stack) [.LOCAL_SET x] = some (locals1.set! x.toNat (some v), stack) := by simp [straight, good1.size_is, less]
    have h := straight_ends (code := [.LOCAL_SET _]) (written inside) h
    obtain ⟨held, picked, first, meets⟩ := arms_meet short carries.serves carries.tagged code_is (fun arm member => ⟨arms_ih arm member, (arms_are arm member).grows⟩) fits low later1.1 (good1.scratch unused)
      (at_same (by rw [good1.size_is]; exact inside)) value nofun h
    exact (meets.earlier asked.grows).from later1 (fun give => .cons (.fits give1.ends first give.ends) .nil) (stops_fits give1 first) rfl
  | sifts asked some_value unused inside code_is whole nothing_left arms_are fits one ih arms_ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .sifts fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    have written {x : localidx} (less : x.toNat < size) : straight locals1 (v :: stack) [.LOCAL_SET x] = some (locals1.set! x.toNat (some v), stack) := by simp [straight, good1.size_is, less]
    have h := straight_ends (code := [.LOCAL_SET _]) (written inside) h
    have good2 := good1.scratch (v := some v) unused
    obtain ⟨taken, picked, first, meets⟩ := sifts_meet short carries.sieves code_is nothing_left (fun arm member => ⟨arms_ih arm member, (arms_are arm member).grows⟩) fits low later1.1 good2
      (at_same (by rw [good1.size_is]; exact inside)) value (fun full => by
        obtain ⟨sieve, among, says⟩ := complete_fits (carries.serves.cases ▸ whole full) value good2
        obtain ⟨sieve, there, rfl⟩ := all_apart_mem among
        exact ⟨sieve, there, (apart_held sieve) ▸ says⟩) h
    exact (meets.earlier asked.grows).from later1 (fun give => .cons (sifts_ends give1 first give.ends) .nil) (fun stop => (sifts_ends give1 first stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl
  | @loop _ _ _ one _ _ _ _ _ _ _ asked again shut cond_ih body_ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨least, between, inside, given, less, run, leaves, h⟩ := block_ends h
    rcases loop_meets (fun _ _ => True) (fun _ _ => True) (fun _ _ => trivial) (fun low ready good _ run => by
        rw [List.append_assoc] at run
        rcases cond_ih (stack := []) low ready good run with ⟨state1, s1, locals1, _, _, give1, stand1, later1, good1, run⟩ | leaves
        · cases stand1 with | cons value none =>
          cases none
          cases value with | @truth yes =>
          exact .inl ⟨yes, state1, s1, locals1, give1.ends, later1, good1, straight_ends (code := [.TESTOP (.inn .I32) .EQZ]) (by cases yes <;> rfl) run⟩
        · exact .inr leaves) (fun low ready good _ run => body_ih low ready good run) (fun _ _ => trivial) (fun _ _ => trivial)
      shut asked.grows again.grows least (by omega) ready good trivial (test := one ++ [.TESTOP (.inn .I32) .EQZ]) (by simpa using run) with ⟨rfl, state', s', locals', ends, later, good, rfl, below, rfl⟩ | meets
    · cases leaves with
      | here none =>
        cases List.length_eq_zero_iff.mp none
        exact .inl ⟨state', s', locals', _, [], .cons ends .nil, .cons .nothing .nil, later, good, h.higher (Nat.le_of_lt less)⟩
      | outer no => simp at no
    · exact (meets.arm (result := none) (kept_values run values_nil) leaves h id).higher (Nat.le_of_lt less)
  | @count labels slots limit whole one between key limit_place place body type round after last asked some_number limit_takes place_takes round_is alone cond_ih body_ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (cond_ih low ready good h).then .count fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rcases value.numbered some_number with ⟨n, word, rfl, word_is, holds, has⟩ | ⟨n, rfl⟩; rotate_left
    · exact .inr (.inr (.inr ⟨state1, .inl ⟨_, (Language.Forms.Ends.count_of_none give1.ends).stops (by simp), rfl, .unsaid rfl⟩⟩))
    cases word_is
    by_cases enough : program.counts n
    rotate_left
    · exact .inr (.inr (.inr ⟨state1, .inl ⟨_, (Language.Forms.Ends.count_unsaid give1.ends enough).stops (by simp), rfl, .unsaid rfl⟩⟩))
    have good3 := (good1.write limit_takes.1 limit_takes.2.1 (.of_number has holds)).write place_takes.1 place_takes.2.1 (.of_number some_number ((heap.small (word := 0) later1.1 (by unfold Small; decide)).mpr rfl))
    rw [count_code, List.append_assoc, List.append_assoc] at h
    have h := straight_ends (locals' := (locals1.set! limit_place.toNat (some (int64 word))).set! place.toNat (some (int64 0))) (code := [.LOCAL_SET limit_place, .CONST (.I64 0), .LOCAL_TEE place, .DROP]) (stack' := stack)
      (by simp [straight, good1.size_is, limit_takes.2.1, place_takes.2.1]) h
    obtain ⟨least, mid, inside, given, less, run, leaves, h⟩ := block_ends h
    let kept (d : Nat) (state : State) : Prop := (∃ i : Int, state.read key = some (.int i) ∧ 0 ≤ i ∧ i + d < 2 ^ 62 ∧ (n < 2 ^ 62 → i < 2 ^ 62)) ∧ state.read (limitOf key) = some (.int n)
    let entered (d : Nat) (state : State) : Prop := (∃ i : Int, state.read key = some (.int i) ∧ 0 ≤ i ∧ i + d < 2 ^ 62 ∧ (n < 2 ^ 62 → i < 2 ^ 62) ∧ i < n) ∧ state.read (limitOf key) = some (.int n)
    have place_known : (counting between key limit_place place whole).lookup (.own key) = some (place, whole) := by simp [counting]
    have limit_known : (counting between key limit_place place whole).lookup (.own (limitOf key)) = some (limit_place, whole) := by
      have apart : (Key.own (limitOf key) == Key.own key) = false := beq_eq_false_iff_ne.mpr fun same => limitOf_other (Key.own.inj same)
      simp [counting, List.lookup_cons, apart]
    have free : (counting between key limit_place place whole).free place key := by
      intro entry member same
      rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact place_takes.1 entry member same
    have stands {state : State} {s locals name at_ i} (good : Good heap pins size (counting between key limit_place place whole) state s locals) (known : (counting between key limit_place place whole).lookup (.own name) = some (at_, whole)) (is : state.read name = some (.int i)) :
        ∃ word, At locals at_ (int64 word) ∧ heap.holds s word i := by
      obtain ⟨_, _, read, there, stands⟩ := good.holds _ _ _ known
      cases read.symm.trans is
      rcases stands.numbered some_number with ⟨_, _, same, word_is, holds, _⟩ | ⟨_, same⟩; rotate_left; · cases same
      cases same; cases word_is; exact ⟨_, there, holds⟩
    have rounds := loop_meets (program := program) (m := m) (signatures := signatures) (gives := gives) (top := top) (last := last) (isOpen := true) (labels := labels) (condition := .prim "int.lt" [.name key, .name (limitOf key)]) (body := .block [.set key (.prim "int.add" [.name key, .number 1]), body])
      (test := count_done limit_place place) (round := count_up place ++ round) (between := counting between key limit_place place whole) (type := type) (after := after) kept entered
      (fun lower ⟨⟨i, at_, from_, to, low⟩, more⟩ => ⟨⟨i, at_, from_, by omega, low⟩, more⟩)
      (fun {d state s locals rest final outcome} low ready good keeps run => by
        obtain ⟨⟨i, at_, from_, to, small⟩, more⟩ := keeps
        obtain ⟨p, at_place, p_is⟩ := stands good place_known at_
        obtain ⟨l, at_limit, l_is⟩ := stands good limit_known more
        obtain ⟨_, rfl⟩ := run.some
        refine .inl ⟨_, state, s, locals, Language.Forms.counted_asks at_ more (fun is => low_words (enough.2 is) from_ small), .same ready, good, straight_ends (stack := []) (code := count_done limit_place place) ?_ run⟩
        rw [count_done, straight_get at_place, straight_get at_limit, ← heap.reached ready p_is (by unfold Small; omega) l_is enough.1]; rfl)
      (fun {d state s locals rest final outcome} low ready good keeps run => by
        obtain ⟨⟨i, at_, from_, to, small, below⟩, more⟩ := keeps
        obtain ⟨p, at_place, p_is⟩ := stands good place_known at_
        obtain ⟨_, rfl⟩ := run.some
        have there : place.toNat < locals.size := by rw [good.size_is]; exact place_takes.2.1
        have p_small := heap.small_word ready p_is (by unfold Small; omega)
        have up : (p + 1).toBitVec.toInt = i + 1 := by
          rw [UInt64.toBitVec_add, sum_exact (by rw [p_small]; unfold Small; omega) (by unfold Small; decide), p_small]; rfl
        have good := good.write free place_takes.2.1 (.of_number (has.less (by omega)) ((heap.small ready (by rw [up]; unfold Small; omega)).mpr up))
        have run := straight_ends (stack := []) (stack' := []) (locals' := locals.set! place.toNat (some (int64 (p + 1)))) (code := count_up place)
          (by rw [count_up, straight_get at_place]; show (if place.toNat < locals.size then _ else none) = _; rw [ite_eq_left there]; rfl) (by simpa only [List.append_assoc] using run)
        have give : Give program state [_] _ [_] := .cons (Language.Forms.counted_up at_ (in_word_from from_ (by omega)) (in_word_from (by omega) (by omega))) .nil
        exact (body_ih low ready (good.fewer fun h => lookup_grows (.inr place_known) h) run).from (.same ready) (fun last => give_block give (.cons (.block last) .nil)) (fun stop => stops_block give (.block stop)) rfl)
      (fun ⟨⟨i, at_, from_, more, small⟩, to⟩ ends => by
        obtain ⟨rfl, is⟩ := ends.same (Language.Forms.counted_asks at_ to (fun is => low_words (enough.2 is) from_ small))
        exact ⟨⟨i, at_, from_, more, small, by simpa using is⟩, to⟩)
      (fun {d state state' ending} ⟨⟨i, at_, from_, more, _, below⟩, to⟩ ends => by
        have ends := ends.rest (Language.Forms.counted_up at_ (in_word_from from_ (by omega)) (in_word_from (by omega) (by omega)))
        refine ⟨⟨i + 1, by rw [ends.keeps alone.1, Language.Forms.read_write, ite_eq_left rfl], by omega, by omega, by omega⟩, ?_⟩
        rw [ends.keeps alone.2, Language.Forms.write_keeps limitOf_other.symm, to])
      nofun id round_is.grows least (by omega) later1.1 good3
      ⟨⟨0, by rw [Language.Forms.read_write, ite_eq_left rfl], by omega, by omega, by omega⟩, by rw [Language.Forms.write_keeps limitOf_other.symm, Language.Forms.read_write, ite_eq_left rfl]⟩
      (by simpa only [List.append_assoc] using run)
    have grows : ∀ {name entry}, between.lookup name = some entry → (counting between key limit_place place whole).lookup name = some entry := counting_grows limit_takes place_takes
    rcases rounds with ⟨_, state', s', locals', ends, later, good, rfl, below, rfl⟩ | meets
    · cases leaves with
      | here none =>
        cases List.length_eq_zero_iff.mp none
        exact .inl ⟨state', s', locals', _, [], .cons (.count give1.ends enough ends) .nil, .cons .nothing .nil, later1.trans later, good.fewer grows, h.higher (Nat.le_of_lt less)⟩
      | outer no => simp at no
    · exact (((meets.earlier grows).arm (result := none) (kept_values run values_nil) leaves h grows).earlier asked.grows |>.higher (Nat.le_of_lt less)).from later1 (fun give => .cons (.count give1.ends enough give.ends) .nil)
        (fun stop => (Language.Forms.Ends.count give1.ends enough stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl
  | leave found inside is =>
    intro pins d state s locals stack rest final outcome _ ready good h
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact .inr (.inl ⟨state, s, locals, _, Language.Forms.Ends.leave.stops (by simp), .same ready, rfl, .left found is (good.fewer inside.grows)⟩)
  | again found inside is =>
    intro pins d state s locals stack rest final outcome _ ready good h
    obtain ⟨rfl, rfl⟩ := ends_branch h
    exact .inr (.inl ⟨state, s, locals, _, Language.Forms.Ends.again.stops (by simp), .same ready, rfl, .next found is (good.fewer inside.grows)⟩)
  | give _ fits ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).returning fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨rfl, rfl⟩ := ends_returned h
    refine .inr (.inl ⟨_, s1, locals1, _, (Language.Forms.Ends.give give1.ends).stops (by simp), later1, rfl, ?_⟩)
    rcases fits with fits | rfl
    · rw [pushed_append]; simpa using .given (value.fitted fits) good1.objects
    · cases value
  | by_tag known tells fits =>
    intro pins d state s locals stack rest final outcome _ ready good h
    obtain ⟨value, v, read, there, stands⟩ := good.holds _ _ _ known
    obtain ⟨s1, t, w, quiet, picked, text, rfl, rfl⟩ := tells_ends carries.serves tells ready there stands h
    refine .inr (.inl ⟨_, s1, locals, _, (Language.Forms.Ends.give (.fits (.name (show state.locals.lookup _ = _ from read)) picked .text)).stops (by simp), quiet.later, rfl, ?_⟩)
    rw [show w :: stack = [w] ++ stack from rfl, pushed_append]
    exact .given ((Stands.text text).fitted fits) (good.quiet quiet).objects
  | handed _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    refine (ih low ready good h).returning fun _ stand1 _ _ _ => ?_
    cases stand1 with | cons value _ => cases value
  | dropped _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (fun stop => stop) fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    exact .inl ⟨_, _, _, _, [], give1, .cons .nothing .nil, later1, good1, drops value h⟩
  | dead _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    exact (ih low ready good h).never
  | @row _ _ _ _ _ _ row _ _ _ _ _ first known l_unused r_unused o_unused sizes apart among ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    rcases row_much known one two _ with much | ⟨a, b, u, v, rfl, rfl, rfl, rfl, one, two⟩
    · exact .unsaid give1 (operate_much carries.machine much)
    have places := good1.size_is.symm ▸ sizes
    by_cases stops : row.divides = true ∧ b = 0
    · obtain ⟨divides, rfl⟩ := stops
      obtain ⟨rfl, rfl⟩ := row_traps _ divides later1.1 two places apart.1 h
      rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
      · exact .unsaid give1 much
      obtain ⟨why, means⟩ : ∃ why, ∀ state : State, state.operate _ [.int a, .int 0] = (state, .stopped why) := row_stops known divides
      exact .inr (.inl ⟨_, _, _, _, (Language.Forms.Ends.prim give1 (same.trans (means _)) (by simp)).stops (by simp), later1, rfl, .falls .stopped (((good1.scratch r_unused).scratch l_unused).fewer first.grows)⟩)
    have some_divisor := fun divides zero => stops ⟨divides, zero⟩
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨s2, value, fast, later2, right, h⟩ := row_runs _ (carries.slow known among some_divisor fits) (by omega) (row_asked known some_divisor (said_on_machine carries.machine fits)) later1.1 one two places apart h
    exact .inl ⟨_, s2, _, _, [value], .cons (.prim give1 (same.trans (row_operates known some_divisor _)) (by simp)) .nil, (row_means right).all, later1.trans later2.later,
      (good1.scratches l_unused r_unused o_unused).quiet later2, h⟩
  | bare first known none_fails ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | small one few =>
    cases two with | small two few' =>
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    rcases bare_ends known none_fails later1.1 one few two few' h with ⟨gives, value, means, stands, h⟩ | ⟨divides, rfl, rfl, rfl⟩
    · exact .inl ⟨_, _, _, _, [value], .cons (.prim give1 (same.trans (means _)) (by simp)) .nil, stands.all, later1, good1, h⟩
    · obtain ⟨why, means⟩ := row_stops known divides
      exact .inr (.inl ⟨_, _, _, _, (Language.Forms.Ends.prim give1 (same.trans (means _)) (by simp)).stops (by simp), later1, rfl, .falls .stopped (good1.fewer first.grows)⟩)
  | worded _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    obtain ⟨u, rfl, is_a⟩ := one.is_word
    obtain ⟨v, rfl, is_b⟩ := two.is_word
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨value, means, said⟩ := worded_said known (said_on_machine carries.machine fits)
    obtain ⟨w, right, runs⟩ := worded_runs known said later1.1 is_a is_b
    exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, (Stands.of_word right).all, later1, good1, straight_ends (code := [_]) (runs _ _ _) h⟩
  | small _ unused inside ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    have there := good1.size_is.symm ▸ inside
    rcases one.whole with ⟨n, word, rfl, rfl, holds⟩ | ⟨n, rfl⟩
    · exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, StandAll.cons .truth .nil, later1, good1.scratch unused,
        straight_ends (code := .LOCAL_SET _ :: (result_test _ ++ [.TESTOP (.inn .I32) .EQZ])) ((straight_small there).trans (by rw [heap.small_iff later1.1 holds]; rfl)) h⟩
    · cases one with | bare is large =>
      exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, StandAll.cons .truth .nil, later1, good1.scratch unused,
        straight_ends (code := .LOCAL_SET _ :: (result_test _ ++ [.TESTOP (.inn .I32) .EQZ])) ((straight_small there).trans (by rw [decide_eq_false (is ▸ large)]; rfl)) h⟩
  | reread named _ ih =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    cases one with
    | int one => exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans (by rcases named with rfl | rfl <;> rfl)) (by simp)) .nil, (Stands.int one).all, later1, good1, straight_ends (code := [.NOP]) rfl h⟩
    | bare is large => exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans (by rcases named with rfl | rfl <;> rfl)) (by simp)) .nil, (Stands.bare is large).all, later1, good1, straight_ends (code := [.NOP]) rfl h⟩
  | taken _ plain known a_unused o_unused inside ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨word, rfl, is⟩ := (plain ▸ one.fitted (Ty.fits_plain _)).is_word
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at known
    obtain ⟨n, rfl, small, means⟩ := taken_int is (known.imp And.left And.left) (said_on_machine carries.machine fits)
    have size_is := good1.size_is
    exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, .cons one .nil, later1, (good1.scratch a_unused).scratch o_unused,
      taken_ends (known.symm.imp And.right And.right) (by rw [heap.small_word later1.1 is small]; exact small) (size_is ▸ inside.1) (size_is ▸ inside.2) h⟩
  | halved _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨word, rfl, is⟩ := one.is_word
    obtain ⟨n, rfl, _, _, means⟩ := halved_int is (.inl rfl) (said_on_machine carries.machine fits)
    exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, .cons (.narrow is) .nil, later1, good1,
      looks_ends (code := [narrow]) (locals' := locals1) (stack' := number (.I32 word.toUInt32) :: stack) (by simp [looks, narrows, kind64, narrow_cut]) h⟩
  | whole _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    cases one with | @narrow word _ is =>
    obtain ⟨n, rfl, least, most, means⟩ := halved_int is (.inr rfl) (said_on_machine carries.machine fits)
    have whole : word.toBitVec.toInt = n := heap.small_word later1.1 is (by unfold Small; omega)
    have number_is : (word.toUInt32.toNat : Int) = n := by
      have few := word.toNat_lt
      have cut : word.toUInt32.toNat = word.toNat % 2 ^ 32 := by simp
      rw [BitVec.toInt_eq_toNat_cond] at whole
      have same_nat : word.toBitVec.toNat = word.toNat := rfl
      rw [cut]; split at whole <;> omega
    have stands := widened later1.1 word.toUInt32
    rw [number_is] at stands
    exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, .cons stands .nil, later1, good1,
      looks_ends (code := [widen]) (locals' := locals1) (stack' := number (.I64 word.toUInt32.toUInt64) :: stack) (by simp [looks, widens, kind32, wide_word]) h⟩
  | signed _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    cases one with | @narrow word _ is =>
    obtain ⟨n, rfl, least, most, means⟩ := signed_half is (said_on_machine carries.machine fits)
    exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, .cons (widened_signed later1.1 is least most) .nil, later1, good1,
      looks_ends (code := [widen_signed]) (locals' := locals1) (stack' := number (.I64 (signed_wide word.toUInt32)) :: stack) (by simp [looks, widens_signed, kind32, wide_word]) h⟩
  | equal apart _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    rcases equal_much apart one two _ with much | ⟨a, b, u, v, rfl, rfl, rfl, rfl, one, two⟩
    · exact .unsaid give1 (operate_much carries.machine much)
    have h := straight_ends (stack' := number (.I32 (boolToU32 (apart ^^ (u == v)))) :: stack) (locals' := locals1) (code := [.RELOP (.inn .I64) (.int (if apart then .NE else .EQ))]) (by cases apart <;> simp [straight] <;> rfl) h
    have equals : (u == v) = decide (a = b) := by rw [Bool.eq_iff_iff]; simpa using heap.one_word later1.1 one two
    rw [equals] at h
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    have means (state : State) : state.operate (if apart then "i64.ne" else "i64.eq") [.int a, .int b] = (state, .value (.truth (apart ^^ decide (a = b)))) := by
      cases apart <;> simp [State.operate, Language.Forms.outside, Language.Forms.operation]
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (means _)) (by simp)) .nil, .cons .truth .nil, later1, good1, h⟩
  | free known none =>
    intro pins d state s locals stack rest final outcome _ ready good h
    rw [carries.serves.closures] at known
    have h := null_ends h
    exact .inl ⟨state, s, locals, _, [.ref .REF_NULL_ADDR], .cons (.function (values := []) rfl) .nil, (Stands.free known none).all, .same ready, good, by rw [List.singleton_append, pushed_cons]; exact h⟩
  | hollow known none empty =>
    intro pins d state s locals stack rest final outcome _ ready good h
    simp only [Module.hollow, List.any_eq_true, Bool.and_eq_true] at empty
    obtain ⟨_, _, _, empty⟩ := empty
    split at empty <;> try cases empty
    next like =>
    obtain ⟨kept, nothing⟩ := of_decide_eq_true empty
    rw [carries.serves.closures] at known like
    obtain ⟨s1, address, type, typed, quiet, there, h⟩ := closed_ends (vs := []) (stack := stack) (carries.serves.keeps _ _ _ like kept) (Heap.kept_frozen like kept) ready (by simp [nothing]) h
    exact .inl ⟨state, s1, locals, _, [_], .cons (.function (values := []) rfl) .nil, (Stands.free known none).all, quiet.later, good.quiet quiet, h⟩
  | @inner key made inner _ _ _ _ known kept gathers =>
    intro pins d state s locals stack rest final outcome _ ready good h
    rw [carries.serves.closures] at known
    obtain ⟨values, vs, reads, count, size, runs, stand⟩ := gathered_ends good gathers
    rw [List.append_assoc] at h
    have h := straight_ends (runs _) h
    obtain ⟨s1, address, type, typed, quiet, there, h⟩ := closed_ends (carries.serves.keeps _ _ _ known kept) (Heap.kept_frozen known kept) ready (by simp [size]) h
    refine .inl ⟨state, s1, locals, _, [_], .cons (.function reads) .nil, (Stands.inner (held := (made.captured.map (·.1)).zip values) (vs := vs) known kept typed (by simpa using there)
      (List.map_fst_zip (by simp [count])) size fun i name type entry v a b c => ?_).all, quiet.later, good.quiet quiet, h⟩
    obtain ⟨_, _, _, is, rfl⟩ := List.getElem?_zip_eq_some.mp b |> fun ⟨x, y⟩ => (⟨entry.1, entry.2, x, y, rfl⟩ : ∃ a b, _ ∧ values[i]? = some b ∧ entry = (a, b))
    exact (stand i name type _ v a is c).later quiet.later
  | @closure _ _ _ _ _ _ made far slot _ place start _ _ known placed closing base ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [carries.serves.closures] at known; rw [carries.serves.closing] at closing
    rw [List.append_assoc, List.append_assoc] at h
    refine (ih low ready good (table_place_ends carries.serves base ready h)).then id fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨held, v, rfl, rfl⟩ := value.is_inner
    obtain ⟨s2, address, type, typed, quiet, there, h⟩ := closed_ends (vs := [v, number (.I32 (heap.base + UInt32.ofNat (far + slot)))]) (stack := stack) (carries.serves.closed _ closing) (Heap.closing_frozen closing) later1.1 rfl h
    exact .inl ⟨state1, s2, locals1, _, [_], give1, (Stands.closure known placed closing typed (by simpa using there) (value.later quiet.later)).all, later1.trans quiet.later, good1.quiet quiet, h⟩
  | @apply labels _ function word code between kind struct place depth arguments rest_code after _ first known closing unused inside fresh compiled ih one =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (fun stop => .apply (.here stop)) fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single nofun
    obtain ⟨key, made, slot, held, address, type, beside, rfl, rfl, is_made, placed, there, keeps⟩ := value.of_function
    have h := straight_ends (code := [.LOCAL_SET place, .LOCAL_GET place]) (stack' := .ref (.REF_STRUCT_ADDR address) :: stack) (locals' := locals1.set! place.toNat (some (.ref (.REF_STRUCT_ADDR address))))
      (by rw [straight_set (by rw [good1.size_is]; exact inside), straight_get (at_same (by rw [good1.size_is]; exact inside))]; rfl) (by simpa using h)
    have h := get_ends (v := beside) there (by simp) h
    rcases one low later1.1 (good1.asking (depth := depth) unused inside value) h with ⟨state2, s2, locals2, values, vs, give2, stand2, later2, good2, h⟩ | leaves
    · obtain ⟨_, _, waits, at_place, stands⟩ := good2.holds (.asked depth) place (.function word) (compiled.grows (by simp))
      simp only [Pins.known, Pins.asking, ite_true, Option.some.injEq] at waits; subst waits
      obtain ⟨_, made', slot, _, address2, _, _, same, rfl, is_made', placed, there2, _⟩ := stands.of_function
      cases same
      cases is_made.symm.trans is_made'
      have h := straight_ends (code := [.LOCAL_GET place]) (stack' := .ref (.REF_STRUCT_ADDR address2) :: (vs ++ beside :: stack)) (locals' := locals2) (by rw [straight_get at_place]; rfl) (by simpa using h)
      have h := get_ends there2 (at_ := 0) (v := number (.I32 (heap.base + UInt32.ofNat slot))) (by simp) h
      obtain ⟨_, x, address3, callee, _, _, _, is_kind, in_table, at_address, found, _, in_module, valid, _⟩ := carries.applied _ _ _ _ (carries.serves.closures ▸ is_made) placed
      cases known.symm.trans is_kind
      have h := indirect_ends carries.serves in_table at_address found in_module valid later2.1 h
      rw [show vs ++ beside :: stack = (vs ++ [beside]) ++ stack by simp, pushed_append] at h
      have good3 {state3 : State} {s3 : Memory} (later3 : heap.Later s2 s3) (held3 : Held heap state3.objects state3.globals state3.world s3) : Good heap pins size between { state3 with locals := state2.locals } s3 locals2 :=
        have good3 := good2.asked (fun found => compiled.grows (lookup_grows (.inl fresh) found)) fresh
        ⟨good3.size_is, held3, good3.holds_later later3⟩
      obtain ⟨body, defined, fits, state3, s3, ending, ends, said | ⟨later3, held3, ⟨value, vs3, is, stands, h⟩ | ⟨rfl, fell⟩⟩⟩ :=
        applies _ low (carries.serves.closures ▸ is_made) placed known in_table at_address later2.1 good2.objects (keeps.later later2) stand2 h
      · have called := Language.Forms.Ends.apply (.cons give1.ends give2) defined fits ends (by simp [said])
        exact .inr (.inr (.inr ⟨_, .inl ⟨_, (said ▸ called).stops (by simp), rfl, .unsaid rfl⟩⟩))
      · rw [← pushed_append] at h
        have called := Language.Forms.Ends.apply (.cons give1.ends give2) defined fits ends (by simp [is])
        rw [is] at called
        exact .inl ⟨_, s3, locals2, _, vs3, .cons called .nil, stands.all, (later1.trans later2).trans later3, good3 later3 held3, h⟩
      · have called := Language.Forms.Ends.apply (.cons give1.ends give2) defined fits ends fell.comes.ends
        exact .inr (.inl ⟨_, s3, locals2, _, called.stops fell.no_value, (later1.trans later2).trans later3, rfl, .falls fell ((good3 later3 held3).fewer first.grows)⟩)
    · refine .inr ((leaves.anywhere (pins := pins) (labels := labels) fun good => (good.asked (lookup_grows (.inl fresh)) fresh).fewer first.grows).imp ?_ fun hands => hands.from later1 fun answer => answer.of (fun stop => .apply (.later give1 stop)) nofun)
      exact fun ⟨state2, s2, locals2, ending, stop, later2, more⟩ => ⟨state2, s2, locals2, ending, .apply (.later give1 stop), later1.trans later2, more⟩
  | absent =>
    intro pins d state s locals stack rest final outcome _ ready good h
    have h := null_ends h
    exact .inl ⟨state, s, locals, _, [_], .cons .nothing .nil, Stands.absent.all, .same ready, good, by rw [List.singleton_append, pushed_cons]; exact h⟩
  | boxed _ known plain ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [carries.serves.boxes] at known
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single (by rcases plain with rfl | rfl <;> nofun)
    obtain ⟨s2, address, type, typed, quiet, there, h⟩ := closed_ends (vs := [v]) (stack := stack) (carries.serves.boxed _ _ known) (Heap.box_frozen known) later1.1 rfl h
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, (Stands.boxed known typed (by simpa using there) plain (value.later quiet.later)).all, later1.trans quiet.later, good1.quiet quiet, h⟩
  | alike _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    exact (ih low ready good h).then .prim fun give1 stand1 _ _ _ => by
      cases stand1 with | cons one more =>
      cases more with | cons two none =>
      cases none
      cases one
      cases two
      exact .unsaid give1 (operate_much carries.machine rfl)
  | itself _ object object' ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    obtain ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨place, address, _, rfl, rfl, there⟩⟩ := one.identified object <;>
      obtain ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨place', address', _, rfl, rfl, there'⟩⟩ := two.identified object'
    iterate 3 · exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, .cons .truth .nil, later1, good1, identity_ends (by simp) h⟩
    · refine .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, .cons .truth .nil, later1, good1, identity_ends (decide_eq_true_iff.trans ⟨fun is => ?_, fun is => ?_⟩) h⟩
      · subst is; rw [there] at there'; cases there'; rfl
      · cases is; exact one_place later1.1 there there'
  | missing _ held ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    rcases held with ⟨_, rfl⟩ | rfl
    rotate_left
    · cases value with
      | any_none => exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, absent_ends h⟩
      | any_int inner => cases inner with
        | present refers => cases refers
        | boxed => exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, present_ends h⟩
      | any_there _ there => exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (null_there there)) (by simp)) .nil, Stands.truth.all, later1, good1, present_ends h⟩
    cases value with
    | absent => exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, absent_ends h⟩
    | present refers inner =>
      obtain ⟨_, is⟩ := inner.reference refers
      cases is
      exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (null_there (inner.there (Ty.refers_sure refers)))) (by simp)) .nil, Stands.truth.all, later1, good1, present_ends h⟩
    | boxed _ _ _ plain inner =>
      have h := present_ends h
      rcases plain with rfl | rfl <;> cases inner <;>
        exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, h⟩
  | opened first known plain ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    cases value with
    | absent =>
      obtain ⟨rfl, rfl⟩ := missing_traps h
      exact .inr (.inl ⟨_, _, _, _, (Language.Forms.Ends.prim (outcome := .stopped "a value that is missing") give1 (same.trans rfl) (by simp)).stops (by simp), later1, rfl, .falls .stopped (good1.fewer first.grows)⟩)
    | present refers => rcases plain with rfl | rfl <;> cases refers
    | boxed _ _ there plain inner =>
      have h := get_ends there rfl (there_ends h)
      exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (optional_there (inner.there (by rcases plain with rfl | rfl <;> rfl)))) (by simp)) .nil, inner.all, later1, good1, h⟩
  | found first refers ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    cases value with
    | absent =>
      obtain ⟨rfl, rfl⟩ := missing_traps h
      exact .inr (.inl ⟨_, _, _, _, (Language.Forms.Ends.prim (outcome := .stopped "a value that is missing") give1 (same.trans rfl) (by simp)).stops (by simp), later1, rfl, .falls .stopped (good1.fewer first.grows)⟩)
    | boxed _ _ _ plain => rcases plain with rfl | rfl <;> cases refers
    | present _ inner =>
      obtain ⟨_, is⟩ := inner.reference refers
      cases is
      exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (optional_there (inner.there (Ty.refers_sure refers)))) (by simp)) .nil, inner.all, later1, good1, there_ends h⟩
  | there _ some_value sure ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single some_value
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (optional_there (value.there sure))) (by simp)) .nil, value.all, later1, good1, h⟩
  | same _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | text one =>
    cases two with | text two =>
    obtain ⟨address, at_address, equates⟩ := carries.serves.equal _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, later2, h⟩ := equates (by omega) later1.1 one two h
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 same (by simp)) .nil, .cons .truth .nil, later1.trans later2.later, good1.quiet later2, by
      rw [List.singleton_append, pushed_cons]; exact h⟩
  | silent quiet =>
    intro pins d state s locals stack rest final outcome low ready good h
    obtain ⟨_, ends⟩ := Language.Forms.silent_ends carries.machine carries.defined _ quiet fun key held => by
      obtain ⟨⟨place, type⟩, there⟩ := Option.isSome_iff_exists.mp held
      obtain ⟨value, _, is, _⟩ := good.holds _ _ _ there
      exact ⟨value, is⟩
    exact .inr (.inr (.inr ⟨_, .inl ⟨_, ends.stops (by simp), rfl, .unsaid rfl⟩⟩))
  | fell front _ never asks ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc, List.append_assoc] at h
    obtain ⟨_, h⟩ : ∃ under, Within d (s, ⟨locals, m⟩) (pushed under) _ final outcome := by
      cases front with
      | none => exact ⟨_, h⟩
      | some tag => exact ⟨_, straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 tag)]) rfl h⟩
    exact (ih low ready good h).then (fun stop => (asks ▸ stop.before _ : Stops _ _ _ _ _).operands) fun _ stand _ _ _ => absurd never (by simp [stand.some_value])
  | foreign _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    exact (ih low ready good h).then (fun stop => ((stop.later (.cons .text .nil)).later (.cons .text .nil)).prim) fun give1 _ _ _ _ =>
      .unsaid (.cons .text (.cons .text give1)) (operate_much carries.machine (unmeant_much (by decide) _ _))
  | named _ known some_word other ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    exact (ih low ready good h).then .named fun give1 _ _ _ _ => .unsaid (gives_named give1 _) (operate_much carries.machine (naming_much known some_word other _ _))
  | whether_int _ held known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [carries.serves.boxes] at known
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (.named (words := ["int"])) fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    have give2 := gives_named give1 ["int"]
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give2 much
    rcases value.maybe_int held with value | none
    rotate_left
    · exact .unsaid give2 (operate_much carries.machine (no_int_much none).1)
    cases value with
    | absent => exact .unsaid give2 (operate_much carries.machine rfl)
    | present refers => cases refers
    | boxed there_box typed there _ inner =>
      cases inner with
      | int =>
        obtain ⟨type, _, found, in_module, valid, _⟩ := carries.serves.boxed _ _ known
        cases there_box.symm.trans known
        cases found.symm.trans typed
        exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give2 (same.trans rfl) (by simp)) .nil, Stands.truth.all, later1, good1, test_ends in_module valid there h⟩
      | bare => exact .unsaid give2 (operate_much carries.machine rfl)
  | held_int _ held known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [carries.serves.boxes] at known
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (.named (words := ["int"])) fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    have give2 := gives_named give1 ["int"]
    cases stand1 with | cons value none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give2 much
    rcases value.maybe_int held with value | none
    rotate_left
    · exact .unsaid give2 (operate_much carries.machine (no_int_much none).2)
    cases value with
    | absent => exact .unsaid give2 (operate_much carries.machine rfl)
    | present refers => cases refers
    | boxed there_box typed there _ inner =>
      cases inner with
      | int holds =>
        obtain ⟨type, _, found, in_module, valid, _⟩ := carries.serves.boxed _ _ known
        cases there_box.symm.trans known
        cases found.symm.trans typed
        exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give2 (same.trans rfl) (by simp)) .nil, (Stands.int holds).all, later1, good1, get_ends there rfl (cast_ends in_module valid there h)⟩
      | bare => exact .unsaid give2 (operate_much carries.machine rfl)
  | unmeant _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    exact (ih low ready good h).then .prim fun give1 _ _ _ _ => .unsaid give1 (operate_much carries.machine (unmeant_much known _ _))
  | joined _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases one with | text one =>
    cases two with | text two =>
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    have few := Nat.not_le.mp (of_decide_eq_false (said_on_machine carries.machine fits))
    obtain ⟨address, at_address, joins⟩ := carries.serves.join _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, v, later2, is, h⟩ := joins few later1.1 one two h
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 same (by simp)) .nil, .cons (.text is) .nil, later1.trans later2.later, good1.quiet later2, by
      rw [List.singleton_append, pushed_cons]; exact h⟩
  | told _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨n, word, rfl, rfl, holds, low_n, means⟩ := one.to_tell (said_on_machine carries.machine fits)
    obtain ⟨address, _, _, _, at_address, _, _, _, does⟩ := carries.serves.tells _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    obtain ⟨s2, v, quiet, is, h⟩ := does low_n later1.1 holds h
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, .cons (.text is) .nil, later1.trans quiet.later, good1.quiet quiet, by
      rw [List.singleton_append, pushed_cons]; exact h⟩
  | hand_told _ known fits_text free ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons one none =>
    cases none
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨n, word, rfl, rfl, holds, low_n, means⟩ := one.to_tell (said_on_machine carries.machine fits)
    have tells := carries.serves.tells _ known
    obtain ⟨address, _, _, _, at_address, _⟩ := id tells
    obtain ⟨rfl, kind, rfl⟩ := return_call_ends at_address h
    exact .inr (.inr (.inl (.inr ⟨free, fits_text, state1, s1, _, address, word, n, kind, pushed stack, rfl, at_address, tells, low_n, holds, good1.objects, later1, by rw [pushed_append]; rfl,
      .inr ⟨rfl, _, rfl, .cons (.prim give1 (same.trans means) (by simp)) .nil⟩⟩)))
  | numbering _ all ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .fits fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single nofun
    obtain ⟨word, made, type, address, parts, vs, rfl, rfl, known, is_enum, _, there, count, _, _⟩ := value.of_case
    obtain ⟨n, few, picked, tag⟩ := numbers_picked all (carries.serves.cases ▸ known) is_enum count
    have h := looks_ends (code := number_code _ _) (locals' := locals1) (stack' := int64 (UInt32.ofNat n).toUInt64 :: stack) (by
      have less : made.tag - _ = UInt32.ofNat n := tag
      simp [number_code, looks, straight, there, less32, less, widens, kind32, wide_word]) h
    have stands := widened later1.1 (UInt32.ofNat n)
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few] at stands
    exact .inl ⟨_, _, _, _, [_], .cons (.fits give1.ends picked .number) .nil, .cons stands .nil, later1, good1, h⟩
  | narrowed _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (fun stop => stop) fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨word, rfl, is⟩ := value.is_word
    exact .inl ⟨_, _, _, _, [_], give1, .cons (.narrow is) .nil, later1, good1, looks_ends (code := [narrow]) (locals' := locals1) (stack' := number (.I32 word.toUInt32) :: stack) (by simp [looks, narrows, kind64, narrow_cut]) h⟩
  | crossed first known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 values _} give1 stand1 later1 good1 h => ?_
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    rcases crosses (state := state1) carries.serves.toFinds later1.1 good1.objects.outside known stand1 h with much | ⟨world', s2, calm, outside, ⟨value, vs2, is, stands, h⟩ | ⟨⟨why, is⟩, rfl, rfl⟩⟩
    · rw [said_on_machine carries.machine fits] at much; cases much
    · exact .inl ⟨_, s2, locals1, _, vs2, .cons (.prim (outcome := .value value) give1 (same.trans is) (by simp)) .nil, stands.all, later1.trans calm.later,
        ⟨good1.size_is, good1.objects.calm calm outside, good1.holds_later calm.later⟩, h⟩
    · exact .inr (.inl ⟨_, s2, locals1, _, (Language.Forms.Ends.prim (outcome := .stopped why) give1 (same.trans is) (by simp)).stops (by simp), later1.trans calm.later, rfl, .falls .stopped (Good.fewer ⟨good1.size_is, good1.objects.calm calm outside, good1.holds_later calm.later⟩ first.grows)⟩)
  | helped first known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 values _} give1 stand1 later1 good1 h => ?_
    obtain ⟨address, at_address, operates⟩ := carries.helpers _ _ _ known
    rw [pushed_append] at h
    obtain ⟨_, h⟩ := call_reference at_address h
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    have good2 {word : String} {s2 : Memory} (later2 : heap.Later s1 s2) (held2 : Held heap (state1.operate word values).1.objects (state1.operate word values).1.globals (state1.operate word values).1.world s2) : Good heap pins size _ (state1.operate word values).1 s2 locals1 := ⟨good1.size_is, held2, fun name place type known =>
      have ⟨value, v, read, more⟩ := good1.holds_later later2 name place type known
      ⟨value, v, by cases name with | own => simpa only [Pins.known, Language.Forms.State.operate_keeps] using read | asked => exact read, more⟩⟩
    rcases operates (state := state1) later1.1 good1.objects stand1 h with much | ⟨s2, later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, t, exception, is, raised, rfl⟩⟩
    · rw [said_on_machine carries.machine fits] at much; cases much
    · rw [← pushed_append] at h
      exact .inl ⟨_, s2, locals1, _, vs2, .cons (.prim (outcome := .value value) give1 (same.trans (Prod.ext rfl is)) (by simp)) .nil, stands.all, later1.trans later2, good2 later2 held2, h⟩
    · exact .inr (.inl ⟨_, s2, locals1, _, (Language.Forms.Ends.prim (outcome := .raised (.text t)) give1 (same.trans (Prod.ext rfl is)) (by simp)).stops (by simp), later1.trans later2, rfl, .falls (.raised raised) (Good.fewer (good2 later2 held2) first.grows)⟩)
  | counted _ lists ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single (by rintro rfl; cases lists)
    obtain ⟨_, value⟩ := value.of_list lists
    obtain ⟨place, address, type, span, kept, items, rfl, rfl, there, object, at_struct, _, _, _, _, count, _⟩ := good1.objects.list_ value
    have wide : span.count.toUInt64.toBitVec.toInt = (items.length : Int) := by
      rw [← count]; have := span.count.toNat_lt
      show (BitVec.toInt _) = _
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp
    have h := looks_ends (s := s1.tostore) (locals := locals1) (locals' := locals1) (stack' := int64 span.count.toUInt64 :: stack) (by
      simp [looks, at_struct, Span.fields, widens, kind32, wide_word]) h
    have few : Small (span.count.toUInt64.toBitVec.toInt) := by rw [wide, ← count]; have := span.count.toNat_lt; unfold Small; omega
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (by simp only [State.operate, State.items, object])) (by simp)) .nil, (Stands.small ((heap.small later1.1 few).mpr wide) (by have := span.count.toNat_lt; omega)).all, later1, good1, h⟩
  | letters _ spelled ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    cases value with | text is =>
    rw [carries.serves.spelling] at spelled
    obtain ⟨address, type, array, start, size, more, held, rfl, at_struct, _, size_is, bound, _, _⟩ := heap.text_there spelled later1.1 is
    have wide : size.toUInt64.toBitVec.toInt = (size.toNat : Int) := by
      have := size.toNat_lt
      show (BitVec.toInt _) = _
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp
    have h := looks_ends (s := s1.tostore) (locals := locals1) (locals' := locals1) (stack' := int64 size.toUInt64 :: stack) (by simp [looks, at_struct, text_fields, widens, kind32, wide_word]) h
    have few : Small (size.toUInt64.toBitVec.toInt) := by rw [wide]; have := size.toNat_lt; unfold Small; omega
    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩
    · exact .unsaid give1 much
    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans rfl) (by simp)) .nil, (Stands.small ((heap.small later1.1 few).mpr (wide.trans (by rw [size_is]))) (by have := size.toNat_lt; omega)).all, later1, good1, h⟩
  | @letter _ _ _ _ _ made t i _ _ spelled t_unused i_unused sizes apart ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value more =>
    cases more with | cons place none =>
    cases none
    cases value with | text is =>
    rcases place.whole with ⟨at_, word, rfl, rfl, holds⟩ | ⟨_, rfl⟩; rotate_left
    · exact .unsaid give1 (operate_much carries.machine rfl)
    rename_i text
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    have inside := byte_inside (said_on_machine carries.machine fits)
    rw [carries.serves.spelling] at spelled
    obtain ⟨address, type, array, start, size, more, held, rfl, at_struct, _, size_is, bound, at_array, bytes⟩ := heap.text_there spelled later1.1 is
    have places := good1.size_is.symm ▸ sizes
    have length : text.toUTF8.toList.length = text.toUTF8.size := by rw [_root_.Wasm.ByteArray.toList_eq_data_toList]; rfl
    obtain ⟨b, at_byte⟩ : ∃ b, text.toUTF8.toList[at_.toNat]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have few := size.toNat_lt
    obtain ⟨within, is_word⟩ := place_word (count := size.toNat) later1.1 holds (Nat.le_of_lt few)
    have word_is := is_word (within.mpr (by omega))
    have cut : word.toUInt32.toNat = at_.toNat := by
      have := within.mpr (by omega)
      rw [UInt64.toNat_toUInt32, word_is]; omega
    have sum : (start + word.toUInt32).toNat = start.toNat + at_.toNat := by rw [UInt32.toNat_add, cut]; omega
    have h := looks_ends (s := s1.tostore) (locals := locals1) (locals' := (locals1.set! i.toNat (some (number (.I32 word.toUInt32)))).set! t.toNat (some (.ref (.REF_STRUCT_ADDR address))))
      (stack := int64 word :: .ref (.REF_STRUCT_ADDR address) :: stack) (stack' := number (.I32 (start + word.toUInt32)) :: .ref (.REF_ARRAY_ADDR array) :: stack) (code := (letter_code made t i).take 9) (rest := .ARRAY_GET (some .U) made.items :: widen :: rest) (by
        have other : t.toNat ≠ i.toNat := fun same => apart (UInt32.toNat_inj.mp same)
        simp [letter_code, looks, straight, narrows, kind64, narrow_cut, at_struct, text_fields, places.1, places.2, other, added32]) h
    have h := byte_ends at_array (b := b) (by rw [sum]; exact bytes _ _ at_byte) h
    have h := looks_ends (code := [widen]) (s := s1.tostore) (locals' := _) (stack' := int64 (UInt32.ofNat b.toNat).toUInt64 :: stack) (by simp [looks, widens, kind32, wide_word]; rfl) h
    have less := b.toNat_lt
    have wide : (UInt32.ofNat b.toNat).toUInt64.toBitVec.toInt = (b.toNat : Int) := by
      show (BitVec.toInt _) = _
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp
    have few : Small ((UInt32.ofNat b.toNat).toUInt64.toBitVec.toInt) := by rw [wide]; unfold Small; omega
    exact .inl ⟨_, s1, _, _, [_], .cons (.prim give1 (same.trans (byte_said inside.1 at_byte)) (by simp)) .nil,
      (Stands.small ((heap.small later1.1 few).mpr wide) (by omega)).all, later1, (good1.scratch i_unused).scratch t_unused, h⟩
  | @view _ _ _ _ _ made t i j _ _ spelled t_unused i_unused j_unused sizes apart ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value more =>
    cases more with | cons one more =>
    cases more with | cons two none =>
    cases none
    cases value with | text is =>
    cases one with | @narrow start _ one_is =>
    cases two with | @narrow stop _ two_is =>
    rename_i start_value stop_value _ text
    cases start_value with
    | int start_at => ?_
    | bare => exact .unsaid give1 (operate_much carries.machine rfl)
    | _ => exact one_is.elim
    cases stop_value with
    | int stop_at => ?_
    | bare => exact .unsaid give1 (operate_much carries.machine rfl)
    | _ => exact two_is.elim
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨part, cut, means⟩ := view_inside (said_on_machine carries.machine fits)
    obtain ⟨front, back, cut, start_is, stop_is⟩ := Language.Forms.viewed_is cut
    rw [carries.serves.spelling] at spelled
    obtain ⟨address, type, array, first, size, shares, held, rfl, at_struct, typed, size_is, bound, at_array, bytes⟩ := heap.text_there spelled later1.1 is
    have places := good1.size_is.symm ▸ sizes
    have total : text.toUTF8.size = front.toUTF8.size + part.toUTF8.size + back.toUTF8.size := by subst cut; simp [String.toUTF8, String.toByteArray_append, ByteArray.size_append]
    have few := size.toNat_lt
    have half {word : u64} {at_ : Int} (holds : heap.holds s1 word at_) (low : 0 ≤ at_) (high : at_ ≤ size.toNat) : (word.toUInt32.toNat : Int) = at_ := by
      obtain ⟨within, is_word⟩ := place_word (count := size.toNat + 1) later1.1 holds few
      have := within.mpr (by omega)
      rw [UInt64.toNat_toUInt32, is_word this]; omega
    have start_word := half one_is (by omega) (by omega)
    have stop_word := half two_is (by omega) (by omega)
    have counts : (stop.toUInt32 - start.toUInt32).toNat = part.toUTF8.size := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; omega
    obtain ⟨items, place, _, place_is, _, ⟨in_module, fields, expands, four, plain⟩, _⟩ := carries.serves.spelled _ spelled
    cases typed.symm.trans place_is
    have others : i.toNat ≠ j.toNat ∧ t.toNat ≠ j.toNat ∧ t.toNat ≠ i.toNat := ⟨fun same => apart.2.2 (UInt32.toNat_inj.mp same), fun same => apart.2.1 (UInt32.toNat_inj.mp same), fun same => apart.1 (UInt32.toNat_inj.mp same)⟩
    have h := looks_ends (s := s1.tostore) (locals := locals1) (locals' := ((locals1.set! j.toNat (some (number (.I32 stop.toUInt32)))).set! i.toNat (some (number (.I32 start.toUInt32)))).set! t.toNat (some (.ref (.REF_STRUCT_ADDR address))))
      (stack := number (.I32 stop.toUInt32) :: number (.I32 start.toUInt32) :: .ref (.REF_STRUCT_ADDR address) :: stack) (stack' := number (.I32 (shares + 1)) :: .ref (.REF_STRUCT_ADDR address) :: stack)
      (code := (view_code made t i j).take 8) (rest := (view_code made t i j).drop 8 ++ rest) (by
        simp [view_code, looks, straight, text_fields, at_struct, places.1, places.2.1, places.2.2, others.1, others.2.1, others.2.2, added32]) h
    have h := field_ends (x := made.place) (at_ := 3) in_module expands plain at_struct h
    have inside := (Array.getElem?_eq_some_iff.mp at_struct).1
    have h := looks_ends (locals' := _) (stack' := number (.I32 1) :: number (.I32 (stop.toUInt32 - start.toUInt32)) :: number (.I32 (first + start.toUInt32)) :: .ref (.REF_ARRAY_ADDR array) :: stack)
      (code := ((view_code made t i j).drop 9).take 10) (rest := .STRUCT_NEW made.place :: rest) (by
        simp [view_code, looks, straight, text_fields, inside, places.1, places.2.1, places.2.2, others.1, others.2.1, others.2.2, added32, taken32]; rfl) h
    have h := struct_ends (vs := [number (.I32 1), number (.I32 (stop.toUInt32 - start.toUInt32)), number (.I32 (first + start.toUInt32)), .ref (.REF_ARRAY_ADDR array)]) in_module expands plain (by simp [four]) h
    have size_kept : (s1.STRUCTS.set! address ⟨type, text_fields array first size (shares + 1)⟩).size = s1.STRUCTS.size := by simp
    have h : Within d ((s1.viewed address type array first size shares start.toUInt32 (stop.toUInt32 - start.toUInt32)).tostore, ⟨((locals1.set! j.toNat (some (number (.I32 stop.toUInt32)))).set! i.toNat (some (number (.I32 start.toUInt32)))).set! t.toNat (some (.ref (.REF_STRUCT_ADDR address))), m⟩) (pushed (.ref (.REF_STRUCT_ADDR s1.STRUCTS.size) :: stack)) rest final outcome := by
      rw [← size_kept]; exact h
    have quiet := viewed_quiet (skipped := start.toUInt32) later1.1 spelled typed is at_struct cut (by omega) counts
    exact .inl ⟨_, _, _, _, [_], .cons (.prim give1 (same.trans means) (by simp)) .nil, (Stands.text quiet.2).all, later1.trans quiet.1.later,
      (good1.scratches i_unused j_unused t_unused).quiet quiet.1, h⟩
  | @listed item made _ _ _ code _ _ n known some_item size _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    have h := straight_ends (stack := stack) (locals := locals) (code := [.CONST (.I32 n)]) (rest := code ++ [.ARRAY_NEW_FIXED made.items n, .CONST (.I32 0), .CONST (.I32 0), .STRUCT_NEW made.place] ++ rest) rfl (by simpa using h)
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .listed fun {state1 s1 locals1 values vs} give1 stand1 later1 good1 h => ?_
    rw [carries.serves.lists] at known
    obtain ⟨s2, later2, held2, there, h⟩ := listed_ends carries.serves.listed known some_item later1.1 good1.objects (size ▸ stand1) h
    exact .inl ⟨_, s2, locals1, _, [_], .cons (.listed give1) .nil, (Stands.list there).all, later1.trans later2, ⟨good1.size_is, held2, good1.holds_later later2⟩, h⟩
  | word known _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    have same := carries.operator _ _ _ known
    exact (ih low ready good h).from (.same ready) (fun give => .cons (same _ _ _ give.ends) .nil) (fun stop => (same _ _ _ stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl
  | sieved _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    have same {program state subject patterns results after ending} (goes : Language.Forms.Ends program state (.sifts subject (patterns.map .whole) results) after ending) : Language.Forms.Ends program state (.fits subject patterns results) after ending :=
      ⟨goes.1, goes.2.imp fun depth is => (Language.Forms.run_sieved depth state).trans is⟩
    exact (ih low ready good h).from (.same ready) (fun give => .cons (same give.ends) .nil) (fun stop => (same stop.ends).stops fun value same => Stops.no_value (value := value) (same ▸ stop)) rfl
  | call first known ih => exact ih.calling carries calls .call known first.grows
  | hand _ known same free ih => exact ih.handing carries .call known same free
  | apply_own first known ih => exact ih.calling carries calls .apply known first.grows
  | hand_own _ known same free ih => exact ih.handing carries .apply known same free

/-- A function starts with its arguments in its parameters' places. -/
theorem StandAll.entered {state : State} {names : List String} {types : List Ty} {declared : List local_} (stand : StandAll heap s types values vs) (some_values : ∀ type ∈ types, type ≠ .nothing) (count : size = types.length) (parameters : names.length = types.length) (few : types.length < 2 ^ 32)
    (objects : Held heap state.objects state.globals state.world s) :
    Good heap (fun _ => none) (size + declared.length) (entered 0 names types) { state with locals := names.zip values } s ((vs.reverse.map some ++ declared.map fun l => default_val l.t).toArray) := by
  refine ⟨by simp [(stand.length some_values).1, count], objects, fun name place type there => ?_⟩
  obtain ⟨name, value, v, rfl, is, more⟩ := entered_holds (from_place := 0) (locals := (vs.reverse.map some ++ declared.map fun l => default_val l.t).toArray) stand some_values parameters (by omega) (fun i v h => by
    have inside := (List.getElem?_eq_some_iff.mp h).1
    simp only [Nat.zero_add, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, h]; rfl) name place type there
  exact ⟨value, v, is, more⟩

/-- A function's body, run in the function's own frame: what it ends with is what the run around the call goes on with. `fallen`, `valued` and `called` say how
    that run goes on, as `reference_ends` gives it. -/
theorem body_meets {gives : Ty} {inner : State} {body : Form} {own : frame} {under rest : List instr} {between : _root_.Wasm.state} {inside : Outcome} (carries : Carries program functions m heap signatures) (short : height ≤ 2 ^ 62) (calls : ∀ e ≤ height, CallsMeet program heap m signatures e) (applies : ∀ e ≤ height, AppliesMeet program heap m signatures e)
    (gives_size : count = gives.size) (fits_type : gives.or_never type) (compiled : Compiled signatures size gives true [] slots [body] [type] code after) (ready : heap.ready s) (start : Good heap pins size slots inner s locals)
    (ends : Within height (s, ⟨locals, m⟩) [] code between inside) (higher : height ≤ d)
    (fallen : inside = .trap ∨ (∃ exception, inside = .thrown exception) → final = (between.1, own) ∧ outcome = inside)
    (valued : ∀ vs, vs.length = count → (inside = .values (pushed vs) ∨ ∃ below, inside = .returned (below ++ pushed vs)) → Within height (between.1, own) (under ++ pushed vs) rest final outcome)
    (called : ∀ type below vs address' callee' takes' gives', inside = .tail type (below ++ pushed vs ++ [.REF_FUNC_ADDR address']) → between.1.FUNCS[address']? = some callee' →
      expanddt callee'.TYPE = some (.FUNC takes' gives') → vs.length = takes'.length → Within height (between.1, own) (under ++ pushed vs ++ [.REF_FUNC_ADDR address']) (.CALL_REF type :: rest) final outcome) :
    Returned program heap gives inner body s own under rest d final outcome := by
  rcases compiled_meets carries short calls applies compiled (stack := []) (rest := []) (Nat.le_refl _) ready start (by simpa using ends) with
    ⟨state', s', locals', values', vs', give, stand', later, good, done⟩ | ⟨state', s', locals', ending, stop, later, rfl, left⟩ |
    (⟨_, state', s', at_final, key', signature', address', values', vs', kind, below, known', same_type, at_address', stand', held', later, same, go⟩ |
      ⟨_, fits, state', s', x, address, word, n, kind, below, at_final, at_address, tells, low_n, holds, held', later, same, said⟩) | ⟨done, said⟩
  · obtain ⟨rfl, same⟩ := ends_done done
    cases stand' with | cons value none =>
    cases none
    rcases fits_type with fits_type | rfl
    · have value := value.fitted fits_type
      exact ⟨state', s', _, give.ends, .inr ⟨later, good.objects, .inl ⟨_, _, rfl, value, (valued _ (value.size.trans gives_size.symm) (.inl (by simpa using same))).higher higher⟩⟩⟩
    · cases value
  · cases left with
    | given stands held => exact ⟨state', s', _, stop.ends, .inr ⟨later, held, .inl ⟨_, _, rfl, stands, (valued _ (stands.size.trans gives_size.symm) (.inr ⟨_, rfl⟩)).higher higher⟩⟩⟩
    | falls fell good =>
      obtain ⟨rfl, rfl⟩ := fallen fell.kind
      exact ⟨state', s', _, stop.ends, .inr ⟨later, good.objects, .inr ⟨rfl, by rw [fell.comes.called]; exact fell⟩⟩⟩
    | left no | next no => cases no
  · obtain ⟨address'', callee', takes', _, at_address'', found', type', count', some_values'⟩ := carries.signed known'
    cases at_address'.symm.trans at_address''
    have next := called _ _ _ _ _ _ _ same (by rw [at_final, heap.functions_kept later.1]; exact found') type' (by rw [(stand'.length some_values').1, count'])
    rw [show between = (between.1, between.2) from rfl, at_final] at next
    obtain ⟨body', _, defined', fits, state2, s2, ending, ends, comes⟩ := calls height (Nat.le_refl _) known' at_address' later.1 held' stand' next
    have answered (coming : Language.Forms.Comes (Language.Forms.called ending)) : ∃ done ending', (done.objects = state2.objects ∧ done.globals = state2.globals ∧ done.world = state2.world) ∧
        Language.Forms.Ends program inner body done ending' ∧ Language.Forms.called ending' = Language.Forms.called ending := by
      obtain ⟨done, objects, ⟨ending', stop, is, _⟩ | ⟨_, value, is, give⟩⟩ := go _ _ _ _ _ defined' fits ends rfl coming
      · exact ⟨done, _, objects, stop.ends, is⟩
      · exact ⟨done, _, objects, give.ends, is.symm⟩
    rcases comes with said | ⟨later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, fell⟩⟩
    · obtain ⟨done, ending', _, ends', is'⟩ := answered (said ▸ .unsaid rfl)
      exact ⟨done, s, ending', ends', .inl (is'.trans said)⟩
    · obtain ⟨done, ending', objects, ends', is'⟩ := answered (is ▸ .value)
      exact ⟨done, s2, ending', ends', .inr ⟨later.trans later2, (by rw [objects.1, objects.2.1, objects.2.2]; exact held2), .inl ⟨value, vs2, is'.trans is, stands.fitted same_type, h.higher higher⟩⟩⟩
    · obtain ⟨done, ending', objects, ends', is'⟩ := answered fell.comes
      exact ⟨done, s2, ending', ends', .inr ⟨later.trans later2, (by rw [objects.1, objects.2.1, objects.2.2]; exact held2), .inr ⟨rfl, is' ▸ fell⟩⟩⟩
  · obtain ⟨_, callee', takes', _, at_address', found', type', one', does⟩ := tells
    cases at_address.symm.trans at_address'
    have next := called _ _ [int64 word] _ _ _ _ same (by rw [at_final, heap.functions_kept later.1]; exact found') type' one'.symm
    rw [show between = (between.1, between.2) from rfl, at_final] at next
    obtain ⟨s2, u, quiet, text, next⟩ := does low_n later.1 holds next
    have answered : ∃ ending', Language.Forms.Ends program inner body state' ending' ∧ Language.Forms.called ending' = .value (.text (toString n)) := by
      rcases said with ⟨ending', stop, is, _⟩ | ⟨_, value, is, give⟩
      · exact ⟨_, stop.ends, is⟩
      · cases is; exact ⟨_, give.ends, rfl⟩
    obtain ⟨ending', ends', is'⟩ := answered
    exact ⟨state', s2, ending', ends', .inr ⟨later.trans quiet.later, held'.quiet quiet, .inl ⟨_, [u], is', (Stands.text text).fitted fits, next.higher higher⟩⟩⟩
  · rcases said with ⟨ending, stop, is, _⟩ | ⟨_, _, no, _⟩
    · exact ⟨done, s, ending, stop.ends, .inl is⟩
    · cases no

/-- A function whose last instruction is a call answers as the called one does. -/
theorem Returned.through {inner : State} {body : Form} {own own' : frame} {under rest : List instr} {between : _root_.Wasm.state} {inside : Outcome} (h : Returned program heap gives inner body s own' [] [] height between inside) (gives_size : count = gives.size) (higher : height' ≤ d)
    (fallen : inside = .trap ∨ (∃ exception, inside = .thrown exception) → final = (between.1, own) ∧ outcome = inside)
    (valued : ∀ vs, vs.length = count → (inside = .values (pushed vs) ∨ ∃ below, inside = .returned (below ++ pushed vs)) → Within height' (between.1, own) (under ++ pushed vs) rest final outcome) :
    Returned program heap gives inner body s own under rest d final outcome := by
  obtain ⟨state', s', ending, ends, said | ⟨later, held, ⟨value, vs, is, stands, h⟩ | ⟨rfl, fell⟩⟩⟩ := h
  · exact ⟨state', s', ending, ends, .inl said⟩
  · obtain ⟨rfl, same⟩ := ends_done h
    exact ⟨state', s', ending, ends, .inr ⟨later, held, .inl ⟨value, vs, is, stands, (valued _ (stands.size.trans gives_size.symm) (.inl (by simpa using same))).higher higher⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := fallen fell.kind
    exact ⟨state', s', ending, ends, .inr ⟨later, held, .inr ⟨rfl, fell⟩⟩⟩

/-- A call of a function with its own parameters answers as its body does. -/
theorem Returned.of_call {state : State} {values : List Value} {function : Language.Forms.Function} (h : Returned program heap gives { state with locals := function.parameters.zip values } (.call key (function.parameters.map .name)) s own under rest d final outcome)
    (apart : function.parameters.Nodup) (known : program.function key = some function) (count : function.parameters.length = values.length) :
    Returned program heap gives { state with locals := function.parameters.zip values } function.body s own under rest d final outcome := by
  obtain ⟨state', s', ending, ends, h⟩ := h
  obtain ⟨last, inside, inner, rfl, rfl⟩ := ends.of_call (Language.Forms.names_give apart count fun _ _ is => is) known count
  have same : Language.Forms.called (Language.Forms.called inside) = Language.Forms.called inside := by cases inside <;> rfl
  rw [same] at h
  exact ⟨last, s', inside, inner, h⟩

/-- What gives a form's value answers as the form does. -/
theorem gives_of {state : State} {body : Form} (h : Language.Forms.Ends program state (.give body) after outcome) : ∃ inside, Language.Forms.Ends program state body after inside ∧ Language.Forms.called outcome = Language.Forms.called inside := by
  obtain ⟨ended, room, h⟩ := h
  cases room with | zero => cases h; exact absurd rfl ended | succ room =>
  simp only [Language.Forms.run] at h
  cases is : Language.Forms.run program room state body with
  | mk last inside => rw [is] at h; cases inside <;> cases h <;> first | exact absurd rfl ended | exact ⟨_, ⟨(by intro no; cases no), _, is⟩, rfl⟩
/-- What gives a function's body gives what the body does. -/
theorem Returned.of_give {state : State} {body : Form} (h : Returned program heap gives state (.give body) s own under rest d final outcome) : Returned program heap gives state body s own under rest d final outcome := by
  obtain ⟨state', s', ending, ends, h⟩ := h
  obtain ⟨inside, inner, same⟩ := gives_of ends
  exact ⟨state', s', inside, inner, by rw [← same]; exact h⟩

/-- By the height of the run: a function's body is lower than its call, and so is a call its body ends in. -/
theorem calls_meet (carries : Carries program functions m heap signatures) : ∀ d ≤ 2 ^ 62, CallsMeet program heap m signatures d ∧ AppliesMeet program heap m signatures d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d lower =>
  intro short
  have calls {height : Nat} (less : height < d) : ∀ e ≤ height, CallsMeet program heap m signatures e := fun e at_most => (lower e (Nat.lt_of_le_of_lt at_most less) (by omega)).1
  have applies {height : Nat} (less : height < d) : ∀ e ≤ height, AppliesMeet program heap m signatures e := fun e at_most => (lower e (Nat.lt_of_le_of_lt at_most less) (by omega)).2
  constructor
  · intro called signature address s own under values vs type rest final outcome state known at_address ready objects stand h
    cases called with
    | named key =>
    obtain ⟨address', callee, body, place, declared, code, takes, gives', at_address', found, code_known, home, type_known, gives_size, count, some_values, defined, parameters, few, form, one, names, is_form, fits_type, compiled⟩ := carries.function _ _ known
    cases at_address.symm.trans at_address'
    obtain ⟨vs_size, values_size⟩ := stand.length some_values
    have callee_known : s.FUNCS[address]? = some callee := by rw [heap.functions_kept ready]; exact found
    obtain ⟨height, between, inside, less, ends, fallen, valued, called⟩ := reference_ends (arguments := vs.reverse) callee_known type_known code_known (by simp [vs_size, count]) h
    rw [home] at ends
    have returned := body_meets carries (by omega) (calls less) (applies less) gives_size fits_type compiled ready (stand.entered some_values (by omega) parameters (by omega) objects) ends (Nat.le_of_lt less) fallen valued called
    refine ⟨body, _, defined, ⟨by omega, rfl⟩, ?_⟩
    rcases is_form with rfl | rfl | ⟨apart, rfl⟩
    · exact returned
    · exact returned.of_give
    · exact returned.of_call apart defined (by omega)
    | keeping key =>
    obtain ⟨made, inner, is_made, kept, among⟩ := Module.signed_keeping known
    obtain ⟨taken, address', callee, body, place, declared, code, takes, gives', places, same_takes, some_values, few, at_address', found, home, type_known, count, gives_size, code_known, defined, parameters, places_size, places_few, apart, places_in, one, names2, fits_type, compiled⟩ := carries.keeping _ _ _ is_made kept _ among
    cases at_address.symm.trans at_address'
    rw [same_takes] at stand
    cases stand with | @cons _ _ _ _ values vs keeps stand =>
    obtain ⟨beside, rfl⟩ := keeps.single nofun
    obtain ⟨held, inner_address, inner_type, kept_values, rfl, rfl, inner_typed, there, names, kept_size, kept_stand⟩ := keeps.of_inner (carries.serves.closures ▸ is_made) kept
    obtain ⟨vs_size, values_size⟩ := stand.length some_values
    have callee_known : s.FUNCS[address]? = some callee := by rw [heap.functions_kept ready]; exact found
    obtain ⟨height, between, inside, less, ends, fallen, valued, called⟩ := reference_ends (arguments := (vs ++ [val.ref (.REF_STRUCT_ADDR inner_address)]).reverse) callee_known type_known code_known (by simp [vs_size, count]) h
    rw [home] at ends
    obtain ⟨locals, size, taken_out, others, ends⟩ := retrieved_ends (stack := []) (rest := code) (vs := kept_values) (i := 0) there (by omega) (by omega) (fun j v is => by simp [is]) apart
      (fun p member => ⟨fun no => by have := (places_in p member).1; simp [no] at this, by have := (places_in p member).2; simp [vs_size]; omega⟩) (by simp [At]) ends
    have start : Good heap (fun _ => none) (takes.length + declared.length) (kept_slots made.captured places ++ entered 1 body.parameters taken) { state with locals := held ++ body.parameters.zip values } s locals := by
      refine ⟨by rw [size]; simp [vs_size, count]; omega, objects, fun name place type is => ?_⟩
      obtain ⟨absent, present⟩ := kept_holds names places_size kept_size taken_out kept_stand name
      rw [List.lookup_append] at is
      cases first : (kept_slots made.captured places).lookup name with
      | some entry =>
        rw [first] at is; cases is
        obtain ⟨name, value, v, rfl, is, more⟩ := present _ _ first
        exact ⟨value, v, by simp [Pins.known, List.lookup_append, is], more⟩
      | none =>
        rw [first] at is
        obtain ⟨name, value, v, rfl, read, at_, stands⟩ := entered_holds (from_place := 1) stand some_values parameters (by omega) (fun i v h => by
          have inside := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_reverse] at inside
          have := others (UInt32.ofNat (1 + i)) v (fun member => by
            have := (places_in _ member).1
            rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega) (by
            rw [At, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            rw [List.getElem?_toArray, List.getElem?_append_left (by simp; omega)]
            simp [Nat.add_comm 1 i, -List.map_reverse, h])
          rwa [At, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this) name place type (by simpa using is)
        exact ⟨value, v, by simp [Pins.known, List.lookup_append, absent first name rfl, read], at_, stands⟩
    exact ⟨body, _, defined, ⟨rfl, by omega, rfl⟩, body_meets (d := d) carries (by omega) (calls less) (applies less) gives_size fits_type compiled ready start ends (Nat.le_of_lt less) fallen valued called⟩
  · intro key made slot word kind x address s own under held beside values vs type rest final outcome state known placed is_kind in_table at_address ready objects keeps stand h
    obtain ⟨kind', x', address', callee, place, takes, gives', is_kind', in_table', at_address', found, home, _, _, type_known, count, gives_size, some_values, few, shape⟩ := carries.applied _ _ _ _ known placed
    cases is_kind.symm.trans is_kind'
    cases in_table.symm.trans in_table'
    cases at_address.symm.trans at_address'
    obtain ⟨vs_size, values_size⟩ := stand.length some_values
    have callee_known : s.FUNCS[address]? = some callee := by rw [heap.functions_kept ready]; exact found
    have parameters (j : Nat) (v : val) (is : vs.reverse[j]? = some v) : At (((vs ++ [beside]).reverse.map some ++ ([] : List local_).map fun l => default_val l.t).toArray) (UInt32.ofNat (1 + j)) v := by
      have inside := (List.getElem?_eq_some_iff.mp is).1
      rw [List.length_reverse] at inside
      rw [At, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp [Nat.add_comm 1 j, -List.map_reverse, is]
    have passes {stack : List val} : straight (((vs ++ [beside]).reverse.map some ++ ([] : List local_).map fun l => default_val l.t).toArray) stack (passed 1 kind.takes.length) = some (((vs ++ [beside]).reverse.map some ++ ([] : List local_).map fun l => default_val l.t).toArray, vs ++ stack) := by
      have := passed_runs (stack := stack) parameters
      simpa only [List.length_reverse, vs_size, List.reverse_reverse] using this
    split at shape
    · next none =>
      obtain rfl : held = [] := by
        cases keeps with
        | free => rfl
        | inner known' kept => cases known.symm.trans (carries.serves.closures ▸ known'); simp [kept] at none
      obtain ⟨_, is_function, same_takes, same_gives, code_known⟩ := shape
      obtain ⟨height, between, inside, less, ends, fallen, valued, _⟩ := reference_ends (arguments := (vs ++ [beside]).reverse) callee_known type_known code_known (by simp [vs_size, count]) h
      rw [home] at ends
      obtain ⟨address2, _, _, _, at_address2, _⟩ := carries.signed (called := .named key) is_function
      obtain ⟨_, ends⟩ := call_reference at_address2 (straight_ends (stack := []) passes ends)
      obtain ⟨body, _, defined, ⟨fits, rfl⟩, returned⟩ := calls less _ (Nat.le_refl _) (called := .named key) is_function at_address2 ready (state := state) objects (same_takes ▸ stand) (under := []) (by simpa using ends)
      exact ⟨body, defined, fits, (same_gives ▸ returned).through gives_size (Nat.le_of_lt less) fallen valued⟩
    · next inner kept =>
      obtain ⟨own', among, same_takes, same_gives, code_known⟩ := shape
      obtain ⟨height, between, inside, less, ends, fallen, valued, _⟩ := reference_ends (arguments := (vs ++ [beside]).reverse) callee_known type_known code_known (by simp [vs_size, count]) h
      rw [home] at ends
      obtain ⟨_, inner_address, _, kept_values, _, rfl, inner_typed, there, _⟩ := keeps.of_inner (carries.serves.closures ▸ known) kept
      obtain ⟨_, _, inner_typed', in_module, valid, _⟩ := carries.serves.keeps key made inner (carries.serves.closures ▸ known) kept
      cases inner_typed.symm.trans inner_typed'
      have ends := straight_ends (code := [.LOCAL_GET 0]) (stack := []) (stack' := [.ref (.REF_STRUCT_ADDR inner_address)]) (by rw [straight_get (value := .ref (.REF_STRUCT_ADDR inner_address)) (by simp [At])]; rfl) ends
      have ends := cast_ends in_module valid there ends
      have signed : own' ∈ signatures.signed (.keeping key) := by simp [Module.signed, known, kept, among]
      obtain ⟨address2, _, _, _, at_address2, _⟩ := carries.signed signed
      obtain ⟨_, ends⟩ := call_reference at_address2 (straight_ends passes ends)
      obtain ⟨body, _, defined, ⟨_, fits, rfl⟩, returned⟩ := calls less _ (Nat.le_refl _) signed at_address2 ready (state := state) objects (same_takes ▸ StandAll.cons keeps stand) (under := []) (by simpa using ends)
      exact ⟨body, defined, fits, (same_gives ▸ returned).through gives_size (Nat.le_of_lt less) fallen valued⟩

/-- What a call from outside answers for these ways to end: a value that stands for the forms' value, an exception that
    carries the raised text, or a trap where the forms stop. -/
inductive Answered (heap : Heap functions) (s : Memory) (gives : Ty) : Language.Forms.Outcome → result → Prop where
  | value : Stands heap s gives value answer → Answered heap s gives (.value value) (.VALS answer)
  | raised : heap.raised s exception t → Answered heap s gives (.raised (.text t)) (.THROW_REF exception)
  | stopped : Answered heap s gives (.stopped why) .TRAP

/-- A call of a function from outside, by the specification's `invoke`, on words that stand for these values: whatever order
    its steps come in, a run that finishes answers as the forms say: with their value, with their raise, or with a trap where they stop;
    and the store's objects are what the forms leave. Of a run of 2^62 steps and more, over a century at a step a nanosecond,
    nothing is said, for a counted loop counts in a machine word; nor of one that counts to a limit below every word. -/
theorem compiled_right {result : result} (carries : Carries program functions m heap signatures) (known : signature ∈ signatures.functions key)
    (at_address : m.FUNCS[signature.place.toNat]? = some address) {s : Memory} (ready : heap.ready s) {before : State} (objects : Held heap before.objects before.globals before.world s) (arguments : StandAll heap s signature.takes values vs)
    (invoked : Invoke_ s address vs.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    ∃ after ending, Language.Forms.Runs program before key values after ending ∧
      (ending ≠ .stuck Language.Forms.unsaid → ∃ s' : Memory, stop.1.1 = s' ∧ heap.Later s s' ∧ Held heap after.objects after.globals after.world s' ∧ Answered heap s' signature.gives ending result) := by
  have ends := ends_of_steps run final
  obtain ⟨_, _, _, _⟩ := invoked
  obtain ⟨body, _, defined, ⟨fits, rfl⟩, state', s', ending, means, said | ⟨later, held, ⟨value, vs', is, stands, h⟩ | ⟨there, fell⟩⟩⟩ := (calls_meet carries _ (by omega)).1 (called := .named key) (under := []) (rest := []) (state := before) known at_address ready objects arguments
    (values_within (given := [.REF_FUNC_ADDR address]) (rest := [.CALL_REF _]) (values_cons (by simp [instr_is_val]) values_nil) (values_within (stack := []) pushed_values ends))
  · exact ⟨_, _, Language.Forms.runs_of_ends defined fits means (by simp [said]), fun no => absurd said no⟩
  · obtain ⟨there, same⟩ := ends_done h
    refine ⟨{ state' with locals := before.locals }, .value value, is ▸ Language.Forms.runs_of_ends defined fits means (by simp [is]), fun _ => ⟨s', by rw [there], later, held, ?_⟩⟩
    cases result with
    | VALS answer =>
      have same : vals_to_instrs answer.reverse = pushed vs' := Outcome.values.inj same
      rw [List.reverse_inj.mp ((List.map_inj_right fun _ _ => one_value).mp same)]
      exact .value stands
    | _ => simp [Language.Wasm.finished] at same
  · refine ⟨{ state' with locals := before.locals }, _, Language.Forms.runs_of_ends defined fits means fell.comes.ends, fun _ => ⟨s', by rw [there], later, held, ?_⟩⟩
    generalize Language.Forms.called ending = out at fell
    cases result with
    | TRAP => cases fell; exact .stopped
    | THROW_REF e => cases fell with | raised is => exact .raised is
    | _ => cases fell

rests_on compiled_right

/-- What a program does on a machine, where it says something, it does. -/
theorem runs_whole {program : Program} {before after : State} (whole : program.room = .endless) (h : Language.Forms.Runs (program.within room) before key values after ending) (said : ending ≠ .stuck Language.Forms.unsaid) :
    Language.Forms.Runs program before key values after ending := by
  obtain ⟨ended, depth, body, last, out, known, fits, gives, is, rfl⟩ := h
  refine ⟨ended, depth, body, last, out, known, fits, ?_, is, rfl⟩
  rw [Language.Forms.run_within program whole _ _ _ _ (by rw [gives]; rintro rfl; exact said is.symm)]; exact gives

/-- The same for a program and what its forms mean, which knows no room: a finished run answers as they say, unless an operation needed
    more room than a machine is said to have. -/
theorem compiled_whole {result : result} (whole : program.room = .endless) (carries : Carries (program.within room) functions m heap signatures) (known : signature ∈ signatures.functions key)
    (at_address : m.FUNCS[signature.place.toNat]? = some address) {s : Memory} (ready : heap.ready s) {before : State} (objects : Held heap before.objects before.globals before.world s) (arguments : StandAll heap s signature.takes values vs)
    (invoked : Invoke_ s address vs.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    (∃ after, Language.Forms.Runs (program.within room) before key values after (.stuck Language.Forms.unsaid)) ∨
    ∃ after ending, Language.Forms.Runs program before key values after ending ∧ ∃ s' : Memory, stop.1.1 = s' ∧ heap.Later s s' ∧ Held heap after.objects after.globals after.world s' ∧ Answered heap s' signature.gives ending result := by
  obtain ⟨after, ending, runs, answers⟩ := compiled_right carries known at_address ready objects arguments invoked run short final
  by_cases said : ending = .stuck Language.Forms.unsaid
  · subst said; exact .inl ⟨_, runs⟩
  · exact .inr ⟨after, ending, runs_whole whole runs said, answers said⟩
rests_on compiled_whole
end Language.Wasm
