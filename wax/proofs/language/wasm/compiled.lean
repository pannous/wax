/- Forms and the code the emitter writes for them: which code stands for which forms, rule by rule, and that every run of
   the code does what the forms mean. -/
import rows
import forms
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Form Value State Program Give)

inductive Ty where | int | truth | nothing
deriving DecidableEq, Repr

def Ty.wasm : Ty → Option valtype
  | .int => some (.numtype (.inn .I64)) | .truth => some (.numtype (.inn .I32)) | .nothing => none

/-- A name's place among the locals and its type; the first entry of a name counts. -/
abbrev Slots := List (String × localidx × Ty)

/-- A function's place in the module and its type. -/
structure Signature where
  place : funcidx
  takes : List Ty
  gives : Ty
deriving DecidableEq

structure Module where
  functions : String → Option Signature
  slow : Row → funcidx
  /-- A function that is one operation on its two parameters; the emitter writes the operation for its call. -/
  operator : String → Option String

def rowOf (name : String) : Option Row := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product].find? (·.name == name)
def Row.ty (row : Row) : Ty := if row.compares then .truth else .int

/-- No other name has this place. -/
def Slots.free (slots : Slots) (place : localidx) (key : String) : Prop := ∀ entry ∈ slots, entry.2.1 = place → entry.1 = key
def Slots.unused (slots : Slots) (place : localidx) : Prop := ∀ entry ∈ slots, entry.2.1 ≠ place

def dropped : Ty → List instr
  | .nothing => []
  | _ => [.DROP]

/-- This code runs these forms in turn, leaving their values on the stack; with it each form's type and the names known after. -/
inductive Compiled (m : Module) (size : Nat) : Slots → List Form → List Ty → List instr → Slots → Prop where
  | nil : Compiled m size slots [] [] [] slots
  | cons : Compiled m size slots [form] [type] first between → Compiled m size between (next :: forms) types rest after →
      Compiled m size slots (form :: next :: forms) (type :: types) (first ++ rest) after
  | number : word.toBitVec.toInt = n → Small n → Compiled m size slots [.number n] [.int] [.CONST (.I64 word)] slots
  | truth : Compiled m size slots [.truth yes] [.truth] [.CONST (.I32 (boolToU32 yes))] slots
  | nothing : Compiled m size slots [.nothing] [.nothing] [] slots
  | name : slots.lookup key = some (place, type) → Compiled m size slots [.name key] [type] [.LOCAL_GET place] slots
  | set : Compiled m size slots [value] [type] code after → type ≠ .nothing → after.free place key → place.toNat < size →
      (after.lookup key = none ∨ after.lookup key = some (place, type)) →
      Compiled m size slots [.set key value] [type] (code ++ [.LOCAL_TEE place]) ((key, place, type) :: after)
  | last : Compiled m size slots [form] [type] code after → Compiled m size slots [.block [form]] [type] code after
  | block : Compiled m size slots [form] [type] first between → Compiled m size between [.block (next :: forms)] [last] rest after →
      Compiled m size slots [.block (form :: next :: forms)] [last] (first ++ (dropped type ++ rest)) after
  | choose : Compiled m size slots [condition] [.truth] first between → Compiled m size between [yes] [type] one after_yes →
      Compiled m size between [no] [type] other after_no →
      Compiled m size slots [.choose condition yes no] [type] (first ++ [.IF (._RESULT type.wasm) one other]) between
  | row : Compiled m size slots forms [.int, .int] code after → rowOf operation = some row →
      after.unused l → after.unused r → after.unused o → l.toNat < size ∧ r.toNat < size ∧ o.toNat < size → l ≠ r ∧ l ≠ o ∧ r ≠ o →
      Compiled m size slots [.prim operation forms] [row.ty] (code ++ row_code row l r o (m.slow row)) after
  | equal : Compiled m size slots forms [.int, .int] code after → Compiled m size slots [.prim "i64.eq" forms] [.truth] (code ++ [.RELOP (.inn .I64) (.int .EQ)]) after
  | word : m.operator key = some operation → Compiled m size slots [.prim operation [one, two]] [type] code after → Compiled m size slots [.call key [one, two]] [type] code after
  | call : Compiled m size slots forms signature.takes code after → m.functions key = some signature →
      Compiled m size slots [.call key forms] [signature.gives] (code ++ [.CALL signature.place]) after

/-- This code runs a form whose value is its function's, so it may end in a call that takes the function's place. -/
inductive Tail (m : Module) (size : Nat) : Slots → Form → Ty → List instr → Prop where
  | value : Compiled m size slots [form] [type] code after → Tail m size slots form type code
  | call : Compiled m size slots forms signature.takes code after → m.functions key = some signature →
      Tail m size slots (.call key forms) signature.gives (code ++ [.RETURN_CALL signature.place])
  | last : Tail m size slots form type code → Tail m size slots (.block [form]) type code
  | block : Compiled m size slots [form] [type] first between → Tail m size between (.block (next :: forms)) last rest →
      Tail m size slots (.block (form :: next :: forms)) last (first ++ (dropped type ++ rest))
  | choose : Compiled m size slots [condition] [.truth] first between → Tail m size between yes type one → Tail m size between no type other →
      Tail m size slots (.choose condition yes no) type (first ++ [.IF (._RESULT type.wasm) one other])

variable {functions : Array funcinst} {heap : Heap functions}

/-- A value of this type in a store, as the stack holds it. -/
inductive Stands (heap : Heap functions) (s : store) : Ty → Value → List val → Prop where
  | int : heap.holds s word n → Stands heap s .int (.int n) [int64 word]
  | truth : Stands heap s .truth (.truth yes) [number (.I32 (boolToU32 yes))]
  | nothing : Stands heap s .nothing .nothing []

/-- Several values, the last on top. -/
inductive StandAll (heap : Heap functions) (s : store) : List Ty → List Value → List val → Prop where
  | nil : StandAll heap s [] [] []
  | cons : Stands heap s type value one → StandAll heap s types values more → StandAll heap s (type :: types) (value :: values) (more ++ one)

theorem Stands.later (h : Stands heap s type value vs) (later : heap.Later s s') : Stands heap s' type value vs := by
  cases h with
  | int holds => exact .int (later.2 _ _ holds)
  | truth => exact .truth
  | nothing => exact .nothing
theorem StandAll.one (h : StandAll heap s [type] [value] vs) : Stands heap s type value vs := by
  cases h with | cons one none => cases none; simpa using one
theorem Stands.all (h : Stands heap s type value vs) : StandAll heap s [type] [value] vs := by simpa using StandAll.cons h .nil

theorem lookup_filtered {name key : String} {value : Value} {variables : List (String × Value)} (other : (name == key) = false) (h : variables.lookup name = some value) :
    (variables.filter (·.1 != key)).lookup name = some value := by
  induction variables with
  | nil => simp at h
  | cons first variables ih =>
    obtain ⟨k, v⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same =>
      simp only [beq_iff_eq] at same; subst same
      have : (name != key) = true := by simp [bne, other]
      rw [List.filter_cons, ite_eq_left this, List.lookup_cons]; simpa using h
    · next apart =>
      rw [List.filter_cons]; split
      · rw [List.lookup_cons, apart]; exact ih h
      · exact ih h

/-! ### What the forms' runs give, taken apart -/

theorem given_length {program : Program} {forms : List Form} : ∀ {state values}, Language.Forms.runAll (Language.Forms.run program d) state forms = (after, .inl values) → values.length = forms.length := by
  induction forms with
  | nil => intro _ _ h; simp only [Language.Forms.runAll, Prod.mk.injEq, Sum.inl.injEq] at h; rw [← h.2]; rfl
  | cons form forms ih =>
    intro _ _ h
    unfold Language.Forms.runAll at h
    split at h
    · split at h
      · next rest => cases h; simp [ih rest]
      · cases h
    · cases h

theorem inr_is_no_value {program : Program} {forms : List Form} : ∀ {state}, Language.Forms.runAll (Language.Forms.run program d) state forms ≠ (after, .inr (.value value)) := by
  induction forms with
  | nil => intro _ h; simp [Language.Forms.runAll] at h
  | cons form forms ih =>
    intro _ h
    unfold Language.Forms.runAll at h
    split at h
    · split at h
      · cases h
      · next rest => cases h; exact ih rest
    · next no_value run => cases h; exact no_value _ rfl

theorem one_gives {program : Program} {state : State} (h : Give program state [form] after [value]) : Language.Forms.Ends program state form after (.value value) := by
  obtain ⟨d, h⟩ := h
  refine ⟨by simp, d, ?_⟩
  unfold Language.Forms.runAll at h
  split at h
  · next run => simp only [Language.Forms.runAll, Prod.mk.injEq, Sum.inl.injEq, List.cons.injEq, and_true] at h; rw [run, h.1, h.2]
  · cases h

theorem block_gives {program : Program} {state : State} (h : Give program state [.block forms] after [value]) :
    ∃ values, Give program state forms after values ∧ value = Language.Forms.last values := by
  obtain ⟨_, d, h⟩ := one_gives h
  cases d with
  | zero => simp [Language.Forms.run] at h
  | succ d =>
    unfold Language.Forms.run at h
    simp only at h
    split at h
    · next run => cases h; exact ⟨_, ⟨d, run⟩, rfl⟩
    · next run => cases h; exact absurd run inr_is_no_value

theorem last_skips (h : values ≠ []) : Language.Forms.last (skipped :: values) = Language.Forms.last values := by
  cases values with
  | nil => exact absurd rfl h
  | cons => simp [Language.Forms.last]

/-- Each known name's value stands in its local. -/
structure Good (heap : Heap functions) (size : Nat) (slots : Slots) (state : State) (s : store) (locals : Locals) : Prop where
  own : state.globals = []
  size_is : locals.size = size
  holds : ∀ key place type, slots.lookup key = some (place, type) → ∃ value v, state.locals.lookup key = some value ∧ At locals place v ∧ Stands heap s type value [v]

theorem Good.later {state : State} (h : Good heap size slots state s locals) (later : heap.Later s s') : Good heap size slots state s' locals :=
  ⟨h.own, h.size_is, fun key place type known => let ⟨value, v, a, b, c⟩ := h.holds key place type known; ⟨value, v, a, b, c.later later⟩⟩

theorem lookup_mem {slots : Slots} (h : slots.lookup key = some entry) : (key, entry) ∈ slots := by
  induction slots with
  | nil => simp at h
  | cons first slots ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem Good.scratch {state : State} (h : Good heap size slots state s locals) (unused : slots.unused place) : Good heap size slots state s (locals.set! place.toNat v) :=
  ⟨h.own, by rw [size_set]; exact h.size_is, fun key at_place type known =>
    let ⟨value, v, a, b, c⟩ := h.holds key at_place type known
    ⟨value, v, a, at_other (unused _ (lookup_mem known)) b, c⟩⟩

/-- Names only gain: what was known before is known after, at its place. -/
theorem Compiled.grows (h : Compiled m size slots forms types code after) : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry := by
  induction h with
  | cons _ _ one two => exact fun h => two (one h)
  | set _ _ _ _ same ih =>
    intro key entry h
    rw [List.lookup_cons]
    split
    · next is =>
      simp only [beq_iff_eq] at is; subst is
      have found := ih h
      rcases same with none | same
      · rw [none] at found; cases found
      · rw [same] at found; exact found
    · exact ih h
  | last _ ih => exact ih
  | block _ _ one two => exact fun h => two (one h)
  | choose _ _ _ ih _ _ => exact ih
  | row _ _ _ _ _ _ _ ih => exact ih
  | equal _ ih => exact ih
  | word _ _ ih => exact ih
  | call _ _ ih => exact ih
  | _ => exact id

theorem Good.fewer {state : State} (h : Good heap size after state s locals) (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry) : Good heap size slots state s locals :=
  ⟨h.own, h.size_is, fun key place type known => h.holds key place type (grows known)⟩
theorem Good.scratches {state : State} (h : Good heap size slots state s locals) (l_unused : slots.unused l) (r_unused : slots.unused r) (o_unused : slots.unused o) :
    Good heap size slots state s (((locals.set! r.toNat a).set! l.toNat b).set! o.toNat c) := ((h.scratch r_unused).scratch l_unused).scratch o_unused

/-- Writing a name: its new value stands in its local, every other name's where it stood. -/
theorem Good.write {state : State} (h : Good heap size slots state s locals) (free : slots.free place key) (inside : place.toNat < size) (stands : Stands heap s type value [v]) :
    Good heap size ((key, place, type) :: slots) (state.write key value) s (locals.set! place.toNat (some v)) := by
  have write : state.write key value = { state with locals := Language.Forms.replaced key value state.locals } := by
    simp [State.write, h.own]
  rw [write]
  refine ⟨h.own, by rw [size_set]; exact h.size_is, fun name at_place at_type known => ?_⟩
  rw [List.lookup_cons] at known
  split at known
  · next is =>
    simp only [beq_iff_eq] at is; subst is
    cases known
    exact ⟨value, v, by simp [Language.Forms.replaced], at_same (by rw [h.size_is]; exact inside), stands⟩
  · next is =>
    have other : (name == key) = false := by simpa using is
    obtain ⟨old, w, read, there, good⟩ := h.holds name at_place at_type known
    refine ⟨old, w, ?_, at_other (fun same => ?_) there, good⟩
    · show List.lookup name (Language.Forms.replaced key value state.locals) = some old
      rw [Language.Forms.replaced, List.lookup_cons, other]
      exact lookup_filtered other read
    · have : name = key := free _ (lookup_mem known) same
      simp [this] at other

theorem StandAll.later (h : StandAll heap s types values vs) (later : heap.Later s s') : StandAll heap s' types values vs := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (one.later later) ih

theorem Stands.single (h : Stands heap s type value vs) (some_value : type ≠ .nothing) : ∃ v, vs = [v] := by
  cases h with
  | nothing => exact absurd rfl some_value
  | _ => exact ⟨_, rfl⟩

variable {program : Program}

/-- A statement's value leaves the stack. -/
theorem drops (stands : Stands heap s type value vs) (h : Within d (s', ⟨locals, m⟩) (pushed (([] ++ vs) ++ stack)) (dropped type ++ rest) after outcome) :
    Within d (s', ⟨locals, m⟩) (pushed stack) rest after outcome := by
  cases stands with
  | nothing => exact h
  | _ => exact straight_ends (code := [.DROP]) rfl h

/-- A call of a function that is one operation gives what the operation does. -/
theorem word_gives {name : String} {state : State} (known : program.function key = some ⟨name, [a, b], .prim operation [.name a, .name b]⟩) (apart : a ≠ b)
    (h : Give program state [.prim operation [one, two]] after [value]) : Give program state [.call key [one, two]] after [value] := by
  obtain ⟨_, d, h⟩ := one_gives h
  cases d with
  | zero => simp [Language.Forms.run] at h
  | succ d =>
    unfold Language.Forms.run at h
    simp only at h
    split at h
    · next values run =>
      have size := given_length run
      obtain ⟨x, y, rfl⟩ : ∃ x y, values = [x, y] := by
        match values, size with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, means⟩ := h
      have other : (b == a) = false := by simpa using Ne.symm apart
      refine .cons ?_ .nil
      exact Language.Forms.Ends.call (values := [x, y]) ⟨d, run⟩ known rfl (.prim (.cons (.name (by simp [State.read])) (.cons (.name (by simp [State.read, List.lookup, other])) .nil)) means (by simp)) (by simp [Language.Forms.called])
    · next run => cases h; exact absurd run inr_is_no_value

/-- A block's first statement put before it. -/
theorem give_block {state between after : State} (first : Give program state [form] between [skipped]) (rest : Give program between [.block (next :: forms)] after [value]) :
    Give program state [.block (form :: next :: forms)] after [value] := by
  obtain ⟨values, inner, same⟩ := block_gives rest
  subst same
  have some_values : values ≠ [] := by
    intro none; subst none
    obtain ⟨d, h⟩ := inner
    have := given_length h
    simp at this
  refine .cons (by
    have := Language.Forms.Ends.block (.cons (one_gives first) inner)
    rw [last_skips some_values] at this; exact this) .nil
end Language.Wasm
