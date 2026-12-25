/- Forms and the code the emitter writes for them: which code stands for which forms, rule by rule, and that every run of
   the code does what the forms mean. -/
import rows
import forms
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Form Value State Program Give)

/-- `never`: the type of a form that ends without a value. -/
inductive Ty where | int | truth | text | nothing | never
deriving DecidableEq, Repr

def Ty.wasm : Ty → Option valtype
  | .int => some (.numtype (.inn .I64)) | .truth => some (.numtype (.inn .I32)) | .nothing | .never => none
  /- a reference to the module's own type of texts, which no function read here gives -/
  | .text => some .BOT

/-- A name's place among the locals and its type; the first entry of a name counts. -/
abbrev Slots := List (String × localidx × Ty)

/-- A function's place in the module and its type. -/
structure Signature where
  place : funcidx
  takes : List Ty
  gives : Ty
deriving DecidableEq

/-- Where a module has what its functions share. -/
structure Places where
  slow : Row → funcidx
  /-- The globals that hold the program's texts. -/
  texts : List (String × globalidx)
  /-- The function that raises a text. -/
  raise : Option funcidx

structure Module extends Places where
  functions : String → Option Signature
  /-- A function that is one operation on its parameters, and their number; the emitter writes the operation for its call. -/
  operator : String → Option (String × Nat)
  /-- A function of no parameters that is one literal; the emitter writes the literal for its call. -/
  constant : String → Option Form

def rowOf (name : String) : Option Row := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder].find? (·.name == name)
def Row.ty (row : Row) : Ty := if row.compares then .truth else .int

/-- No other name has this place. -/
def Slots.free (slots : Slots) (place : localidx) (key : String) : Prop := ∀ entry ∈ slots, entry.2.1 = place → entry.1 = key
def Slots.unused (slots : Slots) (place : localidx) : Prop := ∀ entry ∈ slots, entry.2.1 ≠ place

def dropped : Ty → List instr
  | .nothing | .never => []
  | _ => [.DROP]

/-- What these names hold, those names hold too. -/
def Slots.inside (known slots : Slots) : Prop := ∀ entry ∈ known, slots.lookup entry.1 = known.lookup entry.1

/-- What a jump out of code can aim at, the innermost first: an arm of a choice, a loop's exit and its next round, each with
    the names a loop started with. An exit that is not `open` is one the loop's body never takes. -/
inductive Label where | arm | exit (known : Slots) (isOpen : Bool) | round (known : Slots)
def Label.exits : Label → Option (Slots × Bool) | .exit known isOpen => some (known, isOpen) | _ => none
def Label.rounds : Label → Option Slots | .round known => some known | _ => none
/-- The first label of a kind, by how many stand before it. -/
def first (kind : Label → Option α) : List Label → Option (Nat × α)
  | [] => none
  | label :: labels => match kind label with
    | some known => some (0, known)
    | none => (first kind labels).map fun (place, known) => (place + 1, known)

/-- A type, or none where the code never gets there. -/
def Ty.or_never (type one : Ty) : Prop := one = type ∨ one = .never

/-- This code runs these forms in turn, leaving their values on the stack; with it each form's type and the names known after.
    `gives` is the type of the function around it; in its last place, `last`, a call may take the function's own. -/
inductive Compiled (m : Module) (size : Nat) (gives : Ty) : (last : Bool) → List Label → Slots → List Form → List Ty → List instr → Slots → Prop where
  | nil : Compiled m size gives last labels slots [] [] [] slots
  | cons : Compiled m size gives false labels slots [form] [type] one between → Compiled m size gives false labels between (next :: forms) types rest after →
      Compiled m size gives last labels slots (form :: next :: forms) (type :: types) (one ++ rest) after
  | number : word.toBitVec.toInt = n → Small n → Compiled m size gives last labels slots [.number n] [.int] [.CONST (.I64 word)] slots
  | constant : m.constant key = some form → Compiled m size gives false labels slots [form] [type] code slots → Compiled m size gives last labels slots [.call key []] [type] code slots
  | text : m.texts.lookup t = some x → Compiled m size gives last labels slots [.text t] [.text] [.GLOBAL_GET x] slots
  | raise : Compiled m size gives false labels slots forms [.text] code after → m.raise = some place →
      Compiled m size gives last labels slots [.prim "raise_text" forms] [.never] (code ++ [.CALL place]) after
  | truth : Compiled m size gives last labels slots [.truth yes] [.truth] [.CONST (.I32 (boolToU32 yes))] slots
  | nothing : Compiled m size gives last labels slots [.nothing] [.nothing] [] slots
  | name : slots.lookup key = some (place, type) → Compiled m size gives last labels slots [.name key] [type] [.LOCAL_GET place] slots
  | set : Compiled m size gives false labels slots [value] [type] code after → type ≠ .nothing → after.free place key → place.toNat < size →
      (after.lookup key = none ∨ after.lookup key = some (place, type)) →
      Compiled m size gives last labels slots [.set key value] [type] (code ++ [.LOCAL_TEE place]) ((key, place, type) :: after)
  | only : Compiled m size gives last labels slots [form] [type] code after → Compiled m size gives last labels slots [.block [form]] [type] code after
  | block : Compiled m size gives false labels slots [form] [type] one between → Compiled m size gives last labels between [.block (next :: forms)] [final] rest after →
      Compiled m size gives last labels slots [.block (form :: next :: forms)] [final] (one ++ (dropped type ++ rest)) after
  | choose {result : Option valtype} : Compiled m size gives false labels slots [condition] [.truth] one between → Compiled m size gives last (.arm :: labels) between [yes] [yes_type] yes_code after_yes →
      Compiled m size gives last (.arm :: labels) between [no] [no_type] no_code after_no → type.or_never yes_type → type.or_never no_type →
      (type = .never ∨ result = type.wasm) →
      Compiled m size gives last labels slots [.choose condition yes no] [type] (one ++ [.IF (._RESULT result) yes_code no_code]) between
  | loop : Compiled m size gives false (.arm :: .arm :: labels) slots [condition] [.truth] one between →
      Compiled m size gives false (.round slots :: .exit slots isOpen :: labels) between [body] [type] round after → (isOpen = false → condition = .truth true) →
      Compiled m size gives last labels slots [.loop condition body] [if isOpen then .nothing else .never]
        [.BLOCK (._RESULT none) [.LOOP (._RESULT none) (one ++ (.TESTOP (.inn .I32) .EQZ :: .BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))]] slots
  | leave : first Label.exits labels = some (place, known, true) → known.inside slots → label.toNat = place →
      Compiled m size gives last labels slots [.leave] [.never] [.BR label] slots
  | again : first Label.rounds labels = some (place, known) → known.inside slots → label.toNat = place →
      Compiled m size gives last labels slots [.again] [.never] [.BR label] slots
  | give : Compiled m size gives true labels slots [value] [type] code after → gives.or_never type →
      Compiled m size gives last labels slots [.give value] [.never] (code ++ [.RETURN]) after
  /-- the value was handed over to another function -/
  | handed : Compiled m size gives true labels slots [value] [.never] code after → Compiled m size gives last labels slots [.give value] [.never] code after
  | dead : Compiled m size gives last labels slots forms [.never] code after → Compiled m size gives last labels slots forms [.never] (code ++ [.UNREACHABLE]) after
  | row : Compiled m size gives false labels slots forms [.int, .int] code after → rowOf operation = some row →
      after.unused l → after.unused r → after.unused o → l.toNat < size ∧ r.toNat < size ∧ o.toNat < size → l ≠ r ∧ l ≠ o ∧ r ≠ o →
      Compiled m size gives last labels slots [.prim operation forms] [row.ty] (code ++ row_code row l r o (m.slow row)) after
  | equal : Compiled m size gives false labels slots forms [.int, .int] code after →
      Compiled m size gives last labels slots [.prim "i64.eq" forms] [.truth] (code ++ [.RELOP (.inn .I64) (.int .EQ)]) after
  | word : m.operator key = some (operation, forms.length) → Compiled m size gives false labels slots [.prim operation forms] [type] code after →
      Compiled m size gives last labels slots [.call key forms] [type] code after
  | call : Compiled m size gives false labels slots forms signature.takes code after → m.functions key = some signature →
      Compiled m size gives last labels slots [.call key forms] [signature.gives] (code ++ [.CALL signature.place]) after
  | hand : Compiled m size gives false labels slots forms signature.takes code after → m.functions key = some signature → signature.gives = gives →
      Compiled m size gives true labels slots [.call key forms] [.never] (code ++ [.RETURN_CALL signature.place]) after

variable {functions : Array funcinst} {heap : Heap functions}

/-- How a run ends that the program itself ends: a stop is a trap, a raise an exception with its text. -/
inductive Falls (heap : Heap functions) (s : store) : Language.Forms.Outcome → Outcome → Prop where
  | stopped : Falls heap s (.stopped why) .trap
  | raised : heap.raised s exception t → Falls heap s (.raised (.text t)) (.thrown exception)
theorem Falls.comes (h : Falls heap s ending outcome) : Language.Forms.Comes ending := by cases h <;> constructor
theorem Falls.no_value (h : Falls heap s ending outcome) : ∀ value, ending ≠ .value value := by cases h <;> simp
theorem Falls.kind (h : Falls heap s ending outcome) : outcome = .trap ∨ ∃ exception, outcome = .thrown exception := by cases h <;> simp
/-- It passes every block. -/
theorem Falls.out (h : Falls heap s ending inside) (leaves : LeavesLabel arity continuation inside code) (run : Within d z stack (code ++ rest) final outcome) :
    final = z ∧ Falls heap s ending outcome := by
  cases h with
  | stopped => cases leaves; obtain ⟨rfl, rfl⟩ := ends_trap run; exact ⟨rfl, .stopped⟩
  | raised is => cases leaves; obtain ⟨rfl, rfl⟩ := ends_thrown run; exact ⟨rfl, .raised is⟩

/-- A value of this type in a store, as the stack holds it. -/
inductive Stands (heap : Heap functions) (s : store) : Ty → Value → List val → Prop where
  | int : heap.holds s word n → Stands heap s .int (.int n) [int64 word]
  | truth : Stands heap s .truth (.truth yes) [number (.I32 (boolToU32 yes))]
  | nothing : Stands heap s .nothing .nothing []
  | text : heap.text s v t → Stands heap s .text (.text t) [v]

/-- Several values, the last on top. -/
inductive StandAll (heap : Heap functions) (s : store) : List Ty → List Value → List val → Prop where
  | nil : StandAll heap s [] [] []
  | cons : Stands heap s type value one → StandAll heap s types values more → StandAll heap s (type :: types) (value :: values) (more ++ one)

theorem Stands.later (h : Stands heap s type value vs) (later : heap.Later s s') : Stands heap s' type value vs := by
  cases h with
  | int holds => exact .int (later.2.1 _ _ holds)
  | text is => exact .text (later.2.2 _ _ is)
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

theorem one_gives {program : Program} {state : State} (h : Give program state [form] after [value]) : Language.Forms.Ends program state form after (.value value) := h.ends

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
    · next run => cases h; exact absurd run Language.Forms.runAll_no_value

theorem last_skips (h : values ≠ []) : Language.Forms.last (skipped :: values) = Language.Forms.last values := by
  cases values with
  | nil => exact absurd rfl h
  | cons => simp [Language.Forms.last]

/-- Each known name's value stands in its local. -/
structure Good (heap : Heap functions) (size : Nat) (slots : Slots) (state : State) (s : store) (locals : Locals) : Prop where
  size_is : locals.size = size
  holds : ∀ key place type, slots.lookup key = some (place, type) → ∃ value v, state.locals.lookup key = some value ∧ At locals place v ∧ Stands heap s type value [v]

theorem Good.later {state : State} (h : Good heap size slots state s locals) (later : heap.Later s s') : Good heap size slots state s' locals :=
  ⟨h.size_is, fun key place type known => let ⟨value, v, a, b, c⟩ := h.holds key place type known; ⟨value, v, a, b, c.later later⟩⟩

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
  ⟨by rw [size_set]; exact h.size_is, fun key at_place type known =>
    let ⟨value, v, a, b, c⟩ := h.holds key at_place type known
    ⟨value, v, a, at_other (unused _ (lookup_mem known)) b, c⟩⟩

/-- Names only gain: what was known before is known after, at its place. -/
theorem Compiled.grows (h : Compiled m size gives last labels slots forms types code after) : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry := by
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
  | only _ ih | give _ _ ih | handed _ ih | dead _ ih | hand _ _ _ ih => exact ih
  | block _ _ one two => exact fun h => two (one h)
  | choose _ _ _ _ _ _ ih _ _ => exact ih
  | row _ _ _ _ _ _ _ ih => exact ih
  | equal _ ih => exact ih
  | raise _ _ ih => exact ih
  | word _ _ ih => exact ih
  | call _ _ ih => exact ih
  | _ => exact id

theorem Good.fewer {state : State} (h : Good heap size after state s locals) (grows : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry) : Good heap size slots state s locals :=
  ⟨h.size_is, fun key place type known => h.holds key place type (grows known)⟩
theorem Good.scratches {state : State} (h : Good heap size slots state s locals) (l_unused : slots.unused l) (r_unused : slots.unused r) (o_unused : slots.unused o) :
    Good heap size slots state s (((locals.set! r.toNat a).set! l.toNat b).set! o.toNat c) := ((h.scratch r_unused).scratch l_unused).scratch o_unused

/-- Writing a name: its new value stands in its local, every other name's where it stood. -/
theorem Good.write {state : State} (h : Good heap size slots state s locals) (free : slots.free place key) (inside : place.toNat < size) (stands : Stands heap s type value [v]) :
    Good heap size ((key, place, type) :: slots) (state.write key value) s (locals.set! place.toNat (some v)) := by
  have write : state.write key value = { state with locals := Language.Forms.replaced key value state.locals } := by
    simp [State.write]
  rw [write]
  refine ⟨by rw [size_set]; exact h.size_is, fun name at_place at_type known => ?_⟩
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

/-- A call of a function that is one operation on its parameters ends as the operation does. -/
theorem word_ends {name : String} {parameters : List String} {operation : String} {state after : State} {ending : Language.Forms.Outcome}
    (known : program.function key = some ⟨name, parameters, .prim operation (parameters.map .name)⟩) (apart : parameters.Nodup) (count : parameters.length = forms.length)
    (h : Language.Forms.Ends program state (.prim operation forms) after ending) : Language.Forms.Ends program state (.call key forms) after ending := by
  obtain ⟨ended, d, run⟩ := h
  cases d with
  | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
  | succ d =>
    unfold Language.Forms.run at run
    simp only at run
    split at run
    · next after_forms values inner =>
      have size := given_length inner
      have means := run
      have kept := Language.Forms.operate_called after_forms operation values
      have own := Language.Forms.operate_beside after_forms after_forms.locals operation values
      have beside := Language.Forms.operate_beside after_forms (parameters.zip values) operation values
      rw [means] at kept own beside
      have := Language.Forms.Ends.call (values := values) ⟨d, inner⟩ known (count.trans size.symm)
        (.prim (Language.Forms.names_give apart (count.trans size.symm) fun _ _ found => found) beside ended) (by rw [kept]; exact ended)
      rw [kept] at this
      simpa only [← (Prod.mk.inj own).1] using this
    · next inner => cases run; exact (Language.Forms.Stops.call ⟨ended, d, inner⟩).ends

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
theorem stops_block {ending : Language.Forms.Outcome} {state between after : State} (first : Give program state [form] between [skipped]) (rest : Language.Forms.Stops program between [.block (next :: forms)] after ending) :
    Language.Forms.Stops program state [.block (form :: next :: forms)] after ending := by
  obtain ⟨ended, d, run⟩ := rest.ends
  cases d with
  | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
  | succ d =>
    unfold Language.Forms.run at run
    simp only at run
    split at run
    · cases run; exact absurd rest Language.Forms.Stops.no_value
    · next inner => cases run; exact .block (.later first ⟨ended, d, inner⟩)
theorem stops_choose {truth : Bool} {ending : Language.Forms.Outcome} {state between after : State} (asked : Give program state [condition] between [.truth truth]) (arm : Language.Forms.Stops program between [if truth then yes else no] after ending) :
    Language.Forms.Stops program state [.choose condition yes no] after ending :=
  (Language.Forms.Ends.choose asked.ends arm.ends).stops fun value same => Language.Forms.Stops.no_value (value := value) (same ▸ arm)

theorem Slots.inside.grows {known slots : Slots} (h : known.inside slots) : ∀ {key entry}, known.lookup key = some entry → slots.lookup key = some entry :=
  fun found => (h _ (lookup_mem found)).trans found
end Language.Wasm
