/- The code of a match's patterns: a test leaves whether the value fits, then each name in the pattern is written with its
   part of the value. The code that reads a part stands again wherever the part is used. -/
import standing
import index
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State Pattern Form)

variable {functions : Array funcinst} {heap : Heap functions}

instance : Decidable (Small n) := inferInstanceAs (Decidable (_ ∧ _))
/-- A value a program writes out. -/
inductive Literal where | int (value : Int) | truth (value : Bool) | text (value : String)
deriving DecidableEq, Repr
def Literal.value : Literal → Value | .int n => .int n | .truth yes => .truth yes | .text t => .text t
def literal : Form → Option Literal | .number n => some (.int n) | .truth yes => some (.truth yes) | .text t => some (.text t) | _ => none

/-- A closed value a module's start builds once and nothing writes again: a case of written parts, or a function that keeps nothing. -/
inductive Prebuilt where | case (word : String) (parts : List Literal) | function (key : String)
deriving DecidableEq, Repr
def Prebuilt.value : Prebuilt → Value | .case word parts => .case word (parts.map Literal.value) | .function key => .function key []
/-- The type it stands as, by the module's cases and functions. -/
def Prebuilt.type (cases : Table Shape) (closures : Table Closure) : Prebuilt → Option Ty
  | .case word _ => (cases.lookup word).map (.enum ·.enum)
  | .function key => (closures.lookup key).map (.function ·.kind)
def prebuilt : Form → Option Prebuilt | .case word forms => (forms.mapM literal).map (.case word) | .function key [] => some (.function key) | _ => none

/-- A number a module computes once: the globals of its word and of whether it is there. -/
structure Keep where
  held : globalidx
  filled : globalidx
  value : Value
deriving Repr

/-- What functions of one kind take and give, and the type of those the table holds. -/
structure Kind where
  takes : List Ty
  gives : Ty
  place : typeidx
deriving DecidableEq, Repr

/-- The globals of a variable every function reads and writes, or of a constant kept from its first read on, as `Shared` says of a store. -/
structure Sharing where
  held : globalidx
  filled : Option globalidx
  type : Ty
deriving DecidableEq, Repr

/-- Where a module has what its functions share. -/
structure Places where
  /-- What does an operation on ints past a word: a function of the module, or one that hands on to it; as for each of the functions below. -/
  slow : Row → List funcidx
  /-- The globals that hold the program's texts. -/
  texts : Table globalidx
  /-- The globals that hold the program's constants, each built once. -/
  built : List (Prebuilt × globalidx)
  /-- The struct a text is with the array of its bytes, and the data segments of those made where they are read. -/
  spelling : Option Listing
  literals : Table dataidx
  /-- The host's functions, by their names. -/
  outward : List (String × funcidx)
  /-- The function that raises a text. -/
  raise : List funcidx
  /-- The tag of what it throws, and the type of a block that ends with it caught: the value raised and its text. -/
  catching : Option (tagidx × typeidx)
  /-- The function that gives the number some digits spell, and the numbers past a word that the program writes, which are computed so. -/
  digits : List funcidx
  large : List Int
  /-- The function that compares two texts. -/
  equal : List funcidx
  /-- The function that joins two texts. -/
  join : List funcidx
  /-- The function that spells an int as its digits. -/
  tells : List funcidx
  /-- The program's cases, by their words, and the type every enum's struct is below. -/
  cases : Table Shape
  /-- The program's classes, by their words. -/
  classes : Table Class
  /-- The structs and the arrays that hold the program's lists, by their items' types. -/
  lists : List (Ty × Listing)
  /-- The code that raises where a list has not the item asked for, by what it says. -/
  refusals : List (String × List instr)
  /-- How many bits the program's variables need at most, where that is known. -/
  bounds : Table Nat
  /-- the types a function names, for what its code gives by its struct alone, which types may share: something missing, a list of no items;
      nothing is proven of these, for a wrong one reads as nothing -/
  wants : Table (List Ty)
  /-- The constants it computes once. -/
  kept : List Keep
  /-- The variables and the constants every function reads. -/
  shared : Table Sharing
  /-- The program's functions as values, by their keys: the struct such a value is, the globals that say where a part of the table starts, each
      with how far that is from where the first does, what stands in the table from the first on, and what each kind of function takes and gives with the type it is called by. -/
  closures : Table Closure
  closing : Option typeidx
  bases : List (globalidx × Nat)
  table : Shelf funcidx
  kinds : Table Kind
  /-- The structs that hold an int or a truth where it may be missing, by its type. -/
  boxes : List (Ty × typeidx)
  root : typeidx
/-- The last of the functions that do an operation on ints past a word: the runtime's own, where a module joined of two has another that hands on to it. -/
def Places.carrier (places : Places) (row : Row) : funcidx := (places.slow row).getLastD 0

/-- The module's own type stands behind each case and each class, and it is a valid one. -/
def Heap.Typed (heap : Heap functions) (m : moduleinst) : Prop :=
  ∀ word (made : Shape) front, heap.makes word made front → ∃ type, heap.types made.place = some type ∧ m.TYPES[made.place.toNat]? = some type ∧ Deftype_ok {} type ∧ made.parts.length + front.length < 2 ^ 32 ∧
    ∃ fields, expanddt type = some (.STRUCT fields) ∧ fields.length = made.parts.length + front.length ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held

/-- The same for a function's value and for what it keeps. -/
def Heap.Closed (heap : Heap functions) (m : moduleinst) (place : typeidx) (size : Nat) : Prop :=
  ∃ type fields, heap.types place = some type ∧ m.TYPES[place.toNat]? = some type ∧ Deftype_ok {} type ∧ expanddt type = some (.STRUCT fields) ∧ fields.length = size ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held

/-- What the module's start puts at its places is there from then on: its texts, its constants, the bytes of its texts, and
    where its functions are kept. -/
structure Heap.Finds (heap : Heap functions) (m : moduleinst) (places : Places) : Prop where
  texts : ∀ t x, (t, x) ∈ places.texts.items → ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ heap.text s kept.VALUE t
  built : ∀ one x, (one, x) ∈ places.built → ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧
    ∀ type, one.type heap.cases heap.closures = some type → Stands heap s type one.value [kept.VALUE]
  literals : ∀ t x, (t, x) ∈ places.literals.items → ∀ s : Memory, heap.ready s → ∃ segment, m.DATAS[x.toNat]? = some segment ∧ s.DATAS[segment]? = some ⟨t.toUTF8⟩
  base : ∀ x far, (x, far) ∈ places.bases → ∀ s, heap.ready s → ∃ address kept, m.GLOBALS[x.toNat]? = some address ∧ s.GLOBALS[address]? = some kept ∧ kept.VALUE = number (.I32 (heap.base + UInt32.ofNat far))
  tabled : ∀ (place : Nat) (x : funcidx), places.table.items[place]? = some x → ∀ s : Memory, heap.ready s → ∃ at_table table address, m.TABLES[0]? = some at_table ∧ s.TABLES[at_table]? = some table ∧
    m.FUNCS[x.toNat]? = some address ∧ table.REFS[(heap.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
  memory : m.MEMS[0]? = some heap.memory
  outward : ∀ name x, (name, x) ∈ places.outward → ∃ address callee, m.FUNCS[x.toNat]? = some address ∧ Hosted.function address = some name ∧ functions[address]? = some callee ∧ callee.CODE = .host ()

/-- The heap is of these places: its constants and variables are the globals there, its types the ones there. -/
structure Heap.Named (heap : Heap functions) (m : moduleinst) (places : Places) : Prop where
  kept : ∀ keep ∈ places.kept, ∃ c ∈ heap.constants, c.value = keep.value ∧ m.GLOBALS[keep.held.toNat]? = some c.held ∧ m.GLOBALS[keep.filled.toNat]? = some c.filled
  shared : ∀ key sharing, places.shared.lookup key = some sharing → ∃ shared, heap.shared.lookup key = some shared ∧ shared.type = sharing.type ∧ m.GLOBALS[sharing.held.toNat]? = some shared.held ∧
    ∀ x, sharing.filled = some x → ∃ address, shared.filled = some address ∧ m.GLOBALS[x.toNat]? = some address
  spelling : places.spelling = heap.spelling
  unfilled : ∀ key sharing shared, places.shared.lookup key = some sharing → heap.shared.lookup key = some shared → sharing.filled = none → shared.filled = none
  cases : places.cases = heap.cases
  classes : places.classes = heap.classes
  lists : places.lists = heap.lists
  closures : places.closures = heap.closures
  closing : places.closing = heap.closing
  boxes : places.boxes = heap.boxes

/-- The types there are what values of the program stand in. -/
structure Heap.Shaped (heap : Heap functions) (m : moduleinst) (places : Places) : Prop where
  spelled : ∀ made, heap.spelling = some made → ∃ items place, heap.types made.items = some items ∧ heap.types made.place = some place ∧ Bytes m made.items items ∧ Spelled m made.place place ∧ Deftype_ok {} place
  typed : heap.Typed m
  listed : heap.Listed m
  closed : ∀ place, heap.closing = some place → heap.Closed m place 2
  keeps : ∀ key made place, heap.closures.lookup key = some made → made.kept = some place → heap.Closed m place made.captured.length
  kinds : ∀ name kind, places.kinds.lookup name = some kind → ∃ type, m.TYPES[kind.place.toNat]? = some type ∧ Deftype_ok {} type
  boxed : ∀ (item : Ty) place, heap.boxes.lookup item = some place → heap.Closed m place 1

/-- What stands at these places does what is asked of it. -/
structure Heap.Serves (heap : Heap functions) (m : moduleinst) (places : Places) (room : Language.Forms.Room) : Prop extends heap.Finds m places, heap.Named m places, heap.Shaped m places where
  slow : ∀ ints, room = .machine ints → ∀ row : Row, row.bitwise = false → ∀ x ∈ places.slow row, heap.Slow ints m row x
  raise : ∀ place ∈ places.raise, heap.Raises m place
  catching : ∀ x place, places.catching = some (x, place) → m.TAGS[x.toNat]? = some heap.tag ∧ ∃ type a b, m.TYPES[place.toNat]? = some type ∧ expanddt type = some (.FUNC [] [a, b])
  digits : ∀ place ∈ places.digits, ∃ ints, room = .machine ints ∧ heap.Counts m place ints ∧ ∀ n ∈ places.large, n ∈ ints ∧ Spellable n.natAbs
  equal : ∀ place ∈ places.equal, heap.Equates m place
  join : ∀ place ∈ places.join, heap.Joins m place
  tells : ∀ place ∈ places.tells, heap.Tells m place Small toString
  refuses : ∀ t code, (t, code) ∈ places.refusals → heap.Refuses m code t

/-- A global gives what it holds, and holds what it is given. -/
theorem global_ends {s : store} {m : moduleinst} {stack : List val} (at_address : m.GLOBALS[x.toNat]? = some address) (at_kept : s.GLOBALS[address]? = some kept)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (.GLOBAL_GET x :: rest) after outcome) : Within d (s, ⟨locals, m⟩) (pushed (kept.VALUE :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨got, found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [global_z, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.some.injEq] at found
  subst found
  rw [List.append_nil] at shape
  rw [pushed_cons, shape]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h
theorem global_put {s : store} {m : moduleinst} {stack : List val} (at_address : m.GLOBALS[x.toNat]? = some address) (at_kept : s.GLOBALS[address]? = some kept)
    (h : Within d (s, ⟨locals, m⟩) (pushed (v :: stack)) (.GLOBAL_SET x :: rest) after outcome) :
    Within d ({ s with GLOBALS := s.GLOBALS.set! address { kept with VALUE := v } }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, put, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [with_global, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.pure_def, Option.some.injEq] at put
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases one_value (List.singleton_inj.mp same)
  subst put
  simpa using h

/-- A text's global gives it. -/
theorem text_ends {s : Memory} {m : moduleinst} {stack : List val} (serves : heap.Serves m places room) (known : (t, x) ∈ places.texts.items) (ready : heap.ready s)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (.GLOBAL_GET x :: rest) after outcome) : ∃ v, heap.text s v t ∧ Within d (s, ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome := by
  obtain ⟨address, kept, at_address, at_kept, is⟩ := serves.texts _ _ known s ready
  obtain ⟨under, held, between, given, shape, ⟨got, found, rfl, rfl, rfl⟩, h⟩ := follows.ends rfl rfl h
  simp only [global_z, at_address, Option.bind_eq_bind, Option.bind_some, at_kept, Option.some.injEq] at found
  subst found
  rw [List.append_nil] at shape
  exact ⟨_, is, by rw [pushed_cons, shape]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h⟩
/-- Two texts are compared by a call. -/
theorem equal_ends {s : Memory} {m : moduleinst} {stack : List val} (serves : heap.Serves m places room) (known : place ∈ places.equal) (short : d ≤ 2 ^ 62) (ready : heap.ready s) (one : heap.text s v a) (two : heap.text s w b)
    (h : Within d (s, ⟨locals, m⟩) (pushed (w :: v :: stack)) (.CALL place :: rest) after outcome) :
    ∃ s' : Memory, heap.Quiet s s' ∧ Within d (s', ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 (a = b))) :: stack)) rest after outcome := by
  obtain ⟨address, at_address, equates⟩ := serves.equal _ known
  rw [show w :: v :: stack = [w, v] ++ stack from rfl, pushed_append] at h
  obtain ⟨_, h⟩ := call_reference at_address h
  obtain ⟨s2, later, h⟩ := equates short ready one two h
  exact ⟨s2, later, by rw [pushed_cons]; exact h⟩

mutual
/-- The same instruction, of those a value's parts are read with and a row is made of. -/
def alike : instr → instr → Bool
  | .LOCAL_GET a, .LOCAL_GET b | .LOCAL_SET a, .LOCAL_SET b | .LOCAL_TEE a, .LOCAL_TEE b | .BR a, .BR b | .BR_IF a, .BR_IF b | .CALL a, .CALL b | .GLOBAL_GET a, .GLOBAL_GET b |
    .STRUCT_NEW a, .STRUCT_NEW b | .ARRAY_NEW_DEFAULT a, .ARRAY_NEW_DEFAULT b | .ARRAY_GET none a, .ARRAY_GET none b | .ARRAY_GET (some .U) a, .ARRAY_GET (some .U) b | .ARRAY_SET a, .ARRAY_SET b | .THROW a, .THROW b => a == b
  | .CONST (.I64 a), .CONST (.I64 b) | .CONST (.I32 a), .CONST (.I32 b) => a == b
  | .BINOP (.inn .I64) (.int a), .BINOP (.inn .I64) (.int b) | .BINOP (.inn .I32) (.int a), .BINOP (.inn .I32) (.int b) => a == b
  | .RELOP (.inn .I64) (.int a), .RELOP (.inn .I64) (.int b) | .RELOP (.inn .I32) (.int a), .RELOP (.inn .I32) (.int b) => a == b
  | .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX a)), _⟩, .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX b)), _⟩ => a == b
  | .REF_TEST ⟨.REF (some .NULL) (.typeuse (._IDX a)), _⟩, .REF_TEST ⟨.REF (some .NULL) (.typeuse (._IDX b)), _⟩ => a == b
  | .STRUCT_GET none x a, .STRUCT_GET none y b | .STRUCT_SET x a, .STRUCT_SET y b | .ARRAY_NEW_DATA x a, .ARRAY_NEW_DATA y b | .ARRAY_COPY x a, .ARRAY_COPY y b => x == y && a == b
  | .IF (._RESULT (some (.numtype (.inn .I32)))) yes no, .IF (._RESULT (some (.numtype (.inn .I32)))) yes' no' => all_alike yes yes' && all_alike no no'
  | .MEMORY_SIZE a, .MEMORY_SIZE b | .MEMORY_GROW a, .MEMORY_GROW b => a == b
  | .LOAD (.inn .I32) none x a, .LOAD (.inn .I32) none y b => x == y && a == b
  | .LOAD (.inn .I32) (some kind) x a, .LOAD (.inn .I32) (some other) y b => (kind, x, a) == (other, y, b)
  | .STORE (.inn .I32) kind x a, .STORE (.inn .I32) other y b => (kind, x, a) == (other, y, b)
  | .IF (._RESULT none) yes no, .IF (._RESULT none) yes' no' => all_alike yes yes' && all_alike no no'
  | .BLOCK (._RESULT none) inside, .BLOCK (._RESULT none) inside' | .LOOP (._RESULT none) inside, .LOOP (._RESULT none) inside' => all_alike inside inside'
  | .IF (._RESULT (some (.numtype (.inn .I64)))) yes no, .IF (._RESULT (some (.numtype (.inn .I64)))) yes' no' => all_alike yes yes' && all_alike no no'
  | .NOP, .NOP | .REF_IS_NULL, .REF_IS_NULL | .DROP, .DROP | .UNREACHABLE, .UNREACHABLE | .RETURN, .RETURN | .ARRAY_LEN, .ARRAY_LEN | .TESTOP (.inn .I32) .EQZ, .TESTOP (.inn .I32) .EQZ |
    .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U), .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U) | .CVTOP (.inn .I32) (.inn .I64) .WRAP, .CVTOP (.inn .I32) (.inn .I64) .WRAP => true
  | _, _ => false
def all_alike : List instr → List instr → Bool
  | [], [] => true
  | one :: more, other :: others => alike one other && all_alike more others
  | _, _ => false
end
mutual
theorem alike_is : ∀ {a b : instr}, alike a b = true → a = b := by
  intro a b h
  unfold alike at h
  split at h <;> first
    | (simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl) | (simp only [beq_iff_eq] at h; subst h; rfl) | (simp only [beq_iff_eq] at h; cases h; rfl) | rfl | cases h; done
    | (simp only [Bool.and_eq_true] at h; rw [all_alike_is h.1, all_alike_is h.2]) | rw [all_alike_is h]
theorem all_alike_is : ∀ {one other : List instr}, all_alike one other = true → one = other
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [all_alike] at h
  | _ :: _, [], h => by simp [all_alike] at h
  | a :: one, b :: other, h => by
    simp only [all_alike, Bool.and_eq_true] at h
    rw [alike_is h.1, all_alike_is h.2]
end

/-- The code after this beginning. -/
def after_code : List instr → List instr → Option (List instr)
  | [], code => some code
  | first :: beginning, next :: code => if alike first next then after_code beginning code else none
  | _, [] => none
/-- What stands there is the beginning, and it is read so before any other code too. -/
theorem after_code_splits : ∀ {beginning code}, after_code beginning code = some rest → code = beginning ++ rest ∧ ∀ more, after_code beginning (beginning ++ more) = some more := by
  intro beginning
  induction beginning with
  | nil => intro code h; cases h; exact ⟨rfl, fun _ => rfl⟩
  | cons first beginning ih =>
    intro code h
    cases code with
    | nil => cases h
    | cons next code =>
      unfold after_code at h
      split at h
      · next same =>
        cases alike_is same
        obtain ⟨rfl, again⟩ := ih h
        exact ⟨rfl, fun more => by simp [after_code, same, again]⟩
      · cases h
theorem after_code_is (h : after_code beginning code = some rest) : code = beginning ++ rest := (after_code_splits h).1

/-! ### The code -/

/-- The code that reads a part, from the code that reads the value. -/
def part_code (path : List instr) (place : typeidx) (at_ : Nat) : List instr :=
  path ++ [.REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX place)), rfl⟩, .STRUCT_GET none place (UInt32.ofNat (at_ + 1))]

/-- It fits every value. -/
def _root_.Language.Forms.Pattern.fits_any : Pattern → Bool | .any | .name _ => true | _ => false

/-- The test that a value is of a case: it is there and has the case's tag; `root` is the type every enum's struct is below. -/
def case_test (root : typeidx) (path : List instr) (tag : u32) : List instr :=
  path ++ [.REF_IS_NULL, .IF (._RESULT (some (.numtype (.inn .I32)))) [.CONST (.I32 0)] (path ++ [.STRUCT_GET none root 0, .CONST (.I32 tag), .RELOP (.inn .I32) (.int .EQ)])]

/-- The type of what is there, where an enum's value may be missing. -/
def Ty.there : Ty → Ty | .optional (.enum name) => .enum name | type => type
theorem Stands.when_there {type : Ty} (h : Stands heap s type value [v]) (is : type.there = .enum key) : (value = .nothing ∧ v = .ref .REF_NULL_ADDR) ∨ Stands heap s (.enum key) value [v] := by
  unfold Ty.there at is
  split at is
  · cases is
    cases h with
    | absent => exact .inl ⟨rfl, rfl⟩
    | boxed _ _ _ plain => rcases plain with e | e <;> cases e
    | present _ inner => exact .inr inner
  · subst is; exact .inr h

mutual
/-- The test whether the value this code reads fits; none for a pattern whose test is not read yet. -/
def tested (m : Places) : Pattern → Ty → List instr → Option (List instr)
  | .case word parts, type, path => match m.cases.lookup word with
    | some shape => if type.there = .enum shape.enum ∧ parts.length = shape.parts.length then
        match all_tested m parts shape.parts path shape.place 0 with
        | some more => some (case_test m.root path shape.tag ++ more)
        | none => none
      else none
    | none => none
  | .number n, .int, path => let word := UInt64.ofInt n
    if word.toBitVec.toInt = n ∧ Small n then some (path ++ [.CONST (.I64 word), .RELOP (.inn .I64) (.int .EQ)]) else none
  | .truth yes, .truth, path => some (path ++ [.CONST (.I32 (boolToU32 yes)), .RELOP (.inn .I32) (.int .EQ)])
  | .text t, .text, path => match m.texts.lookup t, m.equal with
    | some x, place :: _ => some (path ++ [.GLOBAL_GET x, .CALL place])
    | _, _ => none
  | _, _, _ => none
/-- After a test, the tests of the parts, each run where all before it fit. -/
def all_tested (m : Places) : List Pattern → List Ty → List instr → typeidx → Nat → Option (List instr)
  | pattern :: patterns, type :: types, path, place, at_ =>
    match all_tested m patterns types path place (at_ + 1) with
    | some more => if pattern.fits_any then some more else match tested m pattern type (part_code path place at_) with
      | some test => some (.IF (._RESULT (some (.numtype (.inn .I32)))) test [.CONST (.I32 0)] :: more)
      | none => none
    | none => none
  | _, _, _, _, _ => some []
end

mutual
/-- The code read as one that binds the pattern's names, each to a local other than the subject's: the names known then, and the code after. -/
def opened (cases : Table Shape) (size : Nat) (subject : localidx) : Pattern → Ty → List instr → Slots → List instr → Option (Slots × List instr)
  | .name key, type, path, slots, code => match after_code path code with
    | some (.LOCAL_TEE place :: .DROP :: rest) =>
      if type ≠ .nothing ∧ place ≠ subject ∧ slots.free place (.own key) ∧ place.toNat < size ∧ (slots.lookup (.own key) = none ∨ slots.lookup (.own key) = some (place, type)) then
        some ((key, place, type) :: slots, rest) else none
    | _ => none
  | .case word parts, type, path, slots, code => match cases.lookup word with
    | some shape => if type.there = .enum shape.enum then all_opened cases size subject parts shape.parts path shape.place 0 slots code else none
    | none => none
  | _, _, _, slots, code => some (slots, code)
def all_opened (cases : Table Shape) (size : Nat) (subject : localidx) : List Pattern → List Ty → List instr → typeidx → Nat → Slots → List instr → Option (Slots × List instr)
  | pattern :: patterns, type :: types, path, place, at_, slots, code => match opened cases size subject pattern type (part_code path place at_) slots code with
    | some (slots, code) => all_opened cases size subject patterns types path place (at_ + 1) slots code
    | none => none
  | _, _, _, _, _, slots, code => some (slots, code)
end

/-! ### What it does -/

/-- A reference is of the type a place of the module names, where that is its own. -/
theorem known_ref {null : Option Null} {r : ref_} {s : store} {m : moduleinst} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (has : Ref_ok s r (.REF none (.typeuse (.deftype type)))) :
    Ref_ok s r (inst_reftype m (.REF null (.typeuse (._IDX place)))) := by
  have found : inst_reftype m (.REF null (.typeuse (._IDX place))) = .REF null (.typeuse (.deftype type)) := by
    simp only [inst_reftype, subst_all_reftype, subst_reftype, subst_heaptype, subst_typeuse, typeuse.toTypevar?]
    have inside := (Array.getElem?_eq_some_iff.mp typed).1
    rw [subst_typevar_idxVars_hit place _ _ (by simpa [types_as_typeuses] using inside) (Nat.le_refl _)]
    simp [types_as_typeuses, getElem!_def, typed]
  rw [found]
  cases null with
  | none => exact has
  | some null => cases null; exact Ref_ok.sub has (.null .refl) (.mk (.typeuse (.deftype valid)))
/-- A cast to the type a reference has gives the reference. -/
theorem cast_keeps {null : Option Null} {r : ref_} {s : Memory} {m : moduleinst} {stack : List val} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (plain : instr_is_ref (val_to_instr (.ref r)) = some r)
    (has : Ref_ok s r (.REF none (.typeuse (.deftype type)))) (h : Within d (s, ⟨locals, m⟩) (pushed (.ref r :: stack)) (.REF_CAST ⟨.REF null (.typeuse (._IDX place)), rfl⟩ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (.ref r :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases plain.symm.trans is
  rcases more with rfl | ⟨no, _⟩
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h
  · exact absurd (known_ref typed valid has) no
theorem cast_ends {null : Option Null} {s : Memory} {m : moduleinst} {stack : List val} (typed : m.TYPES[place.toNat]? = some type) (valid : Deftype_ok {} type) (there : s.STRUCTS[address]? = some ⟨type, fields⟩)
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_CAST ⟨.REF null (.typeuse (._IDX place)), rfl⟩ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome :=
  cast_keeps typed valid rfl (.struct_ (by rw [there]; rfl)) h

/-- A field of a struct is read as it was put there. -/
theorem get_ends {s : Memory} {m : moduleinst} {stack : List val} (there : s.STRUCTS[address]? = some ⟨type, fields⟩) (is : fields[at_.toNat]? = some (.val v))
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.STRUCT_GET none place at_ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨rfl, ⟨rfl, _⟩ | ⟨address', kept, as, field, value, rfl, there', is', gives, rfl⟩⟩, h⟩ := follows.ends rfl rfl h
  · rw [pushed_cons] at shape; cases (List.append_inj' shape rfl).2
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases there.symm.trans there'
  cases is.symm.trans is'
  obtain rfl : v = value := by cases as <;> simp [unpackfield_] at gives; exact gives
  rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h

/-- The null test of a struct says no. -/
theorem present_ends {s : Memory} {m : moduleinst} {stack : List val}
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_IS_NULL :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 0) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨no, _⟩ | ⟨_, rfl⟩
  · cases no
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val (number (.I32 0))) values_nil) h

/-- The null test of no reference says yes. -/
theorem absent_ends {z : state} {stack : List val} (h : Within d z (pushed (.ref .REF_NULL_ADDR :: stack)) (.REF_IS_NULL :: rest) after outcome) :
    Within d z (pushed (number (.I32 1) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨_, rfl⟩ | ⟨no, _⟩
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val (number (.I32 1))) values_nil) h
  · exact absurd rfl no
/-- Two references are one where their addresses are. -/
theorem identity_ends {s : Memory} {m : moduleinst} {stack : List val} {one two : ref_} {equal : Bool} (told : equal = true ↔ one = two)
    (h : Within d (s, ⟨locals, m⟩) (pushed (.ref two :: .ref one :: stack)) (.REF_EQ :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 equal)) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨_, _, r, r', rfl, is_r, is_r', rfl, which⟩, goes⟩ := follows.ends rfl rfl h
  rw [pushed_cons, pushed_cons, List.append_assoc] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  have itself : ∀ r : ref_, instr_is_ref (val_to_instr (.ref r)) = some r := fun r => by cases r <;> rfl
  rw [itself] at is_r is_r'
  cases is_r
  cases is_r'
  rw [pushed_cons]
  rcases which with ⟨same, rfl⟩ | ⟨apart, rfl⟩
  · cases told.mpr same
    simpa [boolToU32] using values_within (values_cons (val_to_instr_is_val (number (.I32 1))) values_nil) goes
  · cases equal with | true => exact absurd (told.mp rfl) apart | false => ?_
    simpa [boolToU32] using values_within (values_cons (val_to_instr_is_val (number (.I32 0))) values_nil) goes
/-- What must be there traps where it is missing. -/
theorem missing_traps {z : state} {stack : List val} (h : Within d z (pushed (.ref .REF_NULL_ADDR :: stack)) (.REF_AS_NON_NULL :: rest) after outcome) : after = z ∧ outcome = .trap := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨_, rfl⟩ | ⟨no, _⟩
  · exact ends_trap h
  · exact absurd rfl no
theorem there_ends {z : state} {stack : List val} (h : Within d z (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) (.REF_AS_NON_NULL :: rest) after outcome) :
    Within d z (pushed (.ref (.REF_STRUCT_ADDR address) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨value, r, rfl, is, rfl, more⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  cases is
  rcases more with ⟨no, _⟩ | ⟨_, rfl⟩
  · cases no
  · rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val (.ref (.REF_STRUCT_ADDR address))) values_nil) h

/-- This code puts this value on the stack, in this store and every later one, wherever the subject's local holds the subject. -/
def Fetches (heap : Heap functions) (s : Memory) (m : moduleinst) (subject : localidx) (whole : val) (path : List instr) (v : val) : Prop :=
  ∀ {s' locals d stack rest after outcome}, heap.Later s s' → At locals subject whole → Within d (s', ⟨locals, m⟩) (pushed stack) (path ++ rest) after outcome →
    Within d (s', ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome

theorem fetches_subject : Fetches heap s m subject whole [.LOCAL_GET subject] whole := fun _ there h =>
  straight_ends (code := [.LOCAL_GET _]) (by rw [straight_get there]; rfl) h

theorem Fetches.later (fetch : Fetches heap s m subject whole path v) (later : heap.Later s s') : Fetches heap s' m subject whole path v := fun more => fetch (later.trans more)

/-- A value of an enum: its case, its struct, and its parts there. -/
theorem Stands.of_case (h : Stands heap s (.enum enum) value [v]) : ∃ (word : String) (made : Shape) (type : deftype) (address : structaddr) (parts : List Value) (vs : List val), value = .case word parts ∧ v = .ref (.REF_STRUCT_ADDR address) ∧
    heap.cases.lookup word = some made ∧ made.enum = enum ∧ heap.types made.place = some type ∧
    s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩ ∧ parts.length = made.parts.length ∧ vs.length = made.parts.length ∧
    ∀ (i : Nat) type part v, made.parts[i]? = some type → parts[i]? = some part → vs[i]? = some v → Stands heap s type part [v] := by
  cases h with | case a b c d e f => exact ⟨_, _, _, _, _, _, rfl, rfl, a, rfl, b, c, d, e, f⟩

theorem fetches_part {made : Shape} {vs : List val} (typed : heap.Typed m) (fetch : Fetches heap s m subject whole path (.ref (.REF_STRUCT_ADDR address))) (known : heap.cases.lookup word = some made)
    (type_is : heap.types made.place = some type) (there : s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 made.tag)) :: vs.map .val).toArray⟩) (few : i + 1 < 2 ^ 32) (is : vs[i]? = some v) :
    Fetches heap s m subject whole (part_code path made.place i) v := by
  intro s' locals d stack rest after outcome later at_ h
  have there := later.2.2.2.1 _ _ there ⟨_, Heap.case_frozen known, type_is⟩
  obtain ⟨_, same, its, valid, _⟩ := typed _ _ _ (.inl ⟨known, rfl⟩)
  cases type_is.symm.trans same
  rw [part_code, List.append_assoc] at h
  refine get_ends there ?_ (cast_ends its valid there (fetch later at_ h))
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few]
  simp [is]

/-- No two cases have one tag. -/
def Heap.Tagged (heap : Heap functions) : Prop := ∀ (one other : String) (made made' : Shape), heap.cases.lookup one = some made → heap.cases.lookup other = some made' → made.tag = made'.tag → one = other

theorem truths (h : Within d z (pushed stack) (pushed [v] ++ rest) after outcome) : Within d z (pushed (v :: stack)) rest after outcome := by
  rw [pushed_cons]; exact values_within (values_cons (val_to_instr_is_val _) values_nil) h

/-- What a test leaves: whether the value fits. -/
theorem case_test_ends {s : Memory} {m : moduleinst} {stack : List val} (ready : heap.ready s) (fetch : Fetches heap s m subject whole path (.ref (.REF_STRUCT_ADDR address))) (there : s.STRUCTS[address]? = some ⟨type, (.val (number (.I32 has)) :: more).toArray⟩)
    (at_ : At locals subject whole) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (case_test root path asked ++ rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 (has == asked))) :: stack)) rest after outcome := by
  rw [case_test, List.append_assoc] at h
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends (present_ends (fetch (.same ready) at_ h))
  simp only [ite_true] at body
  have body := get_ends there (at_ := 0) (v := number (.I32 has)) (by simp) (fetch (stack := []) (.same ready) at_ (by simpa using body))
  have body := straight_ends (code := [.CONST (.I32 asked), .RELOP (.inn .I32) (.int .EQ)]) (stack' := [number (.I32 (boolToU32 (has == asked)))]) (rest := []) (locals' := locals) rfl body
  obtain ⟨rfl, rfl⟩ := ends_done body
  cases leaves
  exact truths (by simpa using h)

theorem case_test_absent {s : Memory} {m : moduleinst} {stack : List val} (ready : heap.ready s) (fetch : Fetches heap s m subject whole path (.ref .REF_NULL_ADDR))
    (at_ : At locals subject whole) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (case_test root path asked ++ rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 false)) :: stack)) rest after outcome := by
  rw [case_test, List.append_assoc] at h
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends (absent_ends (fetch (.same ready) at_ h))
  have body : Within d (s, ⟨locals, m⟩) (pushed []) ([.CONST (.I32 0)] ++ []) between inside := by simpa using body
  obtain ⟨rfl, rfl⟩ := ends_done (straight_ends (stack' := [number (.I32 0)]) (locals' := locals) rfl body)
  cases leaves
  exact truths (by simpa [boolToU32] using h)

mutual
theorem tested_ends (serves : heap.Serves m places room) (tagged : heap.Tagged) : ∀ (pattern : Pattern) {type path test value v} {locals : Locals} {d stack rest after outcome}, tested places pattern type path = some test → d ≤ 2 ^ 62 → heap.ready s →
    Stands heap s type value [v] → Fetches heap s m subject whole path v → At locals subject whole → Within d (s, ⟨locals, m⟩) (pushed stack) (test ++ rest) after outcome →
    ∃ s' : Memory, heap.Quiet s s' ∧ Within d (s', ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 (pattern.held value).isSome)) :: stack)) rest after outcome
  | .case word patterns, type, path, test, value, v, locals, d, stack, rest, after, outcome, is, short, ready, stands, fetch, at_, h => by
    unfold tested at is
    rw [serves.cases] at is
    split at is <;> try cases is
    next asked known =>
    split at is <;> try cases is
    next right =>
    obtain ⟨its, count⟩ := right
    split at is <;> cases is
    next more parts_is =>
    rw [List.append_assoc] at h
    rcases stands.when_there its with ⟨rfl, rfl⟩ | stands
    · have := all_tested_ends serves tagged patterns parts_is count short ready (values := []) (yes := false) nofun at_ (case_test_absent ready fetch at_ h)
      simpa [Pattern.held] using this
    obtain ⟨found, made, kind, address, parts, vs, rfl, rfl, known', enum, type_is, there, parts_count, vs_count, stand⟩ := stands.of_case
    have h := case_test_ends ready fetch there at_ h
    have same : (made.tag == asked.tag) = decide (found = word) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨tagged _ _ _ _ known' known, fun e => by subst e; cases known.symm.trans known'; rfl⟩
    rw [same] at h
    have := all_tested_ends serves tagged patterns parts_is count short ready (values := parts) (fun yes => by
      simp only [decide_eq_true_eq] at yes; subst yes
      cases known.symm.trans known'
      refine ⟨parts_count, fun i type part one two => ?_⟩
      have inside : i < asked.parts.length := (List.getElem?_eq_some_iff.mp one).1
      obtain ⟨_, _, _, _, few⟩ := serves.typed _ _ _ (.inl ⟨known, rfl⟩)
      have three : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
      exact ⟨_, stand i _ _ _ one two three, by rw [Nat.zero_add]; exact fetches_part serves.typed fetch known type_is there (by omega) three⟩) at_ h
    rw [Pattern.held]
    by_cases yes : found = word <;> simpa [yes] using this
  | .number n, type, path, test, value, v, locals, d, stack, rest, after, outcome, is, short, ready, stands, fetch, at_, h => by
    cases type <;> simp only [tested] at is <;> try cases is
    split at is <;> cases is
    next right =>
    rw [List.append_assoc] at h
    refine ⟨s, .same ready, ?_⟩
    have right_word := (heap.small ready (by rw [right.1]; exact right.2)).mpr right.1
    cases stands with
    | @bare a word is large =>
      have h := straight_ends (stack' := number (.I32 (boolToU32 (word == UInt64.ofInt n))) :: stack) (locals' := locals) (code := [.CONST (.I64 _), .RELOP (.inn .I64) (.int .EQ)]) rfl (fetch (.same ready) at_ h)
      have same : (word == UInt64.ofInt n) = false := beq_eq_false_iff_ne.mpr fun same => large (by rw [← is, same, right.1]; exact right.2)
      rw [same] at h
      have none : (Pattern.number n).held (.bare a) = none := rfl
      rw [none]; simpa using h
    | @int word a holds =>
    have h := straight_ends (stack' := number (.I32 (boolToU32 (word == UInt64.ofInt n))) :: stack) (locals' := locals) (code := [.CONST (.I64 _), .RELOP (.inn .I64) (.int .EQ)]) rfl (fetch (.same ready) at_ h)
    have same : (word == UInt64.ofInt n) = decide (a = n) := by
      rw [Bool.eq_iff_iff]; simpa using heap.one_word ready holds right_word
    rw [same] at h
    rw [Pattern.held]; by_cases yes : a = n <;> simpa [yes] using h
  | .truth yes, type, path, test, value, v, locals, d, stack, rest, after, outcome, is, short, ready, stands, fetch, at_, h => by
    cases type <;> simp only [tested] at is <;> cases is
    rw [List.append_assoc] at h
    cases stands with | @truth a =>
    refine ⟨s, .same ready, ?_⟩
    have h := straight_ends (stack' := number (.I32 (boolToU32 (boolToU32 a == boolToU32 yes))) :: stack) (locals' := locals) (code := [.CONST (.I32 _), .RELOP (.inn .I32) (.int .EQ)]) rfl (fetch (.same ready) at_ h)
    rw [Pattern.held]; cases a <;> cases yes <;> simpa [boolToU32] using h
  | .text t, type, path, test, value, v, locals, d, stack, rest, after, outcome, is, short, ready, stands, fetch, at_, h => by
    cases type <;> simp only [tested] at is <;> try cases is
    split at is <;> cases is
    next text_is equal_is =>
    rw [List.append_assoc] at h
    cases stands with | @text _ a holds =>
    obtain ⟨w, there, h⟩ := text_ends serves (Table.mem text_is) ready (fetch (.same ready) at_ h)
    obtain ⟨s', later, h⟩ := equal_ends serves (equal_is ▸ List.mem_cons_self) short ready holds there h
    refine ⟨s', later, ?_⟩
    rw [Pattern.held]; by_cases yes : a = t <;> simpa [yes] using h
  | .any, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _, _ | .name _, _, _, _, _, _, _, _, _, _, _, _, is, _, _, _, _, _, _ => by simp [tested] at is
theorem all_tested_ends (serves : heap.Serves m places room) (tagged : heap.Tagged) : ∀ (patterns : List Pattern) {types path place i more} {values : List Value} {yes : Bool} {locals : Locals} {d stack rest after outcome},
    all_tested places patterns types path place i = some more → patterns.length = types.length → d ≤ 2 ^ 62 → heap.ready s →
    (yes = true → values.length = types.length ∧ ∀ (n : Nat) type part, types[n]? = some type → values[n]? = some part → ∃ v, Stands heap s type part [v] ∧ Fetches heap s m subject whole (part_code path place (i + n)) v) →
    At locals subject whole → Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 yes)) :: stack)) (more ++ rest) after outcome →
    ∃ s' : Memory, heap.Quiet s s' ∧ Within d (s', ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 (yes && (Pattern.allHeld patterns values).isSome))) :: stack)) rest after outcome
  | [], types, path, place, i, more, values, yes, locals, d, stack, rest, after, outcome, is, count, short, ready, parts, at_, h => by
    refine ⟨s, .same ready, ?_⟩
    simp only [all_tested, Option.some.injEq] at is; subst is
    cases yes with
    | false => simpa using h
    | true =>
      cases types with
      | cons => simp at count
      | nil => cases values with
        | nil => simpa [Pattern.allHeld] using h
        | cons => have := (parts rfl).1; simp at this
  | pattern :: patterns, [], _, _, _, _, _, _, _, _, _, _, _, _, _, count, _, _, _, _, _ => by simp at count
  | pattern :: patterns, type :: types, path, place, i, more, values, yes, locals, d, stack, rest, after, outcome, is, count, short, ready, parts, at_, h => by
    unfold all_tested at is
    split at is <;> try cases is
    next others others_are =>
    /- the first part's own test, where all before it fit -/
    obtain ⟨first, s1, first_is, later1, h⟩ : ∃ (first : Bool) (s1 : Memory), (yes = true → ∀ part more', values = part :: more' → first = (pattern.held part).isSome) ∧ heap.Quiet s s1 ∧
        Within d (s1, ⟨locals, m⟩) (pushed (number (.I32 (boolToU32 (yes && first))) :: stack)) (others ++ rest) after outcome := by
      split at is
      · next any => cases is; exact ⟨true, s, fun _ part _ _ => by cases pattern <;> simp_all [Pattern.fits_any, Pattern.held], .same ready, by simpa using h⟩
      · split at is <;> cases is
        next test test_is =>
        obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
        cases yes with
        | false =>
          have body : Within d (s, ⟨locals, m⟩) (pushed []) ([.CONST (.I32 0)] ++ []) between inside := by simpa [boolToU32] using body
          obtain ⟨rfl, rfl⟩ := ends_done (straight_ends (stack' := [number (.I32 0)]) (locals' := locals) rfl body)
          cases leaves
          exact ⟨true, s, nofun, .same ready, truths (by simpa [boolToU32] using h)⟩
        | true =>
          obtain ⟨size, parts⟩ := parts rfl
          cases values with
          | nil => simp at size
          | cons part values =>
            obtain ⟨v, stands, fetch⟩ := parts 0 type part rfl rfl
            have body : Within d (s, ⟨locals, m⟩) (pushed []) (test ++ []) between inside := by simpa [boolToU32] using body
            obtain ⟨s1, later1, body⟩ := tested_ends serves tagged pattern test_is short ready stands fetch at_ body
            obtain ⟨rfl, rfl⟩ := ends_done body
            cases leaves
            exact ⟨_, s1, fun _ _ _ e => by cases e; rfl, later1, truths (by simpa using h)⟩
    obtain ⟨s2, later2, this⟩ := all_tested_ends serves tagged patterns (values := values.drop 1) others_are (by simpa using count) short later1.later.1 (fun both => by
      simp only [Bool.and_eq_true] at both
      obtain ⟨size, parts⟩ := parts both.1
      refine ⟨by simp [size], fun n type' part one two => ?_⟩
      have := parts (n + 1) type' part (by simpa using one) (by simpa [Nat.add_comm] using two)
      rw [show i + (n + 1) = i + 1 + n by omega] at this
      obtain ⟨v, stands, fetch⟩ := this
      exact ⟨v, stands.later later1.later, fetch.later later1.later⟩) at_ h
    refine ⟨s2, later1.trans later2, ?_⟩
    cases yes with
    | false => simpa using this
    | true => cases values with
      | nil => have := (parts rfl).1; simp at this
      | cons part values =>
        rw [first_is rfl _ _ rfl] at this
        rw [Pattern.allHeld]
        cases one : pattern.held part <;> cases two : Pattern.allHeld patterns values <;> simpa [one, two] using this
end

theorem held_all (first more : List (String × Value)) (state : State) : state.hold (first ++ more) = (state.hold first).hold more := by
  simp [State.hold, List.foldl_append]

/-- After the names are bound each holds its part, every name known before holds what it held, and so does the subject's local. -/
def Opened (heap : Heap functions) (pins : Pins) (size : Nat) (s : Memory) (m : moduleinst) (subject : localidx) (whole : val) (slots : Slots) (state : State) (d : Nat) (stack : List val) (rest : List instr) (after : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  ∃ locals, At locals subject whole ∧ Good heap pins size slots state s locals ∧ Within d (s, ⟨locals, m⟩) (pushed stack) rest after outcome

/-- A literal, or a pattern that asks nothing, binds no name. -/
theorem holds_nothing {pattern : Pattern} (no_name : ∀ key, pattern ≠ .name key) (no_case : ∀ word parts, pattern ≠ .case word parts) (h : pattern.held value = some held) : held = [] := by
  unfold Pattern.held at h
  split at h <;> simp_all

mutual
theorem opened_ends (ready : heap.ready s) (typed : heap.Typed m) : ∀ (pattern : Pattern) {type path slots code slots' code' value held v} {state : State} {locals : Locals} {d stack rest after outcome},
    opened heap.cases size subject pattern type path slots code = some (slots', code') → pattern.held value = some held →
    Stands heap s type value [v] → Fetches heap s m subject whole path v → At locals subject whole → Good heap pins size slots state s locals →
    Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome → Opened heap pins size s m subject whole slots' (state.hold held) d stack (code' ++ rest) after outcome
  | .case word patterns, type, path, slots, code, slots', code', value, held, v, state, locals, d, stack, rest, after, outcome, is, holds, stands, fetch, at_, good, h => by
    unfold opened at is
    split at is <;> try cases is
    next asked known =>
    split at is <;> try cases is
    next right =>
    rcases stands.when_there right with ⟨rfl, rfl⟩ | stands
    · simp [Pattern.held] at holds
    obtain ⟨found, made, kind, address, parts, vs, rfl, rfl, known', enum, type_is, there, parts_count, vs_count, stand⟩ := stands.of_case
    unfold Pattern.held at holds
    split at holds <;> try cases holds
    next same =>
    subst same
    cases known.symm.trans known'
    refine all_opened_ends ready typed patterns is holds parts_count (fun i type part one two => ?_) at_ good h
    have inside : i < asked.parts.length := (List.getElem?_eq_some_iff.mp one).1
    obtain ⟨_, _, _, _, few⟩ := typed _ _ _ (.inl ⟨known, rfl⟩)
    have three : vs[i]? = some vs[i] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, stand i _ _ _ one two three, by rw [Nat.zero_add]; exact fetches_part typed fetch known type_is there (by omega) three⟩
  | .name key, type, path, slots, code, slots', code', value, held, v, state, locals, d, stack, rest, after, outcome, is, holds, stands, fetch, at_, good, h => by
    unfold opened at is
    split at is <;> try cases is
    next place rest' read =>
    split at is <;> cases is
    next right =>
    obtain ⟨_, other, free, inside, _⟩ := right
    simp only [Pattern.held, Option.some.injEq] at holds; subst holds
    rw [after_code_is read, List.append_assoc] at h
    have h := straight_ends (code := [.LOCAL_TEE place, .DROP]) (locals' := locals.set! place.toNat (some v)) (stack' := stack) (by simp [straight, good.size_is, inside]) (fetch (.same ready) at_ h)
    exact ⟨_, at_other (Ne.symm other) at_, good.write free inside stands, h⟩
  | .any, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, holds, _, _, at_, good, h
  | .number _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, holds, _, _, at_, good, h
  | .truth _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, holds, _, _, at_, good, h
  | .text _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, is, holds, _, _, at_, good, h => by
    cases is
    rw [holds_nothing (by simp) (by simp) holds]
    exact ⟨_, at_, good, h⟩
theorem all_opened_ends (ready : heap.ready s) (typed : heap.Typed m) : ∀ (patterns : List Pattern) {types path place i slots code slots' code' held} {values : List Value} {state : State} {locals : Locals} {d stack rest after outcome},
    all_opened heap.cases size subject patterns types path place i slots code = some (slots', code') → Pattern.allHeld patterns values = some held → values.length = types.length →
    (∀ (n : Nat) type part, types[n]? = some type → values[n]? = some part → ∃ v, Stands heap s type part [v] ∧ Fetches heap s m subject whole (part_code path place (i + n)) v) →
    At locals subject whole → Good heap pins size slots state s locals →
    Within d (s, ⟨locals, m⟩) (pushed stack) (code ++ rest) after outcome → Opened heap pins size s m subject whole slots' (state.hold held) d stack (code' ++ rest) after outcome
  | [], types, path, place, i, slots, code, slots', code', held, values, state, locals, d, stack, rest, after, outcome, is, holds, count, parts, at_, good, h => by
    cases values <;> simp [Pattern.allHeld] at holds
    subst holds
    simp only [all_opened, Option.some.injEq, Prod.mk.injEq] at is
    obtain ⟨rfl, rfl⟩ := is
    exact ⟨_, at_, good, h⟩
  | pattern :: patterns, types, path, place, i, slots, code, slots', code', held, values, state, locals, d, stack, rest, after, outcome, is, holds, count, parts, at_, good, h => by
    cases values with
    | nil => simp [Pattern.allHeld] at holds
    | cons part values =>
    cases types with
    | nil => simp at count
    | cons type types =>
    unfold Pattern.allHeld at holds
    split at holds <;> cases holds
    next first more first_is more_is =>
    unfold all_opened at is
    split at is <;> try cases is
    next slots1 code1 one =>
    obtain ⟨v, stands, fetch⟩ := parts 0 type part rfl rfl
    obtain ⟨locals1, at1, good1, h⟩ := opened_ends ready typed pattern one first_is stands fetch at_ good h
    rw [held_all]
    refine all_opened_ends ready typed patterns is more_is (by simpa using count) (fun n type' part one two => ?_) at1 good1 h
    have := parts (n + 1) type' part (by simpa using one) (by simpa using two)
    rwa [show i + (n + 1) = i + 1 + n by omega] at this
end

mutual
/-- The names known before the binding are known after it, each at its place. -/
theorem opened_grows : ∀ (pattern : Pattern) {type path slots code slots' code'}, opened cases size subject pattern type path slots code = some (slots', code') →
    ∀ {key entry}, slots.lookup key = some entry → slots'.lookup key = some entry
  | .case word patterns, type, path, slots, code, slots', code', is => by
    unfold opened at is
    split at is <;> try cases is
    split at is <;> try cases is
    exact all_opened_grows patterns is
  | .name name, type, path, slots, code, slots', code', is => by
    unfold opened at is
    split at is <;> try cases is
    split at is <;> cases is
    rename_i right _
    exact lookup_grows right.2.2.2.2
  | .any, _, _, _, _, _, _, is | .number _, _, _, _, _, _, _, is | .truth _, _, _, _, _, _, _, is | .text _, _, _, _, _, _, _, is => by
    cases is; exact id
theorem all_opened_grows : ∀ (patterns : List Pattern) {types path place i slots code slots' code'}, all_opened cases size subject patterns types path place i slots code = some (slots', code') →
    ∀ {key entry}, slots.lookup key = some entry → slots'.lookup key = some entry
  | [], _, _, _, _, _, _, _, _, is => by simp only [all_opened, Option.some.injEq, Prod.mk.injEq] at is; obtain ⟨rfl, rfl⟩ := is; exact id
  | _ :: _, [], _, _, _, _, _, _, _, is => by simp only [all_opened, Option.some.injEq, Prod.mk.injEq] at is; obtain ⟨rfl, rfl⟩ := is; exact id
  | pattern :: patterns, type :: types, _, _, _, _, _, _, _, is => by
    unfold all_opened at is
    split at is <;> try cases is
    next one => exact fun h => all_opened_grows patterns is (opened_grows pattern one h)
end

/-- The cases every value of which fits this pattern. -/
def takes_all (cases : Table Shape) : Pattern → List String
  | .case word parts => match cases.lookup word with
    | some made => if parts.length = made.parts.length ∧ parts.all Pattern.fits_any then [word] else []
    | none => []
  | _ => []
/-- Every value of the type fits this pattern, or is of a case an arm before it took. -/
def covers (cases : Table Shape) (taken : List String) (pattern : Pattern) : Ty → Bool
  | .enum name => pattern.fits_any || cases.items.all fun entry => entry.2.enum != name || (takes_all cases pattern ++ taken).contains entry.1
  | _ => pattern.fits_any

theorem any_holds {pattern : Pattern} (h : pattern.fits_any = true) : (pattern.held value).isSome := by
  cases pattern <;> simp_all [Pattern.fits_any, Pattern.held]
theorem all_any_hold : ∀ {patterns : List Pattern} {values : List Value}, patterns.all Pattern.fits_any → patterns.length = values.length → (Pattern.allHeld patterns values).isSome
  | [], [], _, _ => rfl
  | pattern :: patterns, value :: values, any, size => by
    simp only [List.all_cons, Bool.and_eq_true] at any
    obtain ⟨one, one_is⟩ := Option.isSome_iff_exists.mp (any_holds (value := value) any.1)
    obtain ⟨more, more_is⟩ := Option.isSome_iff_exists.mp (all_any_hold (values := values) any.2 (by simpa using size))
    simp [Pattern.allHeld, one_is, more_is]
/-- A value of a case the pattern takes whole fits it. -/
theorem taken_holds {pattern : Pattern} (known_type : type ≠ .any) (stands : Stands heap s type (.case word parts) [v]) (h : word ∈ takes_all heap.cases pattern) : (pattern.held (.case word parts)).isSome := by
  unfold takes_all at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  next known =>
  obtain ⟨right, rfl⟩ := h
  cases stands with
  | boxed _ _ _ plain inner => rcases plain with rfl | rfl <;> cases inner
  | narrow is => exact is.elim
  | any_there => exact absurd rfl known_type
  | present refers inner => cases inner with
    | present | boxed | narrow | any_there => cases refers
    | case known' _ _ count => exact all_there known known' count ⟨right.1, List.all_eq_true.mpr right.2⟩
  | case known' _ _ count => exact all_there known known' count ⟨right.1, List.all_eq_true.mpr right.2⟩
where
  all_there {made made' : Shape} {parts : List Value} {patterns : List Pattern} {word : String} (known : heap.cases.lookup word = some made) (known' : heap.cases.lookup word = some made') (count : parts.length = made'.parts.length)
      (right : patterns.length = made.parts.length ∧ patterns.all Pattern.fits_any = true) : ((Pattern.case word patterns).held (.case word parts)).isSome := by
    cases known.symm.trans known'
    simp only [Pattern.held, ite_true]
    exact all_any_hold right.2 (right.1.trans count.symm)
theorem covers_holds {pattern : Pattern} (stands : Stands heap s type value [v]) (covered : covers heap.cases taken pattern type = true) (left : ∀ word ∈ taken, ∀ parts, value ≠ .case word parts) :
    (pattern.held value).isSome := by
  unfold covers at covered
  split at covered
  · rcases Bool.or_eq_true _ _ ▸ covered with any | all
    · exact any_holds any
    · obtain ⟨word, made, _, _, parts, _, rfl, _, known, rfl, _⟩ := stands.of_case
      have := List.all_eq_true.mp all _ (Table.mem known)
      simp only [bne_self_eq_false, Bool.false_or, List.contains_iff_mem, List.mem_append] at this
      rcases this with here | before
      · exact taken_holds (fun is => by cases is) stands here
      · exact absurd rfl (left _ before parts)
  · exact any_holds covered

mutual
/-- The code that binds is a beginning, read the same before any other code. -/
theorem opened_splits : ∀ (pattern : Pattern) {type path slots code slots' rest}, opened cases size subject pattern type path slots code = some (slots', rest) →
    ∃ binds, code = binds ++ rest ∧ ∀ more, opened cases size subject pattern type path slots (binds ++ more) = some (slots', more)
  | .case word patterns, type, path, slots, code, slots', rest, is => by
    unfold opened at is
    split at is <;> try cases is
    next known =>
    split at is <;> try cases is
    next right =>
    obtain ⟨binds, split, again⟩ := all_opened_splits patterns is
    exact ⟨binds, split, fun more => by simp only [opened, known, right, ite_true]; exact again more⟩
  | .name name, type, path, slots, code, slots', rest, is => by
    unfold opened at is
    split at is <;> try cases is
    next place _ read =>
    split at is <;> cases is
    next right =>
    obtain ⟨split, again⟩ := after_code_splits read
    exact ⟨path ++ [.LOCAL_TEE place, .DROP], by simp [split], fun more => by
      simp only [opened, List.append_assoc, List.cons_append, List.nil_append, again]; exact ite_eq_left right⟩
  | .any, _, _, _, _, _, _, is | .number _, _, _, _, _, _, _, is | .truth _, _, _, _, _, _, _, is | .text _, _, _, _, _, _, _, is => by
    cases is; exact ⟨[], rfl, fun more => by simp [opened]⟩
theorem all_opened_splits : ∀ (patterns : List Pattern) {types path place i slots code slots' rest}, all_opened cases size subject patterns types path place i slots code = some (slots', rest) →
    ∃ binds, code = binds ++ rest ∧ ∀ more, all_opened cases size subject patterns types path place i slots (binds ++ more) = some (slots', more)
  | [], _, _, _, _, _, _, _, _, is => by simp only [all_opened, Option.some.injEq, Prod.mk.injEq] at is; obtain ⟨rfl, rfl⟩ := is; exact ⟨[], rfl, fun _ => by simp [all_opened]⟩
  | _ :: _, [], _, _, _, _, _, _, _, is => by simp only [all_opened, Option.some.injEq, Prod.mk.injEq] at is; obtain ⟨rfl, rfl⟩ := is; exact ⟨[], rfl, fun _ => by simp [all_opened]⟩
  | pattern :: patterns, type :: types, _, _, _, _, _, _, _, is => by
    unfold all_opened at is
    split at is <;> try cases is
    next one =>
    obtain ⟨first, rfl, first_is⟩ := opened_splits pattern one
    obtain ⟨more, rfl, more_is⟩ := all_opened_splits patterns is
    exact ⟨first ++ more, by simp, fun rest => by simp only [all_opened, List.append_assoc, first_is, more_is]⟩
end
rests_on opened_ends
rests_on tested_ends
rests_on covers_holds
end Language.Wasm
