/- Forms and the code the emitter writes for them: which code stands for which forms, rule by rule, and that every run of
   the code does what the forms mean. -/
import silent
import sieves
import by_tag
import crossing
import tried
import unset
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Form Value State Pattern Program Give limitOf Sieve Taken sifted)

structure Module extends Sieving where
  functions : String → List Signature
  /-- The functions that do an operation on values of these types. -/
  helpers : String → List Ty → List Signature
  /-- A function that is one operation on its parameters, and their number; the emitter writes the operation for its call. -/
  operator : String → List Form → Option Form
  /-- A function of no parameters that is one literal; the emitter writes the literal for its call. -/
  constant : String → Option Form
  /-- The program's functions. -/
  defined : String → Option Language.Forms.Function

/-- A function of the program as its module calls it: by its arguments alone, or, where it keeps variables, by the struct of these first. -/
inductive Called where | named (key : String) | keeping (key : String)
def Called.key : Called → String | .named key | .keeping key => key
/-- The functions of the module that are that one. -/
def Module.signed (m : Module) : Called → List Signature
  | .named key => m.functions key
  | .keeping key => match m.closures.lookup key with
    | some made => if made.kept.isSome then made.owns else []
    | none => []
/-- The variables its body starts with, given these values. -/
def Called.starts (called : Called) (parameters : List String) (values : List Value) (locals : List (String × Value)) : Prop := match called, values with
  | .named _, values => parameters.length = values.length ∧ locals = parameters.zip values
  | .keeping key, .function word held :: values => word = key ∧ parameters.length = values.length ∧ locals = held ++ parameters.zip values
  | .keeping _, _ => False

def rowOf (name : String) : Option Row := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder, .both, .either, .differing, .shift_left, .shift_right].find? (·.name == name)
def Row.ty (row : Row) : Ty := if row.compares then .truth else .int
/-- What the row's machine instruction alone gives of operands of these sizes, where no guard can fail. -/
def Row.bare (row : Row) (one other : Nat) : Option Ty := match row with
  | .sum | .difference => if max one other < 61 then some (.small (max one other + 1)) else none
  | .product => if one + other < 62 then some (.small (one + other)) else none
  | .quotient | .shift_left | .shift_right => none
  | .remainder | .both | .either | .differing => if max one other < 62 then some .int else none
  | _ => if max one other < 62 then some .truth else none

def dropped : Ty → List instr
  | .nothing | .never => []
  | _ => [.DROP]

/-- What a jump out of code can aim at, the innermost first: an arm of a choice, code whose raises are caught, a loop's exit and its next round, each with
    the names a loop started with. An exit that is not `open` is one the loop's body never takes. -/
inductive Label where | arm | exit (known : Slots) (isOpen : Bool) | round (known : Slots) | tried
def Label.exits : Label → Option (Slots × Bool) | .exit known isOpen => some (known, isOpen) | _ => none
def Label.rounds : Label → Option Slots | .round known => some known | _ => none
/-- Of all labels only that raises are caught, for code that jumps nowhere outside of it. -/
def catchers : List Label → List Label | [] => [] | .tried :: _ => [.tried] | _ :: labels => catchers labels
/-- The first label of a kind, by how many stand before it. -/
def first (kind : Label → Option α) : List Label → Option (Nat × α)
  | [] => none
  | label :: labels => match kind label with
    | some known => some (0, known)
    | none => (first kind labels).map fun (place, known) => (place + 1, known)

/-- A type whose values are all of this one, or none where the code never gets there. -/
def Ty.or_never (type one : Ty) : Prop := one.fits type ∨ one = .never

theorem catchers_tried : ∀ {labels : List Label}, Label.tried ∈ catchers labels ↔ .tried ∈ labels
  | [] => .rfl
  | label :: labels => by cases label <;> simp [catchers, catchers_tried (labels := labels)]
theorem catchers_none {labels : List Label} (h : catchers labels = []) : .tried ∉ labels := fun is => by rw [← catchers_tried, h] at is; cases is
theorem catchers_first : ∀ labels : List Label, first Label.exits (catchers labels) = none ∧ first Label.rounds (catchers labels) = none
  | [] => ⟨rfl, rfl⟩
  | label :: labels => by cases label <;> first | exact ⟨rfl, rfl⟩ | exact catchers_first labels

/-- The code that puts what was raised, a text and a value beside it, in the handler's variable: as a text, asked of the value, or as the value it is. -/
inductive Caught (m : Module) (size : Nat) (slots : Slots) (x : tagidx) (place : localidx) : Ty → List instr → Prop
  | text : m.spelling = some made → slots.unused value ∧ value.toNat < size → slots.unused said ∧ said.toNat < size → Caught m size slots x place .text (caught_code made.place x value said place)
  | any : Caught m size slots x place .any [.LOCAL_SET place, .DROP]

/-- An arm of a match: the jumps and the names its result is compiled with, and that. -/
structure Arm where
  labels : List Label
  slots : Slots
  result : Form
  type : Ty
  code : List instr
  after : Slots

/-- The code of a match's arms, the subject in its local: each arm but the last after its pattern's test, the arms after it where
    that says no; the last one fits whatever is left. `taken`: the cases no value here is of, as an arm before takes them. -/
inductive Arms (m : Places) (size : Nat) (subject : localidx) (of : Ty) (result : Option valtype) (slots : Slots) : (taken : List String) → List Label → List Pattern → List Arm → List instr → Prop where
  | last : opened m.cases size subject pattern of [.LOCAL_GET subject] slots code = some (arm.slots, arm.code) → covers m.cases taken pattern of = true → arm.labels = labels →
      Arms m size subject of result slots taken labels [pattern] [arm] code
  | arm : tested m pattern of [.LOCAL_GET subject] = some test → opened m.cases size subject pattern of [.LOCAL_GET subject] slots code = some (arm.slots, arm.code) → arm.labels = .arm :: labels →
      Arms m size subject of result slots (takes_all m.cases pattern ++ taken) (.arm :: labels) patterns arms others →
      Arms m size subject of result slots taken labels (pattern :: patterns) (arm :: arms) (test ++ [.IF (._RESULT result) code others])

/-- The code of the arms of a match whose patterns ask for a list's items or for a case inside others. The last of a match in
    `full`, one of whose sieves every value fits, binds its names untested, or stops where nothing is left; another match goes on
    with nothing where none fits. -/
inductive Sifts (m : Sieving) (size : Nat) (subject : localidx) (of : Ty) (result : Option valtype) (slots : Slots) (full : Bool) : List Label → List Sieve → List Arm → List instr → Prop where
  | last : full = true → binds m size sieve.apart of [subject] [.LOCAL_GET subject] slots used = some (code, arm.slots, left) → arm.labels = labels →
      Sifts m size subject of result slots full labels [sieve] [arm] (code ++ arm.code)
  | over : full = true → Sifts m size subject of result slots full labels [] [] [.UNREACHABLE]
  | nothing : full = false → result = none → Sifts m size subject of result slots full labels [] [] []
  | arm : asks m slots size sieve.apart of [subject] [.LOCAL_GET subject] used = some (test, left) → binds m size sieve.apart of [subject] [.LOCAL_GET subject] slots used' = some (code, arm.slots, left') → arm.labels = .arm :: labels →
      Sifts m size subject of result slots full (.arm :: labels) sieves arms others →
      Sifts m size subject of result slots full labels (sieve :: sieves) (arm :: arms) (test ++ [.IF (._RESULT result) (code ++ arm.code) others])

/-- A match that gives a case's place among its enum's cases: each pattern asks for a case alone, whose tag is as far after the first one's as its result says. -/
def numbers_from (cases : Table Shape) (enum : String) (first : u32) : Nat → List Pattern → List Form → Bool
  | _, [], [] => true
  | n, .case word parts :: patterns, .number k :: results => k == n && parts.all (· matches .any) && (match cases.lookup word with
    | some made => made.enum == enum && made.tag.toNat == first.toNat + n && made.parts.length == parts.length
    | none => false) && numbers_from cases enum first (n + 1) patterns results
  | _, _, _ => false
/-- And no case of the enum is left out. -/
def numbers_all (cases : Table Shape) (enum : String) (first : u32) (patterns : List Pattern) (results : List Form) : Bool :=
  numbers_from cases enum first 0 patterns results && decide (first.toNat + patterns.length < 2 ^ 32) &&
    cases.items.all fun (word, made) => made.enum != enum || patterns.any fun | .case asked _ => asked == word | _ => false
/-- The number of the case on the stack, from its tag. -/
def number_code (base : typeidx) (first : u32) : List instr := [.STRUCT_GET none base 0, .CONST (.I32 first), .BINOP (.inn .I32) (.int .SUB), widen]

/-- The names a counted loop's rounds know: its limit and its place. -/
def counting (slots : Slots) (key : String) (limit place : localidx) (type : Ty) : Slots := (key, place, type) :: (limitOf key, limit, type) :: slots
/-- Whether a counted loop is done: its place is at its limit. -/
def count_done (limit place : localidx) : List instr := [.LOCAL_GET place, .LOCAL_GET limit, .RELOP (.inn .I64) (.int (.GE .S))]
/-- The place one up. -/
def count_up (place : localidx) : List instr := [.LOCAL_GET place, .CONST (.I64 1), .BINOP (.inn .I64) (.int .ADD), .LOCAL_TEE place, .DROP]
/-- A counted loop, its limit on the stack. -/
def count_code (limit place : localidx) (round : List instr) : List instr := [.LOCAL_SET limit, .CONST (.I64 0), .LOCAL_TEE place, .DROP] ++
  [.BLOCK (._RESULT none) [.LOOP (._RESULT none) (count_done limit place ++ (.BR_IF 1 :: (count_up place ++ round)))]]

/-- What an operation on numbers gives, whether a machine is said to do it or not. -/
def computed (operation : String) (values : List Value) : Option Value :=
  if (Language.Forms.inside operation values || (rowOf operation).isSome) && values.all fun value => value matches .int _ | .bare _ then match Language.Forms.operation operation values with
    | .value (.int n) => some (.int n)
    | .value (.bare n) => some (.bare n)
    | .value (.truth yes) => some (.truth yes)
    | _ => none
  else none
/-- The number of a form made of numbers alone, or its text, its names' values and the functions it calls known; the body of such a function may give its `own`
    names values. -/
def numbered (m : Module) : (own : Bool) → Nat → List (String × Value) → Form → Option Value
  | _, _, _, .number n => some (.int n)
  | _, _, _, .text t => some (.text t)
  | _, _, known, .name key => known.lookup key
  | _, fuel + 1, known, .prim operation forms => match forms.mapM (numbered m false fuel known) with
    | some values => computed operation values
    | none => none
  | own, fuel + 1, known, .choose condition yes no => match numbered m false fuel known condition with
    | some (.truth true) => numbered m own fuel known yes
    | some (.truth false) => numbered m own fuel known no
    | _ => none
  | _, fuel + 1, known, .call key forms => match m.defined key, forms.mapM (numbered m false fuel known) with
    | some ⟨_, parameters, body⟩, some values => if parameters.length = values.length then numbered m true fuel (parameters.zip values) body else none
    | _, _ => none
  | true, fuel + 1, known, .block [form] => numbered m true fuel known form
  | true, fuel + 1, known, .block (.set key form :: next :: forms) => match numbered m false fuel known form with
    | some value => numbered m true fuel ((key, value) :: known) (.block (next :: forms))
    | none => none
  | true, fuel + 1, known, .block (.choose condition (.block [.give form]) .nothing :: next :: forms) => match numbered m false fuel known condition with
    | some (.truth true) => numbered m false fuel known form
    | some (.truth false) => numbered m true fuel known (.block (next :: forms))
    | _ => none
  | _, _, _, _ => none

/-- What a constant is: a text, or a number. -/
def kept_type : Value → Ty
  | .text _ => .text
  | _ => .int
/-- A constant's code: what the module keeps, or what this gives, kept from now on. -/
def kept_code (held filled : globalidx) (result : Option valtype) (code : List instr) : List instr :=
  [.GLOBAL_GET filled, .IF (._RESULT result) [.GLOBAL_GET held] (code ++ [.GLOBAL_SET held, .CONST (.I32 1), .GLOBAL_SET filled, .GLOBAL_GET held])]

/-- The part of a text between two of its bytes, all held in locals of their own meanwhile: a text that shares the bytes, and the count of those sharing them one more. -/
def view_code (made : Listing) (t start stop : localidx) : List instr :=
  [.LOCAL_SET stop, .LOCAL_SET start, .LOCAL_SET t, .LOCAL_GET t, .LOCAL_GET t, .STRUCT_GET none made.place 3, .CONST (.I32 1), .BINOP (.inn .I32) (.int .ADD), .STRUCT_SET made.place 3,
   .LOCAL_GET t, .STRUCT_GET none made.place 0, .LOCAL_GET t, .STRUCT_GET none made.place 1, .LOCAL_GET start, .BINOP (.inn .I32) (.int .ADD), .LOCAL_GET stop, .LOCAL_GET start, .BINOP (.inn .I32) (.int .SUB), .CONST (.I32 1),
   .STRUCT_NEW made.place]
/-- A text's byte at a place, both held in locals of their own while it is read. -/
def letter_code (made : Listing) (t i : localidx) : List instr :=
  [narrow, .LOCAL_SET i, .LOCAL_SET t, .LOCAL_GET t, .STRUCT_GET none made.place 0, .LOCAL_GET t, .STRUCT_GET none made.place 1, .LOCAL_GET i, .BINOP (.inn .I32) (.int .ADD), .ARRAY_GET (some .U) made.items, widen]

/-- The locals of the variables a function's value keeps, read in turn. -/
def gathered (slots : Slots) : List (String × Ty) → Option (List instr)
  | [] => some []
  | (name, type) :: captured => match slots.lookup (.own name), gathered slots captured with
    | some (place, held), some code => if held.fits type ∧ type ≠ .nothing then some (.LOCAL_GET place :: code) else none
    | _, _ => none
/-- A function's place in the table. -/
def table_place (start : globalidx) (place : Nat) : List instr := [.GLOBAL_GET start, .CONST (.I32 (UInt32.ofNat place)), .BINOP (.inn .I32) (.int .ADD)]

/-- What puts on the stack what stands before an instance's fields. -/
def Class.start (made : Class) : List instr := if made.tagged then [.CONST (.I32 made.tag)] else []

/-- Whether this is the struct of a function that keeps nothing. -/
def Module.hollow (m : Module) (place : typeidx) : Bool := m.closures.items.any fun (key, made) => made.kept == some place && match m.closures.lookup key with
  | some made => decide (made.kept = some place ∧ made.captured = [])
  | none => false

/-- This code runs these forms in turn, leaving their values on the stack; with it each form's type and the names known after.
    `gives` is the type of the function around it; in its last place, `last`, a call may take the function's own. -/
inductive Compiled (m : Module) (size : Nat) (gives : Ty) : (last : Bool) → List Label → Slots → List Form → List Ty → List instr → Slots → Prop where
  | nil : Compiled m size gives last labels slots [] [] [] slots
  | cons : Compiled m size gives false labels slots [form] [type] one between → Compiled m size gives false labels between (next :: forms) types rest after →
      Compiled m size gives last labels slots (form :: next :: forms) (type :: types) (one ++ rest) after
  | number : word.toBitVec.toInt = n → Small n → n.natAbs < 2 ^ bits → Compiled m size gives last labels slots [.number n] [.small bits] [.CONST (.I64 word)] slots
  /-- a form whose number is known before the program runs, a constant's name: the number itself -/
  | folded : numbered m false fuel [] form = some (.int n) → word.toBitVec.toInt = n → Small n → n.natAbs < 2 ^ bits → Compiled m size gives last labels slots [form] [.small bits] [.CONST (.I64 word)] slots
  /-- a number where half a word is wanted -/
  | half_number {word : u64} : word.toBitVec.toInt = n → Small n → Compiled m size gives last labels slots [.number n] [.narrow] [.CONST (.I32 word.toUInt32)] slots
  /-- a number past a word: what its digits spell -/
  | digits {n : Nat} : x ∈ m.digits → (n : Int) ∈ m.large → Compiled m size gives false labels slots [.text (toString n)] [.text] code after → Compiled m size gives last labels slots [.number n] [.int] (code ++ [.CALL x]) after
  /-- its values are also of any wider type -/
  | fitted : Ty.all_fit types more → Compiled m size gives last labels slots forms types code after → Compiled m size gives last labels slots forms more code after
  | constant : m.constant key = some form → Compiled m size gives false labels slots [form] [type] code slots → Compiled m size gives last labels slots [.call key []] [type] code slots
  /-- a constant kept where it was computed first -/
  | kept {result : Option valtype} : keep ∈ m.kept → numbered m false fuel [] form = some keep.value → result.toList.length = 1 → Compiled m size gives false (.arm :: labels) slots [form] [kept_type keep.value] code after →
      Compiled m size gives last labels slots [form] [kept_type keep.value] (kept_code keep.held keep.filled result code) slots
  /-- a variable every function reads and writes, and a constant that holds more than a number -/
  | shared : m.shared.lookup key = some sharing → Compiled m size gives last labels slots [.shared key] [sharing.type] [.GLOBAL_GET sharing.held] slots
  | share : m.shared.lookup key = some sharing → sharing.filled = none → sharing.type ≠ .nothing → Compiled m size gives false labels slots [value] [sharing.type] code after →
      Compiled m size gives last labels slots [.share key value] [sharing.type] (code ++ [.GLOBAL_SET sharing.held, .GLOBAL_GET sharing.held]) after
  | keeping {result : Option valtype} : m.shared.lookup key = some sharing → sharing.filled = some filled → sharing.type ≠ .nothing → result.toList.length = 1 → Compiled m size gives false (.arm :: labels) slots [value] [sharing.type] code after →
      Compiled m size gives last labels slots [.kept key value] [sharing.type] (kept_code sharing.held filled result code) slots
  | text : (t, x) ∈ m.texts.items → Compiled m size gives last labels slots [.text t] [.text] [.GLOBAL_GET x] slots
  | written : m.spelling = some made → (t, x) ∈ m.literals.items → n.toNat = t.toUTF8.size → Compiled m size gives last labels slots [.text t] [.text] (text_code made x n) slots
  | raise : Compiled m size gives false labels slots forms [.text] code after → place ∈ m.raise →
      Compiled m size gives last labels slots [.prim "raise_text" forms] [.never] (code ++ [.CALL place]) after
  | built : prebuilt form = some one → one.type m.cases m.closures = some type → (one, x) ∈ m.built → Compiled m size gives last labels slots [form] [type] [.GLOBAL_GET x] slots
  | made : m.cases.lookup word = some made → (∀ type ∈ made.parts, type ≠ .nothing) → Compiled m size gives false labels slots forms made.parts code after →
      Compiled m size gives last labels slots [.case word forms] [.enum made.enum] (.CONST (.I32 made.tag) :: (code ++ [.STRUCT_NEW made.place])) after
  /-- a new instance, its fields' values in the class's order -/
  | record : m.classes.lookup word = some made → made.fields.Nodup → made.fields.length = made.parts.length → (∀ type ∈ made.parts, type ≠ .nothing) → Compiled m size gives false labels slots forms made.parts code after →
      Compiled m size gives last labels slots [.record word made.fields forms] [.record word] (made.start ++ (code ++ [.STRUCT_NEW made.place])) after
  | get : Compiled m size gives false labels slots [subject] [.record word] code after → m.classes.lookup word = some made → made.fields[i]? = some field → made.parts[i]? = some type →
      Compiled m size gives last labels slots [.get subject field] [type] (code ++ [.STRUCT_GET none made.place (UInt32.ofNat (i + made.front.length))]) after
  | put : Compiled m size gives false labels slots [subject, value] [.record word, type] code after → m.classes.lookup word = some made → made.fields.Nodup → made.fields[i]? = some field → made.parts[i]? = some type → type ≠ .nothing →
      Compiled m size gives last labels slots [.put subject field value] [.nothing] (code ++ [.STRUCT_SET made.place (UInt32.ofNat (i + made.front.length))]) after
  | truth : Compiled m size gives last labels slots [.truth yes] [.truth] [.CONST (.I32 (boolToU32 yes))] slots
  | nothing : Compiled m size gives last labels slots [.nothing] [.nothing] [] slots
  | name : slots.lookup (.own key) = some (place, type) → Compiled m size gives last labels slots [.name key] [type] [.LOCAL_GET place] slots
  /-- a function without its place in the table: one that keeps nothing, and one with the variables it keeps; and either with its place, as any of its kind -/
  | free : m.closures.lookup key = some made → made.kept = none → Compiled m size gives last labels slots [.function key []] [.inner key] [.REF_NULL none_type] slots
  | hollow : m.closures.lookup key = some made → made.kept = none → m.hollow place = true → Compiled m size gives last labels slots [.function key []] [.inner key] [.STRUCT_NEW place] slots
  | inner : m.closures.lookup key = some made → made.kept = some inner → gathered slots made.captured = some code →
      Compiled m size gives last labels slots [.function key (made.captured.map (·.1))] [.inner key] (code ++ [.STRUCT_NEW inner]) slots
  | closure : Compiled m size gives false labels slots [form] [.inner key] code after → m.closures.lookup key = some made → (far + slot, kind) ∈ made.slots → m.closing = some place → (start, far) ∈ m.bases →
      Compiled m size gives last labels slots [form] [.function kind] (table_place start slot ++ (code ++ [.STRUCT_NEW place])) after
  /-- a call of a function's value, which waits in a local while the arguments are computed; none of these leaves a loop around the call -/
  | apply : Compiled m size gives false labels slots [function] [.function word] code between → m.kinds.lookup word = some kind → m.closing = some struct →
      between.unused place → place.toNat < size → between.lookup (.asked depth) = none →
      Compiled m size gives false (catchers labels) ((.asked depth, place, .function word) :: between) arguments kind.takes rest after →
      Compiled m size gives last labels slots [.apply function arguments] [kind.gives]
        (code ++ .LOCAL_SET place :: .LOCAL_GET place :: .STRUCT_GET none struct 1 :: (rest ++ [.LOCAL_GET place, .STRUCT_GET none struct 0, .CALL_INDIRECT 0 (.ofIdx kind.place)])) between
  /-- a call of a known function's value: of the function itself, which is given what it keeps first; and one in place of the running function -/
  | apply_own : Compiled m size gives false labels slots (function :: arguments) signature.takes code after → signature ∈ m.signed (.keeping key) →
      Compiled m size gives last labels slots [.apply function arguments] [signature.gives] (code ++ [.CALL signature.place]) after
  | hand_own : Compiled m size gives false labels slots (function :: arguments) signature.takes code after → signature ∈ m.signed (.keeping key) → signature.gives.fits gives → .tried ∉ labels →
      Compiled m size gives true labels slots [.apply function arguments] [.never] (code ++ [.RETURN_CALL signature.place]) after
  /-- a form whose raised text is caught: the handler's variable holds it, and what was known before is known in the handler; no function is handed over
      in the form, for the call would leave the `try` -/
  | tried {key : String} {result kept : Option valtype} : Compiled m size gives false (.tried :: .arm :: .arm :: labels) slots [body] [one] body_code after_body → m.catching = some (x, caught) →
      Caught m size slots x place held taking → slots.takes key place size held →
      Compiled m size gives last (.arm :: labels) ((.own key, place, held) :: slots) [handler] [other] handler_code after_handler → type.or_never one → type.or_never other → (type = .never ∨ result.toList.length = type.size) →
      Compiled m size gives last labels slots [.tried body key handler] [type]
        [.BLOCK (._RESULT result) (.BLOCK (._IDX caught) [.TRY_TABLE (._RESULT kept) [.CATCH x 0] body_code, .BR 1] :: (taking ++ handler_code))] slots
  | set : Compiled m size gives false labels slots [value] [type] code after → type ≠ .nothing → after.free place (.own key) → place.toNat < size →
      (after.lookup (.own key) = none ∨ after.lookup (.own key) = some (place, type)) →
      Compiled m size gives last labels slots [.set key value] [type] (code ++ [.LOCAL_TEE place]) ((key, place, type) :: after)
  | only : Compiled m size gives last labels slots [form] [type] code after → Compiled m size gives last labels slots [.block [form]] [type] code after
  | block : Compiled m size gives false labels slots [form] [type] one between → Compiled m size gives last labels between [.block (next :: forms)] [final] rest after →
      Compiled m size gives last labels slots [.block (form :: next :: forms)] [final] (one ++ (dropped type ++ rest)) after
  | choose {result : Option valtype} : Compiled m size gives false labels slots [condition] [.truth] one between → Compiled m size gives last (.arm :: labels) between [yes] [yes_type] yes_code after_yes →
      Compiled m size gives last (.arm :: labels) between [no] [no_type] no_code after_no → type.or_never yes_type → type.or_never no_type →
      (type = .never ∨ result.toList.length = type.size) →
      Compiled m size gives last labels slots [.choose condition yes no] [type] (one ++ [.IF (._RESULT result) yes_code no_code]) between
  | fits {result : Option valtype} {arms : List Arm} : Compiled m size gives false labels slots [subject] [of] one between → of ≠ .nothing → between.unused place → place.toNat < size →
      Arms m.toPlaces size place of result between [] labels patterns arms code → (∀ arm ∈ arms, Compiled m size gives last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after) →
      (∀ arm ∈ arms, type.or_never arm.type) → (type = .never ∨ result.toList.length = type.size) →
      Compiled m size gives last labels slots [.fits subject patterns (arms.map (·.result))] [type] (one ++ .LOCAL_SET place :: code) between
  | sifts {result : Option valtype} {arms : List Arm} {full : Bool} : Compiled m size gives false labels slots [subject] [of] one between → of ≠ .nothing → between.unused place → place.toNat < size →
      Sifts { m.toSieving with called } size place of result between full labels sieves arms code → (full = true → complete m.cases (Sieve.allApart sieves) of = true) → (full = false → type = .nothing) →
      (∀ arm ∈ arms, Compiled m size gives last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after) → (∀ arm ∈ arms, type.or_never arm.type) → (type = .never ∨ result.toList.length = type.size) →
      Compiled m size gives last labels slots [.sifts subject sieves (arms.map (·.result))] [type] (one ++ .LOCAL_SET place :: code) between
  /-- a match of patterns alone is one of sieves that each ask a whole pattern -/
  | sieved : Compiled m size gives last labels slots [.sifts subject (patterns.map .whole) results] [type] code after → Compiled m size gives last labels slots [.fits subject patterns results] [type] code after
  /-- what asks for one tag after the other gives each case its text -/
  | by_tag : slots.lookup (.own key) = some (place, .enum enum) → Tells m.toSieving enum blocks patterns results → Ty.text.fits gives →
      Compiled m size gives last labels slots [.give (.fits (.name key) patterns results)] [.never] (blocks.flatMap (tag_block place root)) slots
  | numbering : Compiled m size gives false labels slots [subject] [.enum enum] one between → numbers_all m.cases enum lowest patterns results = true →
      Compiled m size gives last labels slots [.fits subject patterns results] [.small 32] (one ++ number_code base lowest) between
  | loop : Compiled m size gives false (.arm :: .arm :: labels) slots [condition] [.truth] one between →
      Compiled m size gives false (.round slots :: .exit slots isOpen :: labels) between [body] [type] round after → (isOpen = false → condition = .truth true) →
      Compiled m size gives last labels slots [.loop condition body] [if isOpen then .nothing else .never]
        [.BLOCK (._RESULT none) [.LOOP (._RESULT none) (one ++ (.TESTOP (.inn .I32) .EQZ :: .BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))]] slots
  /-- a counted loop: its limit and its place stand in a local each, and the place goes up before the body runs, which leaves it alone -/
  | count : Compiled m size gives false labels slots [limit] [whole] one between → whole.has 0 → between.takes (limitOf key) limit_place size whole → Slots.takes ((limitOf key, limit_place, whole) :: between) key place size whole →
      Compiled m size gives false (.round (counting between key limit_place place whole) :: .exit (counting between key limit_place place whole) true :: labels) (counting between key limit_place place whole) [body] [type] round after → body.writes key = false ∧ body.writes (limitOf key) = false →
      Compiled m size gives last labels slots [.count key limit body] [.nothing] (one ++ count_code limit_place place (round ++ (dropped type ++ [.BR 0]))) between
  | leave : first Label.exits labels = some (place, known, true) → known.inside slots → label.toNat = place →
      Compiled m size gives last labels slots [.leave] [.never] [.BR label] slots
  | again : first Label.rounds labels = some (place, known) → known.inside slots → label.toNat = place →
      Compiled m size gives last labels slots [.again] [.never] [.BR label] slots
  | give : Compiled m size gives true labels slots [value] [type] code after → gives.or_never type →
      Compiled m size gives last labels slots [.give value] [.never] (code ++ [.RETURN]) after
  /-- the value was handed over to another function -/
  | handed : Compiled m size gives true labels slots [value] [.never] code after → Compiled m size gives last labels slots [.give value] [.never] code after
  /-- code after a form that never goes on is never reached -/
  | dead : Compiled m size gives last labels slots forms [.never] code after → Compiled m size gives last labels slots forms [.never] (code ++ [never_run]) after
  /-- a form whose value nothing asks for -/
  | dropped : Compiled m size gives false labels slots [form] [type] code after → Compiled m size gives last labels slots [form] [.nothing] (code ++ dropped type) after
  | row : Compiled m size gives false labels slots forms [.int, .int] code after → rowOf operation = some row →
      after.unused l → after.unused r → after.unused o → l.toNat < size ∧ r.toNat < size ∧ o.toNat < size → l ≠ r ∧ l ≠ o ∧ r ≠ o → slow ∈ m.slow row →
      Compiled m size gives last labels slots [.prim operation forms] [row.ty] (code ++ row_code row l r o slow) after
  /-- a row whose operands are too small for a guard to fail -/
  | bare : Compiled m size gives false labels slots forms [.small one, .small other] code after → rowOf operation = some row → row.bare one other = some type →
      Compiled m size gives last labels slots [.prim operation forms] [type] (code ++ [row.machine]) after
  /-- a machine word's own operation, and the whole number its word is -/
  | worded : Compiled m size gives false labels slots forms [.int, .int] code after → wordMachine operation = some machine →
      Compiled m size gives last labels slots [.prim operation forms] [.int] (code ++ [machine]) after
  /-- whether a word is the word of a small int -/
  | small : Compiled m size gives false labels slots [form] [.int] code after → after.unused o → o.toNat < size →
      Compiled m size gives last labels slots [.prim "int.small" [form]] [.truth] (code ++ .LOCAL_SET o :: (result_test o ++ [.TESTOP (.inn .I32) .EQZ])) after
  | reread {operation : String} : operation ∈ ["int.reinterpret_i64", "i64.reinterpret_int"] → Compiled m size gives false labels slots [form] [.int] code after →
      Compiled m size gives last labels slots [.prim operation [form]] [.int] (code ++ [.NOP]) after
  /-- a machine word taken for an int, and an int for a word -/
  | taken {a o tested : localidx} {operation : String} : Compiled m size gives false labels slots [form] [type] code after → type.plain = .int → (operation, tested) ∈ [("int.of_i64", o), ("i64.of_int", a)] → after.unused a → after.unused o → a.toNat < size ∧ o.toNat < size →
      Compiled m size gives last labels slots [.prim operation [form]] [type] (code ++ taken_code a o tested slow) after
  /-- an int as the lower half of its word, and back -/
  | halved : Compiled m size gives false labels slots [form] [.int] code after → Compiled m size gives last labels slots [.prim "i32.wrap_i64" [form]] [.narrow] (code ++ [narrow]) after
  | whole : Compiled m size gives false labels slots [form] [.narrow] code after → Compiled m size gives last labels slots [.prim "i64.extend_i32_u" [form]] [.small 32] (code ++ [widen]) after
  | signed : Compiled m size gives false labels slots [form] [.narrow] code after → Compiled m size gives last labels slots [.prim "i64.extend_i32_s" [form]] [.small 32] (code ++ [widen_signed]) after
  /-- whether two ints are one, or `apart` -/
  | equal (apart : Bool) : Compiled m size gives false labels slots forms [.int, .int] code after →
      Compiled m size gives last labels slots [.prim (if apart then "i64.ne" else "i64.eq") forms] [.truth] (code ++ [.RELOP (.inn .I64) (.int (if apart then .NE else .EQ))]) after
  /-- whether two objects, instances of classes or lists, are one, not only equal; two that are missing are -/
  | itself : Compiled m size gives false labels slots forms [one, other] code after → one.identified = true → other.identified = true →
      Compiled m size gives last labels slots [.prim "same_object" forms] [.truth] (code ++ [.REF_EQ]) after
  /-- whether two values of an enum are one object: the forms know their value alone, so nothing is said -/
  | alike : Compiled m size gives false labels slots forms [.enum word, .enum other] code after →
      Compiled m size gives last labels slots [.prim "same_object" forms] [.truth] (code ++ [.REF_EQ]) after
  | same : Compiled m size gives false labels slots forms [.text, .text] code after → place ∈ m.equal →
      Compiled m size gives last labels slots [.prim "text.equal" forms] [.truth] (code ++ [.CALL place]) after
  | joined : Compiled m size gives false labels slots forms [.text, .text] code after → place ∈ m.join →
      Compiled m size gives last labels slots [.prim "text.join" forms] [.text] (code ++ [.CALL place]) after
  | told : Compiled m size gives false labels slots forms [.int] code after → place ∈ m.tells →
      Compiled m size gives last labels slots [.prim "int.text" forms] [.text] (code ++ [.CALL place]) after
  | hand_told : Compiled m size gives false labels slots forms [.int] code after → place ∈ m.tells → Ty.text.fits gives → .tried ∉ labels →
      Compiled m size gives true labels slots [.prim "int.text" forms] [.never] (code ++ [.RETURN_CALL place]) after
  /-- how many bytes a text has, and one of them -/
  | letters : Compiled m size gives false labels slots [subject] [.text] code after → m.spelling = some made →
      Compiled m size gives last labels slots [.prim "array.len" [subject]] [.small 32] (code ++ [.STRUCT_GET none made.place 2, widen]) after
  | letter : Compiled m size gives false labels slots forms [.text, .int] code after → m.spelling = some made → after.unused t → after.unused i → t.toNat < size ∧ i.toNat < size → t ≠ i →
      Compiled m size gives last labels slots [.prim "array.get_u" forms] [.small 8] (code ++ letter_code made t i) after
  | view : Compiled m size gives false labels slots forms [.text, .narrow, .narrow] code after → m.spelling = some made → after.unused t → after.unused i → after.unused j → t.toNat < size ∧ i.toNat < size ∧ j.toNat < size → t ≠ i ∧ t ≠ j ∧ i ≠ j →
      Compiled m size gives last labels slots [.prim "text.view" forms] [.text] (code ++ view_code made t i j) after
  /-- a value that may be missing: missing, there, whether it is there, and the value there; a type whose values are always there asks nothing -/
  | absent : Compiled m size gives last labels slots [.nothing] [.optional item] [.REF_NULL none_type] slots
  | boxed : Compiled m size gives false labels slots [form] [item] code after → m.boxes.lookup item = some box → item = .int ∨ item = .truth →
      Compiled m size gives last labels slots [.prim "box" [form]] [.optional item] (code ++ [.STRUCT_NEW box]) after
  | missing : Compiled m size gives false labels slots [form] [type] code after → (∃ item, type = .optional item) ∨ type = .any → Compiled m size gives last labels slots [.prim "ref.is_null" [form]] [.truth] (code ++ [.REF_IS_NULL]) after
  | opened : Compiled m size gives false labels slots [form] [.optional item] code after → m.boxes.lookup item = some box → item = .int ∨ item = .truth →
      Compiled m size gives last labels slots [.prim "optional_value" [form]] [item] (code ++ [.REF_AS_NON_NULL, .STRUCT_GET none box 0]) after
  | found : Compiled m size gives false labels slots [form] [.optional item] code after → item.refers = true →
      Compiled m size gives last labels slots [.prim "optional_value" [form]] [item] (code ++ [.REF_AS_NON_NULL]) after
  | there : Compiled m size gives false labels slots [form] [type] code after → type ≠ .nothing → type.sure = true → Compiled m size gives last labels slots [.prim "optional_value" [form]] [type] code after
  /-- an int's lower half, as the memory and the host take it -/
  | narrowed : Compiled m size gives false labels slots [form] [.int] code after → Compiled m size gives last labels slots [form] [.narrow] (code ++ [narrow]) after
  | crossed : Compiled m size gives false labels slots forms (List.replicate forms.length .narrow) code after → (type, more) ∈ m.crossing operation forms.length →
      Compiled m size gives last labels slots [.prim operation forms] [type] (code ++ more) after
  /-- of a value held as any of several types, whether it is an int, and that int -/
  | whether_int : Compiled m size gives false labels slots [form] [type] code after → type = .optional .int ∨ type = .any → m.boxes.lookup .int = some box →
      Compiled m size gives last labels slots [.prim "boxed_test" [form, .text "int"]] [.truth] (code ++ [.REF_TEST ⟨.REF none (.typeuse (._IDX box)), rfl⟩]) after
  | held_int : Compiled m size gives false labels slots [form] [type] code after → type = .optional .int ∨ type = .any → m.boxes.lookup .int = some box →
      Compiled m size gives last labels slots [.prim "held_value" [form, .text "int"]] [.int] (code ++ [.REF_CAST ⟨.REF none (.typeuse (._IDX box)), rfl⟩, .STRUCT_GET none box 0]) after
  /-- an operation without a meaning in the forms, the types it names beside its arguments or not: of what comes after its arguments nothing is said -/
  | named : Compiled m size gives false labels slots forms types code after → operation ∈ Language.Forms.naming → words ≠ [] → operation = "cast" ∨ words ≠ ["int"] →
      Compiled m size gives last labels slots [.prim operation (forms ++ words.map .text)] [type] (code ++ more) after
  | unmeant : Compiled m size gives false labels slots forms types code after → operation ∈ Language.Forms.unmeant → Compiled m size gives last labels slots [.prim operation forms] [type] (code ++ more) after
  /-- whatever its code: nothing is said of the form -/
  | silent : Language.Forms.silent m.defined fuel (fun key => (slots.lookup (.own key)).isSome) form = true → Compiled m size gives last labels slots [form] [.never] code slots
  /-- what a form asks for first, a tag or a count pushed before or not, never gives its value: the rest of its code is not reached -/
  | fell {asked others : List Form} (front : Option u32) : Compiled m size gives false labels slots asked types code between → types.any Ty.empty = true → form.operands = asked ++ others → Compiled m size gives last labels slots [form] [.never] (front.toList.map (.CONST ∘ .I32) ++ (code ++ more)) slots
  /-- a function of the host's the program names itself: nothing is said of what it does -/
  | foreign : Compiled m size gives false labels slots forms types code after → Compiled m size gives last labels slots [.prim "foreign" (.text library :: .text word :: forms)] [.narrow] (code ++ more) after
  /-- an operation a function of the module does -/
  | helped : Compiled m size gives false labels slots forms takes code after → signature ∈ m.helpers operation takes →
      Compiled m size gives last labels slots [.prim operation forms] [signature.gives] (code ++ [.CALL signature.place]) after
  | counted : Compiled m size gives false labels slots [subject] [type] code after → type.lists = true →
      Compiled m size gives last labels slots [.prim "list_count" [subject]] [.small 32] (code ++ [.STRUCT_GET none x 0, widen]) after
  /-- a new list, its items' array holding just them -/
  | listed : m.lists.lookup item = some made → item ≠ .nothing → n.toNat = forms.length → Compiled m size gives false labels slots forms (List.replicate forms.length item) code after →
      Compiled m size gives last labels slots [.listed forms] [.list item] (.CONST (.I32 n) :: (code ++ [.ARRAY_NEW_FIXED made.items n, .CONST (.I32 0), .CONST (.I32 0), .STRUCT_NEW made.place])) after
  | word : m.operator key forms = some form → Compiled m size gives last labels slots [form] [type] code after →
      Compiled m size gives last labels slots [.call key forms] [type] code after
  | call : Compiled m size gives false labels slots forms signature.takes code after → signature ∈ m.functions key →
      Compiled m size gives last labels slots [.call key forms] [signature.gives] (code ++ [.CALL signature.place]) after
  | hand : Compiled m size gives false labels slots forms signature.takes code after → signature ∈ m.functions key → signature.gives.fits gives → .tried ∉ labels →
      Compiled m size gives true labels slots [.call key forms] [.never] (code ++ [.RETURN_CALL signature.place]) after

variable {functions : Array funcinst} {heap : Heap functions}

/-- How a run ends that the program itself ends: a stop is a trap, a raise an exception with its text. -/
inductive Falls (heap : Heap functions) (s : Memory) : Language.Forms.Outcome → Outcome → Prop where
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

theorem numbers_from_picked {cases : Table Shape} {enum word : String} {first : u32} {made : Shape} {parts : List Value} (known : cases.lookup word = some made) (count : parts.length = made.parts.length) :
    ∀ {patterns : List Pattern} {results : List Form} {n : Nat}, numbers_from cases enum first n patterns results = true → (patterns.any fun | .case asked _ => asked == word | _ => false) = true →
      ∃ k, k < n + patterns.length ∧ Language.Forms.chosen patterns results (.case word parts) = some ([], .number (k : Nat)) ∧ made.tag.toNat = first.toNat + k
  | [], _, _, _, there => by cases there
  | pattern :: patterns, results, n, all, there => by
    unfold numbers_from at all
    split at all <;> try cases all
    · exact absurd ‹pattern :: patterns = []› (by simp)
    next asked wanted patterns' k results' same =>
    cases same
    simp only [Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨⟨⟨rfl, any⟩, tagged⟩, more⟩ := all
    by_cases is : asked = word
    · subst is
      rw [known] at tagged
      simp only [Bool.and_eq_true, beq_iff_eq] at tagged
      refine ⟨_, by simp, ?_, tagged.1.2⟩
      simp [Language.Forms.chosen, Pattern.held, any_held any (count.trans tagged.2)]
    · obtain ⟨k, few, picked, tag⟩ := numbers_from_picked known count more (by simpa [is] using there)
      refine ⟨k, by simp only [List.length_cons]; omega, ?_, tag⟩
      simp [Language.Forms.chosen, Pattern.held, Ne.symm is, picked]
theorem numbers_picked {cases : Table Shape} {enum word : String} {first : u32} {made : Shape} {parts : List Value} {patterns : List Pattern} {results : List Form} (all : numbers_all cases enum first patterns results = true)
    (known : cases.lookup word = some made) (is_enum : made.enum = enum) (count : parts.length = made.parts.length) :
    ∃ k : Nat, k < 2 ^ 32 ∧ Language.Forms.chosen patterns results (.case word parts) = some ([], .number k) ∧ made.tag - first = UInt32.ofNat k := by
  simp only [numbers_all, Bool.and_eq_true, decide_eq_true_eq] at all
  obtain ⟨⟨from_, few⟩, every⟩ := all
  have there := List.all_eq_true.mp every _ (Table.mem known)
  simp only [is_enum, bne_self_eq_false, Bool.false_or] at there
  obtain ⟨k, less, picked, tag⟩ := numbers_from_picked known count from_ there
  refine ⟨k, by omega, picked, UInt32.toNat_inj.mp ?_⟩
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

/-- Names only gain: what was known before is known after, at its place. -/
theorem limitOf_other : limitOf key ≠ key := by
  intro same
  have := congrArg String.length same
  simp only [limitOf, String.length_append] at this
  have some : ("·limit" : String).length = 6 := by decide
  omega
theorem counting_grows {slots : Slots} (one : slots.takes (limitOf key) limit size type) (two : Slots.takes ((limitOf key, limit, type) :: slots) key place size type) {name entry} (h : slots.lookup name = some entry) :
    (counting slots key limit place type).lookup name = some entry := lookup_grows two.2.2 (lookup_grows one.2.2 h)
theorem Compiled.grows (h : Compiled m size gives last labels slots forms types code after) : ∀ {key entry}, slots.lookup key = some entry → after.lookup key = some entry := by
  induction h with
  | cons _ _ one two => exact fun h => two (one h)
  | set _ _ _ _ same ih =>
    exact fun h => lookup_grows same (ih h)
  | fits _ _ _ _ _ _ _ _ ih _ | sifts _ _ _ _ _ _ _ _ _ _ ih _ => exact ih
  | share _ _ _ _ ih => exact ih
  | only _ ih | give _ _ ih | handed _ ih | dead _ ih | dropped _ ih | hand _ _ _ _ ih => exact ih
  | block _ _ one two => exact fun h => two (one h)
  | choose _ _ _ _ _ _ ih _ _ => exact ih
  | apply _ _ _ _ _ _ _ ih _ => exact ih
  | count _ _ _ _ _ _ ih _ => exact ih
  | row _ _ _ _ _ _ _ _ ih | bare _ _ _ ih | fitted _ _ ih | digits _ _ _ ih => exact ih
  | sieved _ ih | numbering _ _ ih | narrowed _ ih | crossed _ _ ih | unmeant _ _ ih | foreign _ ih | itself _ _ _ ih | alike _ ih | named _ _ _ _ ih | whether_int _ _ _ ih | held_int _ _ _ ih | helped _ _ ih | counted _ _ ih | listed _ _ _ _ ih | equal _ _ ih | made _ _ _ ih | record _ _ _ _ _ ih | get _ _ _ _ ih | put _ _ _ _ _ _ ih => exact ih
  | raise _ _ ih | same _ _ ih | joined _ _ ih | told _ _ ih | hand_told _ _ _ _ ih | boxed _ _ _ ih | missing _ _ ih | opened _ _ _ ih | found _ _ ih | there _ _ _ ih => exact ih
  | word _ _ ih | worded _ _ ih | reread _ _ ih | halved _ ih | whole _ ih | signed _ ih | taken _ _ _ _ _ _ ih | small _ _ _ ih | letters _ _ ih | letter _ _ _ _ _ _ ih | view _ _ _ _ _ _ _ ih => exact ih
  | call _ _ ih | closure _ _ _ _ _ ih | apply_own _ _ ih | hand_own _ _ _ _ ih => exact ih
  | _ => exact id

/-- Each value seen as one of the wider type. -/
theorem Compiled.widened (wider : Ty → Ty) (fits : ∀ type : Ty, type.fits (wider type)) (h : Compiled m size gives last labels slots forms types code after) : Compiled m size gives last labels slots forms (types.map wider) code after :=
  .fitted (Ty.all_fit_map fits types) h
theorem Compiled.one_fits (h : Compiled m size gives last labels slots forms [type] code after) (fits : type.fits wider) : Compiled m size gives last labels slots forms [wider] code after :=
  .fitted (show Ty.all_fit [type] [wider] from ⟨fits, trivial⟩) h

variable {program : Program}

/-- Written parts are their own values. -/
theorem literals_give {forms : List Form} : ∀ {parts}, forms.mapM literal = some parts → ∀ {state}, Give program state forms state (parts.map Literal.value) := by
  induction forms with
  | nil => intro _ h _; cases h; exact .nil
  | cons form forms ih =>
    intro parts h state
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨one, is, more, rest, rfl⟩ := h
    refine .cons ?_ (ih rest)
    unfold literal at is
    split at is <;> cases is
    · exact .number
    · exact .truth
    · exact .text
theorem prebuilt_gives (is : prebuilt form = some one) {state : State} : Give program state [form] state [one.value] := by
  unfold prebuilt at is
  split at is <;> try cases is
  · simp only [Option.map_eq_some_iff] at is
    obtain ⟨parts, are, rfl⟩ := is
    exact .cons (.case (literals_give are)) .nil
  · exact .cons (.function (values := []) rfl) .nil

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
      have kept := program.operate_called after_forms operation values
      have own := program.operate_beside after_forms after_forms.locals operation values
      have beside := program.operate_beside after_forms (parameters.zip values) operation values
      rw [means] at kept own beside
      have := Language.Forms.Ends.call (values := values) ⟨d, inner⟩ known (count.trans size.symm)
        (.prim (Language.Forms.names_give apart (count.trans size.symm) fun _ _ found => found) beside ended) (by rw [kept]; exact ended)
      rw [kept] at this
      simpa only [← (Prod.mk.inj own).1] using this
    · next inner => cases run; exact (Language.Forms.Stops.call ⟨ended, d, inner⟩).ends

/-- A call of a function that reads one field of its parameter ends as the read does. -/
theorem field_read_ends {name parameter field : String} {form : Form} {state after : State} {ending : Language.Forms.Outcome}
    (known : program.function key = some ⟨name, [parameter], .get (.name parameter) field⟩)
    (h : Language.Forms.Ends program state (.get form field) after ending) : Language.Forms.Ends program state (.call key [form]) after ending := by
  obtain ⟨ended, d, run⟩ := h
  cases d with
  | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
  | succ d =>
    unfold Language.Forms.run at run
    simp only at run
    split at run
    · next between value inner =>
      have given : Give program state [form] between [value] := .cons ⟨by simp, d, inner⟩ .nil
      have read : Language.Forms.Ends program { between with locals := [parameter].zip [value] } (.name parameter) { between with locals := [parameter].zip [value] } (.value value) := .name (by simp [State.read])
      have same : State.part { between with locals := [parameter].zip [value] } field value = between.part field value := by cases value <;> rfl
      split at run
      · next part there => cases run; exact .call given known rfl (.get read (same.trans there)) (by simp [Language.Forms.called])
      · next none =>
        cases run
        obtain ⟨_, a, ran⟩ := read
        exact .call (last' := { after with locals := [parameter].zip [value] }) (outcome := .stuck s!"no field {field}") given known rfl ⟨by simp, a + 1, by simp only [Language.Forms.run, ran, same, none]⟩ (by simp [Language.Forms.called])
    · next ending' other =>
      refine (Language.Forms.Stops.call (Language.Forms.Ends.stops ⟨ended, d, run⟩ ?_)).ends
      rintro value rfl
      exact other _ _ run

/-- Whether a pattern asks at most for a case, whatever its parts are, and so gives nothing a name. -/
def nameless : Pattern → Bool
  | .any => true
  | .case _ parts => parts.all (· matches .any)
  | _ => false
theorem nothing_held : ∀ {patterns : List Pattern} {parts : List Value} {held}, patterns.all (· matches .any) = true → Pattern.allHeld patterns parts = some held → held = []
  | [], [], _, _, is => by simpa [Pattern.allHeld] using is.symm
  | [], _ :: _, _, _, is | _ :: _, [], _, _, is => by simp [Pattern.allHeld] at is
  | pattern :: patterns, part :: parts, held, all, is => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    cases pattern <;> simp at all
    simp only [Pattern.allHeld, Pattern.held] at is
    split at is <;> cases is
    next one more first rest => cases first; rw [nothing_held (by simpa using all) rest]; rfl
theorem nameless_chosen : ∀ {patterns : List Pattern} {results : List Form} {value : Value} {held result}, patterns.all nameless = true → results.all (· matches .number _) = true → Language.Forms.chosen patterns results value = some (held, result) →
    held = [] ∧ ∃ n, result = Form.number n
  | [], _, _, _, _, _, _, is | _ :: _, [], _, _, _, _, _, is => by simp [Language.Forms.chosen] at is
  | pattern :: patterns, one :: results, value, held, result, plain, numbers, is => by
    simp only [List.all_cons, Bool.and_eq_true] at plain numbers
    simp only [Language.Forms.chosen] at is
    split at is
    · next found =>
      cases is
      refine ⟨?_, by cases one <;> simp at numbers; exact ⟨_, rfl⟩⟩
      cases pattern <;> simp only [nameless, Bool.false_eq_true, false_and] at plain
      · simpa [Pattern.held] using found.symm
      · cases value <;> simp only [Pattern.held] at found <;> try cases found
        split at found <;> try cases found
        exact nothing_held plain.1 found
    · exact nameless_chosen plain.2 numbers.2 is
/-- A call of a function that picks a number by its parameter's case ends as the match of what it is given does. -/
theorem pick_ends {name parameter : String} {patterns : List Pattern} {results : List Form} {form : Form} {state after : State} {ending : Language.Forms.Outcome}
    (known : program.function key = some ⟨name, [parameter], .fits (.name parameter) patterns results⟩) (plain : patterns.all nameless = true) (numbers : results.all (· matches .number _) = true)
    (h : Language.Forms.Ends program state (.fits form patterns results) after ending) : Language.Forms.Ends program state (.call key [form]) after ending := by
  obtain ⟨ended, d, run⟩ := h
  cases d with
  | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
  | succ d =>
    unfold Language.Forms.run at run
    simp only at run
    split at run
    · next between value inner =>
      have given : Give program state [form] between [value] := .cons ⟨by simp, d, inner⟩ .nil
      have read : Language.Forms.Ends program { between with locals := [parameter].zip [value] } (.name parameter) { between with locals := [parameter].zip [value] } (.value value) := .name (by simp [State.read])
      split at run
      · next held result picked =>
        obtain ⟨rfl, n, rfl⟩ := nameless_chosen plain numbers picked
        cases d with
        | zero => simp only [Language.Forms.run, Prod.mk.injEq] at run; exact absurd run.2.symm ended
        | succ d =>
          cases run
          exact .call given known rfl (.fits read picked .number) (by simp [Language.Forms.called])
      · next picked =>
        cases run
        obtain ⟨_, a, ran⟩ := read
        exact .call (last' := { after with locals := [parameter].zip [value] }) (outcome := .value .nothing) given known rfl ⟨by simp, a + 1, by simp only [Language.Forms.run, ran, picked]⟩ (by simp [Language.Forms.called])
    · next ending' other =>
      refine (Language.Forms.Stops.call (Language.Forms.Ends.stops ⟨ended, d, run⟩ ?_)).ends
      rintro value rfl
      exact other _ _ run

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
theorem stops_fits {held : List (String × Value)} {results : List Form} {value : Value} {ending : Language.Forms.Outcome} {state between after : State} (asked : Give program state [subject] between [value])
    (first : Language.Forms.chosen patterns results value = some (held, picked)) (arm : Language.Forms.Stops program (between.hold held) [picked] after ending) :
    Language.Forms.Stops program state [.fits subject patterns results] after ending :=
  (Language.Forms.Ends.fits asked.ends first arm.ends).stops fun value same => Language.Forms.Stops.no_value (value := value) (same ▸ arm)
/-- How a match of sieves goes on: with the result of the first one that fits, its names taken, or with nothing where none does. -/
theorem sifts_ends {sieves : List Sieve} {results : List Form} {value : Value} {taken : List (String × Taken)} {ending : Language.Forms.Outcome} {state between after : State} (asked : Give program state [subject] between [value])
    (first : sifted between.objects sieves results value = (.fits taken, picked) ∨ (sifted between.objects sieves results value = (.no, picked) ∧ taken = [] ∧ picked = .nothing))
    (arm : Language.Forms.Ends program (between.takes taken) picked after ending) : Language.Forms.Ends program state (.sifts subject sieves results) after ending := by
  rcases first with first | ⟨first, rfl, rfl⟩
  · exact asked.ends.sifts first arm
  · obtain ⟨finished, a, h⟩ := asked.ends
    obtain ⟨_, b, g⟩ := arm
    have g' : (after, ending) = (between, .value .nothing) := by
      cases b with
      | zero => simp only [Language.Forms.run] at g; cases g; rename_i no; exact absurd rfl no
      | succ b => exact g.symm
    cases g'
    exact ⟨by simp, a + 1, by simp only [Language.Forms.run, h, first]⟩
theorem stops_choose {truth : Bool} {ending : Language.Forms.Outcome} {state between after : State} (asked : Give program state [condition] between [.truth truth]) (arm : Language.Forms.Stops program between [if truth then yes else no] after ending) :
    Language.Forms.Stops program state [.choose condition yes no] after ending :=
  (Language.Forms.Ends.choose asked.ends arm.ends).stops fun value same => Language.Forms.Stops.no_value (value := value) (same ▸ arm)

end Language.Wasm
