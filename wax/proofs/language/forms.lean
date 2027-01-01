/- What a program means: the forms of wax/kernel/forms.wax as data, as the emitter takes them, and the run of a form. A
   run is given a depth and says when the depth ends it, so it is a total function, and one that `#eval` runs. -/
import host
namespace Language.Forms
open Language.Host

/-- What an arm of a match asks of a value: a case's parts each fit a pattern of their own; a name holds what stands there. -/
inductive Pattern where
  | any
  | name (key : String)
  | number (value : Int)
  | truth (value : Bool)
  | text (value : String)
  | case (word : String) (parts : List Pattern)
deriving Repr, Inhabited

/-- What an arm of a match asks where no pattern says it: a list's first and last items each fit a sieve of their own, and those between
    them, where a list has any there, are a new list that a name may hold; a value inside one of another case, as a node is inside those that
    hold its facts, is looked at without that case. -/
inductive Sieve where
  | whole (pattern : Pattern)
  | case (word : String) (inside : Option String) (parts : List Sieve)
  | list (before : List Sieve) (rest : Option Pattern) (after : List Sieve)
deriving Repr, Inhabited

/-- A form after typing and erasure. Names are the places of their definitions, as the emitter reads them. -/
inductive Form where
  | number (value : Int)
  | truth (value : Bool)
  | text (value : String)
  | nothing
  | name (key : String)
  | block (statements : List Form)
  | set (key : String) (value : Form)
  | call (function : String) (arguments : List Form)
  | choose (condition yes no : Form)
  | loop (condition body : Form)
  | count (key : String) (limit body : Form)
  | give (value : Form)
  | leave
  | again
  | prim (operation : String) (arguments : List Form)
  /-- A value of a case of an enum, with its parts in the order they are declared. -/
  | case (word : String) (parts : List Form)
  /-- The result of the first of these patterns that the subject fits, its names holding their parts. -/
  | fits (subject : Form) (patterns : List Pattern) (results : List Form)
  /-- The same for sieves. -/
  | sifts (subject : Form) (sieves : List Sieve) (results : List Form)
  /-- A new instance of a class. -/
  | record (word : String) (fields : List String) (parts : List Form)
  | get (subject : Form) (field : String)
  | put (subject : Form) (field : String) (value : Form)
  /-- A new list of these items. -/
  | listed (items : List Form)
  /-- A function as a value: these variables of the running function are held in it, by the names its body reads. -/
  | function (key : String) (captured : List String)
  | apply (function : Form) (arguments : List Form)
  /-- A variable of the program's own, read and written from every function. -/
  | shared (key : String)
  | share (key : String) (value : Form)
  /-- A constant's value, computed where it is first asked for and shared from then on. -/
  | kept (key : String) (value : Form)
  /-- What the body gives, or where it raises a text what the handler gives, the text held under this name. -/
  | tried (body : Form) (key : String) (handler : Form)
  /-- A form the export has no case for; a run that meets it is stuck. -/
  | other (word : String)
deriving Repr, Inhabited

structure Function where
  key : String
  parameters : List String
  body : Form
deriving Repr, Inhabited

/-- How much room a program has: no end of it; a machine's, whose memory ends, so where an int or a list grows too large nothing is said of the
    run, nor where an operation gives an int past a word that is not among those it keeps; or a machine's words alone, so nothing is said either
    where an operation on ints needs more than one instruction. -/
inductive Room where
  | endless | machine (kept : List Int) | words
  deriving DecidableEq, Repr

structure Case where
  key : String
  enum : String
  tag : Nat
  parts : List String
/-- A class: its word, its fields' names, its instances' tag and the fields' types. -/
structure Class where
  word : String
  fields : List String
  tag : Nat
  parts : List String
/-- How deep a proof follows the runs of these functions: of one that goes deeper it says nothing. -/
structure Reach where
  depth : Nat
  functions : List String
  /-- Functions that only ever fail: a proof follows neither them nor what their arguments do. -/
  refusing : List String := []
deriving Repr, Inhabited
structure Program where
  functions : List Function
  statements : List Form
  room : Room := .endless
  /-- Read by proofs alone, never by a run: without one, a proof about a form says that it ends. -/
  reach : Option Reach := none
deriving Repr, Inhabited
/-- The statements of a program past its first ones. They give nothing: where the last keeps a constant, its value is dropped. -/
def Program.past (program : Program) (first : Nat) : Form := .block (program.statements.drop first ++ match program.statements.getLast? with
  | some (.share ..) => [.nothing]
  | _ => [])

inductive Value where
  | int (value : Int)
  /-- a machine's word that is the word of no int -/
  | bare (value : Int)
  | truth (value : Bool)
  | text (value : String)
  /-- An instance of a class, by its place among the objects: two instances with equal fields are two. -/
  | object (address : Nat)
  /-- A value of a case never changes, so it is its parts. -/
  | case (word : String) (parts : List Value)
  | function (key : String) (captured : List (String × Value))
  | nothing
deriving Repr, BEq, Inhabited

mutual
/-- What a pattern's names hold where the value fits it. -/
def Pattern.held : Pattern → Value → Option (List (String × Value))
  | .any, _ => some []
  | .name key, value => some [(key, value)]
  | .number wanted, .int value => if value = wanted then some [] else none
  | .truth wanted, .truth value => if value = wanted then some [] else none
  | .text wanted, .text value => if value = wanted then some [] else none
  | .case word patterns, .case found parts => if found = word then Pattern.allHeld patterns parts else none
  | _, _ => none
def Pattern.allHeld : List Pattern → List Value → Option (List (String × Value))
  | [], [] => some []
  | pattern :: patterns, part :: parts => match pattern.held part, Pattern.allHeld patterns parts with
    | some first, some more => some (first ++ more)
    | _, _ => none
  | _, _ => none
end
/-- The first of these patterns the value fits: what its names hold, and its result. -/
def chosen : List Pattern → List Form → Value → Option (List (String × Value) × Form)
  | pattern :: patterns, result :: results, value => match pattern.held value with
    | some held => some (held, result)
    | none => chosen patterns results value
  | _, _, _ => none

/-- What changes in place: an instance of a class or a list. -/
inductive Object where
  | record (word : String) (fields : List (String × Value))
  | list (items : List Value)
  /-- One a proof leaves out: no run makes it, and one that asks for it is stuck. -/
  | hidden
deriving Repr, BEq, Inhabited
def Object.fields : Object → List (String × Value)
  | .record _ fields => fields
  | _ => []

/-- What a name of a sieve holds: a part of the value, or the items of a new list. -/
inductive Taken where
  | value (value : Value)
  | rest (items : List Value)
mutual
/-- The value inside those of this case, each the first part of the one around it. -/
def Value.unwrapped (word : String) : Value → Value
  | .case found parts => if found = word then Value.firstUnwrapped word parts else .case found parts
  | value => value
def Value.firstUnwrapped (word : String) : List Value → Value
  | part :: _ => part.unwrapped word
  | [] => .nothing
end
/-- What a pattern of a case looks at. -/
def Value.within : Option String → Value → Value
  | some around, value => value.unwrapped around
  | none, value => value
/-- The items a name of a list pattern holds. -/
def Pattern.rests : Option Pattern → List Value → List (String × Taken)
  | some (.name key), items => [(key, .rest items)]
  | _, _ => []
/-- Whether a list of this many items has one for each of these, and no more unless a rest may hold them. -/
def enough (fixed : Nat) (rest : Option Pattern) (count : Nat) : Bool := if rest.isSome then fixed ≤ count else count == fixed
/-- Whether a value fits a sieve, and what its names hold then; of a value that is no list a sieve for a list says nothing. -/
inductive Fitting where
  | fits (taken : List (String × Taken))
  | no
  | unsaid
/-- Both fit, the second looked at only where the first does. -/
def Fitting.and : Fitting → Fitting → Fitting
  | .fits first, .fits more => .fits (first ++ more)
  | .fits _, other => other
  | other, _ => other
/-- The items of the list a value is. -/
def itemsAt (objects : List Object) : Value → Option (List Value)
  | .object address => match objects[address]? with
    | some (.list items) => some items
    | _ => none
  | _ => none
mutual
/-- How a value fits a sieve among these objects. -/
def Sieve.held (objects : List Object) : Sieve → Value → Fitting
  | .whole pattern, value => match pattern.held value with
    | some held => .fits (held.map fun one => (one.1, .value one.2))
    | none => .no
  | .case word inside parts, value => match value.within inside with
    | .case found values => if found = word then Sieve.allHeld objects parts values else .no
    | _ => .no
  | .list before rest after, value => match itemsAt objects value with
    | some items => if enough (before.length + after.length) rest items.length then
        (Sieve.allHeld objects before (items.take before.length)).and (.and (.fits (Pattern.rests rest ((items.drop before.length).take (items.length - (before.length + after.length)))))
          (Sieve.allHeld objects after (items.drop (items.length - after.length))))
      else .no
    | none => .unsaid
def Sieve.allHeld (objects : List Object) : List Sieve → List Value → Fitting
  | [], [] => .fits []
  | sieve :: sieves, part :: parts => (sieve.held objects part).and (Sieve.allHeld objects sieves parts)
  | _, _ => .no
end
/-- How the value fits the first of these sieves it fits, and that one's result. -/
def sifted (objects : List Object) : List Sieve → List Form → Value → Fitting × Form
  | sieve :: sieves, result :: results, value => match sieve.held objects value with
    | .no => sifted objects sieves results value
    | fitting => (fitting, result)
  | _, _, _ => (.no, .nothing)
theorem Fitting.and_fits {one two : Fitting} {taken : List (String × Taken)} (h : one.and two = .fits taken) : ∃ first more, one = .fits first ∧ two = .fits more ∧ taken = first ++ more := by
  cases one <;> cases two <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩
theorem Sieve.held_whole {objects : List Object} {pattern : Pattern} {value : Value} {taken : List (String × Taken)} (h : (Sieve.whole pattern).held objects value = .fits taken) :
    ∃ held, pattern.held value = some held ∧ taken = held.map fun one => (one.1, .value one.2) := by
  simp only [Sieve.held] at h
  split at h <;> cases h; exact ⟨_, ‹_›, rfl⟩
theorem Sieve.held_case {objects : List Object} {inside : Option String} {parts : List Sieve} {value : Value} {taken : List (String × Taken)} (h : (Sieve.case word inside parts).held objects value = .fits taken) :
    ∃ values, value.within inside = .case word values ∧ Sieve.allHeld objects parts values = .fits taken := by
  simp only [Sieve.held] at h
  split at h
  · next is =>
    split at h
    · next same => exact ⟨_, same ▸ is, h⟩
    · cases h
  · cases h
theorem Sieve.held_list {objects : List Object} {before after : List Sieve} {rest : Option Pattern} {value : Value} {taken : List (String × Taken)} (h : (Sieve.list before rest after).held objects value = .fits taken) :
    ∃ items first last, itemsAt objects value = some items ∧ enough (before.length + after.length) rest items.length = true ∧
      Sieve.allHeld objects before (items.take before.length) = .fits first ∧ Sieve.allHeld objects after (items.drop (items.length - after.length)) = .fits last ∧
      taken = first ++ (Pattern.rests rest ((items.drop before.length).take (items.length - (before.length + after.length))) ++ last) := by
  simp only [Sieve.held] at h
  split at h <;> try cases h
  next there =>
  split at h <;> try cases h
  next fit =>
  obtain ⟨_, _, one, more, rfl⟩ := Fitting.and_fits h
  obtain ⟨_, _, same, two, rfl⟩ := Fitting.and_fits more
  cases same; exact ⟨_, _, _, there, fit, one, two, rfl⟩

/-- What a run changes: the variables of the function that runs, the program's own, the objects, and what it shares with the host. -/
structure State where
  locals : List (String × Value) := []
  globals : List (String × Value) := []
  objects : List Object := []
  world : World := {}
deriving Inhabited

/-- How a form ends: with its value; leaving its function, its loop or its loop's round; raising; stopped by the
    machine, as a division by zero is; stuck where wax gives no meaning; or at the end of its depth. -/
inductive Outcome where
  | value (value : Value)
  | given (value : Value)
  | left
  | next
  | raised (value : Value)
  | stopped (why : String)
  | stuck (why : String)
  | deeper
deriving Repr, BEq, Inhabited

/-- Whether a proof takes a call of this function as the failure it is. -/
def Program.refuses (program : Program) (key : String) : Bool := match program.reach with
  | some reach => reach.refusing.contains key
  | none => false
/-- The endings of a run that comes to nothing. -/
def Outcome.fails : Outcome → Prop
  | .raised _ | .stopped _ | .stuck _ => True
  | _ => False

def Program.function (program : Program) (key : String) : Option Function := program.functions.find? (·.key == key)

def State.read (state : State) (key : String) : Option Value := state.locals.lookup key

def replaced (key : String) (value : Value) (variables : List (String × Value)) : List (String × Value) :=
  (key, value) :: variables.filter (·.1 != key)

def State.write (state : State) (key : String) (value : Value) : State := { state with locals := replaced key value state.locals }
def State.share (state : State) (key : String) (value : Value) : State := { state with globals := replaced key value state.globals }

/-- These names written in turn. -/
def State.hold (state : State) (held : List (String × Value)) : State := held.foldl (fun state (key, value) => state.write key value) state
def State.made (state : State) (object : Object) : State × Outcome :=
  ({ state with objects := state.objects ++ [object] }, .value (.object state.objects.length))
/-- One name given what it holds, a rest as a new list. -/
def State.take (state : State) (key : String) : Taken → State
  | .value value => state.write key value
  | .rest items => (state.made (.list items)).1.write key (.object state.objects.length)
def State.takes (state : State) (taken : List (String × Taken)) : State := taken.foldl (fun state (key, taken) => state.take key taken) state
/-- What stands in a field of the object a value is. -/
def State.part (state : State) (field : String) : Value → Option Value
  | .object address => state.objects[address]?.bind (·.fields.lookup field)
  | _ => none
def State.changed (state : State) (field : String) : List Value → State × Outcome
  | [.object address, value] => match state.objects[address]? with
    | some (.record word fields) => ({ state with objects := state.objects.set address (.record word (replaced field value fields)) }, .value value)
    | _ => (state, .stuck s!"the field {field} of no object")
  | _ => (state, .stuck s!"the field {field} of no object")
def State.items (state : State) (address : Nat) : Option (List Value) := match state.objects[address]? with
  | some (.list items) => some items
  | _ => none

/-! Two ints bit by bit, a negative one as its two's complement without end. -/
def bitsAnd : Int → Int → Int
  | .ofNat a, .ofNat b => (a &&& b : Nat)
  | .ofNat a, .negSucc b => (a ^^^ (a &&& b) : Nat)
  | .negSucc a, .ofNat b => (b ^^^ (b &&& a) : Nat)
  | .negSucc a, .negSucc b => .negSucc (a ||| b)
def bitsXor : Int → Int → Int
  | .ofNat a, .ofNat b => (a ^^^ b : Nat)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => (a ^^^ b : Nat)

def bitsOr : Int → Int → Int
  | .ofNat a, .ofNat b => (a ||| b : Nat)
  | .ofNat a, .negSucc b => .negSucc (b ^^^ (b &&& a))
  | .negSucc a, .ofNat b => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

/-- A shift to the left by so many bits; by fewer than none it goes to the right, and what is shifted out is lost. -/
def shifted (a n : Int) : Int := if n < 0 then a >>> (-n).toNat else a * 2 ^ n.toNat
theorem shifted_left (a : Int) (n : Nat) : shifted a n = a * 2 ^ n := by simp [shifted, Int.not_lt.mpr (Int.natCast_nonneg n)]
theorem shifted_right (a : Int) (n : Nat) : shifted a (-n) = a >>> n := by
  cases n with
  | zero => simp [shifted]
  | succ n => rw [shifted, ite_eq_left (by omega)]; simp

/-- Reading a byte at a place outside of its text means nothing: no code asks whether the place is one of the text's. Nor does a part of a text
    that does not begin and end with whole characters of it. -/
def pastText : String := "a byte past a text's end"
/-- The 64-bit word of an int is said to hold it where the int needs no more than 63 bits, its sign one of them. -/
def pastWord : String := "an int past a machine's word, or a word where an int is asked"
def pastMemory : String := "a place past the end of the memory"
/-- What the library makes a text with and shares its bytes by: a text of the forms never changes and has no place, so they give these no meaning.
    Nor is there a number with a fraction among their values, or a word of 32 bits with a sign; and what compares two values by their parts is not said here. -/
def unmeant : List String := ["array.new_default", "array.set", "array.copy", "ref.eq", "same_parts",
  "f64.add", "f64.sub", "f64.mul", "f64.div", "f64.neg", "f64.floor", "f64.ceil", "f64.eq", "f64.ne", "f64.lt", "f64.gt", "f64.ge",
  "f64.convert_i64_s", "f64.promote_f32", "f64.reinterpret_i64", "i64.reinterpret_f64", "i64.trunc_f64_s", "function_name",
  "args_sizes_get", "args_get", "environ_sizes_get", "environ_get", "path_open", "fd_seek", "fd_read", "fd_close", "fd_readdir", "clock_time_get", "random_get", "foreign"]
/-- The operations that also name types, after their operands: whether a value held as any of several is of one of these, that value taken as one,
    and a value made one; and a number with a fraction, by its digits. They have a meaning where the one type is `int`. -/
def naming : List String := ["boxed_test", "held_value", "cast", "f64.const"]
def noMeaning : String := "an operation the forms give no meaning to"
def inWord (n : Int) : Bool := -2 ^ 62 ≤ n ∧ n < 2 ^ 62
/-- What a machine's word says as a number: an int, or a word that is none. -/
def ofWord (n : Int) : Value := if inWord n then .int n else .bare n
/-- The number in a value's own word. -/
def Value.inside : Value → Option Int
  | .int n => if inWord n then some n else none
  | .bare n => some n
  | _ => none
/-- A machine's own operations on words, as whole numbers before they are cut to 64 bits. -/
def wordRows : List (String × (Int → Int → Int)) :=
  [("i64.add", (· + ·)), ("i64.sub", (· - ·)), ("i64.mul", (· * ·)), ("i64.and", bitsAnd), ("i64.or", bitsOr), ("i64.xor", bitsXor),
   ("i64.shl", fun a n => shifted a (n % 64)), ("i64.shr_s", fun a n => shifted a (-(n % 64))),
   ("i64.shr_u", fun a n => shifted (a % 2 ^ 64) (-(n % 64)))]
/-- What such an operation gives; it asks for no room. An operation on ints says nothing of a word that is none. -/
def worded (name : String) (values : List Value) : Outcome := match wordRows.lookup name, values with
  | some row, [a, b] => match a.inside, b.inside with
    | some a, some b => .value (ofWord ((row a b).bmod (2 ^ 64)))
    | _, _ => .stuck pastWord
  | _, values => .stuck (if unmeant.contains name || naming.contains name then noMeaning else if values.any (· matches .bare _) then pastWord else s!"the operation {name} on these values")
/-- The characters that fill the first so many bytes, and the ones after them. -/
def filling : Nat → List Char → Option (List Char × List Char)
  | 0, chars => some ([], chars)
  | _ + 1, [] => none
  | n + 1, char :: chars => if char.utf8Size ≤ n + 1 then (filling (n + 1 - char.utf8Size) chars).map fun (first, rest) => (char :: first, rest) else none
/-- The part of a text from the one byte up to the other. -/
def viewed (text : String) (start stop : Int) : Option String :=
  if 0 ≤ start ∧ start ≤ stop then (filling start.toNat text.toList).bind fun (_, rest) => (filling (stop - start).toNat rest).map fun (part, _) => String.ofList part else none
theorem filling_is : ∀ {chars : List Char} {n : Nat} {first rest : List Char}, filling n chars = some (first, rest) → chars = first ++ rest ∧ first.utf8Encode.size = n
  | _, 0, _, _, h => by simp only [filling, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | [], _ + 1, _, _, h => by simp [filling] at h
  | char :: chars, n + 1, first, rest, h => by
    unfold filling at h
    split at h <;> try cases h
    next fits =>
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨more, _, is, rfl, rfl⟩ := h
    obtain ⟨rfl, size⟩ := filling_is is
    refine ⟨rfl, ?_⟩
    have one : [char].utf8Encode.size = char.utf8Size := by simp [List.utf8Encode]
    rw [List.utf8Encode_cons, ByteArray.size_append, one, size]; omega
/-- A part of a text stands between what is before it and what is after it. -/
theorem viewed_is (h : viewed text start stop = some part) : ∃ before after, text = before ++ part ++ after ∧ start = before.toUTF8.size ∧ stop = start + part.toUTF8.size := by
  unfold viewed at h
  split at h <;> try cases h
  next order =>
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
  obtain ⟨before, _, one, part', after, two, rfl⟩ := h
  obtain ⟨all, first_size⟩ := filling_is one
  obtain ⟨rfl, size⟩ := filling_is two
  refine ⟨String.ofList before, String.ofList after, ?_, ?_, ?_⟩
  · rw [← String.toList_inj]; simp [all]
  · show start = (String.ofList before).toByteArray.size; rw [String.toByteArray_ofList, first_size]; omega
  · show stop = start + (String.ofList part').toByteArray.size; rw [String.toByteArray_ofList, size]; omega
/-- What is asked of one word, whether two objects are one, what makes a text of a word or of a part of a text, and the operations on two words. -/
def of_word : String → List Value → Outcome
  | "same_object", [.object a, .object b] => .value (.truth (a = b))
  | "same_object", [.nothing, .nothing] => .value (.truth true)
  | "same_object", [.object _, .nothing] | "same_object", [.nothing, .object _] => .value (.truth false)
  | "same_object", [.case _ _, .case _ _] => .stuck noMeaning
  | "int.small", [.int a] => .value (.truth (inWord a))
  | "int.small", [.bare _] => .value (.truth false)
  /- the library's `text (int)`, taken by its meaning: its own forms write bytes into a text before it is whole -/
  | "int.text", [.int a] => if inWord a then .value (.text (toString a)) else .stuck pastWord
  | "int.reinterpret_i64", [.int a] | "i64.reinterpret_int", [.int a] => .value (.int a)
  | "int.reinterpret_i64", [.bare a] | "i64.reinterpret_int", [.bare a] => .value (.bare a)
  | "int.of_i64", [.int a] | "i64.of_int", [.int a] => if inWord a then .value (.int a) else .stuck pastWord
  /- a missing value and one of another type are said nothing of -/
  | "boxed_test", [.int _, .text "int"] => .value (.truth true)
  | "held_value", [.int a, .text "int"] => .value (.int a)
  /- a code point is the lower half of its int's word -/
  | "i32.wrap_i64", [.int a] | "i64.extend_i32_u", [.int a] => if 0 ≤ a ∧ a < 2 ^ 32 then .value (.int a) else .stuck pastWord
  | "i64.extend_i32_s", [.int a] => if -2 ^ 31 ≤ a ∧ a < 2 ^ 32 then .value (.int (a.bmod (2 ^ 32))) else .stuck pastWord
  | "text.view", [.text a, .int start, .int stop] => match viewed a start stop with
    | some part => .value (.text part)
    | none => .stuck pastText
  | name, values => worded name values
/-- What the operations the slice uses compute; an int is any whole number (kernel/primitives.wax INT_ROWS). -/
def operation : String → List Value → Outcome
  | "int.add", [.int a, .int b] => .value (.int (a + b))
  | "int.sub", [.int a, .int b] => .value (.int (a - b))
  | "int.mul", [.int a, .int b] => .value (.int (a * b))
  | "int.div", [.int a, .int b] => if b = 0 then .stopped "a division by zero" else .value (.int (a.tdiv b))
  | "int.rem", [.int a, .int b] => if b = 0 then .stopped "a division by zero" else .value (.int (a.tmod b))
  | "int.lt", [.int a, .int b] => .value (.truth (a < b))
  | "int.le", [.int a, .int b] => .value (.truth (a ≤ b))
  | "int.gt", [.int a, .int b] => .value (.truth (a > b))
  | "int.ge", [.int a, .int b] => .value (.truth (a ≥ b))
  | "i64.eq", [.int a, .int b] => .value (.truth (a = b))
  | "i64.ne", [.int a, .int b] => .value (.truth (a ≠ b))
  | "int.and", [.int a, .int b] => .value (.int (bitsAnd a b))
  | "int.or", [.int a, .int b] => .value (.int (bitsOr a b))
  | "int.xor", [.int a, .int b] => .value (.int (bitsXor a b))
  | "int.shl", [.int a, .int n] => .value (.int (shifted a n))
  | "int.shr", [.int a, .int n] => .value (.int (shifted a (-n)))
  | "ref.is_null", [a] => .value (.truth (a matches .nothing))
  | "text.equal", [.text a, .text b] => .value (.truth (a = b))
  | "tag_equal", [.case a [], .case b []] => .value (.truth (a = b))
  | "text.join", [.text a, .text b] => .value (.text (a ++ b))
  | "optional_value", [.nothing] => .stopped "a value that is missing"
  | "optional_value", [a] | "box", [a] => .value a
  | "raise_text", [.text a] => .raised (.text a)
  | "i32.eqz", [.truth a] => .value (.truth (!a))
  | "array.len", [.text a] => .value (.int a.toUTF8.size)
  | "array.get_u", [.text a, .int place] => if place < 0 then .stuck pastText else match a.toUTF8.toList[place.toNat]? with
    | some byte => .value (.int byte.toNat)
    | none => .stuck pastText
  | name, values => of_word name values

/-- How a run ends of which nothing is said. -/
def unsaid : String := "nothing is said of this run"
/-- What wax says of a list's place that holds no item. -/
def noItem : Outcome := .raised (.text "this list has no item at this place")
/-- What wax says where the last item of an empty list is asked for. -/
def noneLeft : Outcome := .raised (.text "pop of an empty list")
/-- What is done with an int as a word of 32 bits. -/
def low (world : World) (n : Int) (go : UInt32 → World × Outcome) : World × Outcome :=
  if 0 ≤ n ∧ n < 2 ^ 32 then go (UInt32.ofNat n.toNat) else (world, .stuck pastMemory)
def met (world : World) : Option World → World × Outcome
  | some after => (after, .value .nothing)
  | none => (world, .stuck pastMemory)
/-- The bytes before a text's in the memory. -/
def heldBefore : Nat := 16
/-- What the operations on the memory do, and the host's calls. -/
def outside (world : World) : String → List Value → World × Outcome
  | "i32.load", [.int place] => low world place fun place => match world.word place.toNat with
    | some word => (world, .value (.int word))
    | none => (world, .stuck pastMemory)
  | "i32.load8_u", [.int place] => low world place fun place => match world.bytes place.toNat 1 with
    | some bytes => (world, .value (.int (number bytes)))
    | none => (world, .stuck pastMemory)
  | "i32.store", [.int place, .int word] => low world place fun place =>
    if inWord word then met world (world.put place.toNat (letters (UInt32.ofNat (word % 2 ^ 32).toNat))) else (world, .stuck pastWord)
  | "i32.store8", [.int place, .int byte] => low world place fun place =>
    if inWord byte then met world (world.put place.toNat [UInt8.ofNat (byte % 2 ^ 8).toNat]) else (world, .stuck pastWord)
  | "memory_held", [.int count] => if 0 ≤ count ∧ count < 2 ^ 31 then (world.grown ((page + heldBefore + count.toNat) / page), .value .nothing) else (world, .stuck pastMemory)
  | "fd_write", [.int file, .int buffers, .int count, .int moved] =>
    low world file fun file => low world buffers fun buffers => low world count fun count => low world moved fun moved =>
      match world.write file buffers.toNat count.toNat moved.toNat with
      | some (after, error) => (after, .value (.int error.toNat))
      | none => (world, .stuck pastMemory)
  | "proc_exit", [.int status] => low world status fun status => (world.exit status, .stopped "the program has ended")
  | name, values => (world, operation name values)
/-- What the operations on lists do; a place counts from 0. -/
def State.operate (state : State) : String → List Value → State × Outcome
  | "list_count", [.object address] => match state.items address with
    | some items => (state, .value (.int items.length))
    | none => (state, .stuck "the count of no list")
  | "list_item", [.object address, .int place] => match state.items address with
    | some items => (state, if place < 0 then noItem else (items[place.toNat]?.map Outcome.value).getD noItem)
    | none => (state, .stuck "an item of no list")
  | "list_add", [.object address, value] => match state.items address with
    | some items => ({ state with objects := state.objects.set address (.list (items ++ [value])) }, .value .nothing)
    | none => (state, .stuck "an item added to no list")
  | "list_set", [.object address, .int place, value] => match state.items address with
    | some items => if ¬ (0 ≤ place ∧ place < items.length) then (state, noItem) else ({ state with objects := state.objects.set address (.list (items.set place.toNat value)) }, .value .nothing)
    | none => (state, .stuck "an item set in no list")
  | "list_pop", [.object address] => match state.items address with
    | some items => match items.getLast? with
      | some last => ({ state with objects := state.objects.set address (.list items.dropLast) }, .value last)
      | none => (state, noneLeft)
    | none => (state, .stuck "the last item of no list")
  | "list_slice", [.object address, .int start, .int count] => match state.items address with
    | some items => if 0 ≤ start ∧ 0 ≤ count ∧ start + count ≤ items.length then state.made (.list ((items.drop start.toNat).take count.toNat)) else (state, noItem)
    | none => (state, .stuck "a slice of no list")
  | name, values => ({ state with world := (outside state.world name values).1 }, (outside state.world name values).2)

/-- The least length of a list a machine is not said to add to or write in: so many items of 4 bytes fill the 4 GB a module's objects may take. -/
def leastUnsaidLength : Nat := 2 ^ 30
/-- The least number of bytes no text of a machine has: an array has fewer items. -/
def leastUnsaidBytes : Nat := 2 ^ 32
/-- The least number of bits of an int a machine is not said to compute: 128 MB of digits. -/
def leastUnsaidBits : Nat := 2 ^ 30
/-- Whether an operation needs more room than a machine is said to have, reads where nothing is said to stand, or has no meaning. -/
def State.outgrown (state : State) : String → List Value → Bool
  | "list_set", [_, .bare _, _] => true
  | "list_add", .object address :: _ | "list_set", .object address :: _ => (state.items address).any (leastUnsaidLength ≤ ·.length)
  | "text.join", [.text a, .text b] => leastUnsaidBytes ≤ a.toUTF8.size + b.toUTF8.size
  | name, values => match (state.operate name values).2 with
    | .value (.int n) => leastUnsaidBits ≤ n.natAbs.log2
    | .stuck why => why = pastText ∨ why = pastWord ∨ why = pastMemory ∨ why = noMeaning
    | _ => false
/-- Whether the machine's own instruction does this operation on ints: they and the result are small, and a product's factors are smaller yet; a shift is of a small int by less than its bits. -/
def inside : String → List Value → Bool
  | "int.mul", [.int a, .int b] => -2 ^ 30 ≤ a ∧ a < 2 ^ 30 ∧ -2 ^ 30 ≤ b ∧ b < 2 ^ 30
  | "int.shl", [.int a, .int n] => inWord a ∧ 0 ≤ n ∧ n < 62 ∧ inWord (a * 2 ^ n.toNat)
  | "int.shr", [.int a, .int n] => inWord a ∧ 0 ≤ n ∧ n < 62
  | "int.add", [.int a, .int b] => inWord a ∧ inWord b ∧ inWord (a + b)
  | "int.sub", [.int a, .int b] => inWord a ∧ inWord b ∧ inWord (a - b)
  | "int.div", [.int a, .int b] => inWord a ∧ inWord b ∧ inWord (a.tdiv b)
  | "int.rem", [.int a, .int b] | "int.lt", [.int a, .int b] | "int.le", [.int a, .int b] | "int.gt", [.int a, .int b] | "int.ge", [.int a, .int b]
  | "int.and", [.int a, .int b] | "int.or", [.int a, .int b] | "int.xor", [.int a, .int b] => inWord a ∧ inWord b
  /- of what the program shares with the host nothing is said in words alone -/
  | "i32.load", _ | "i32.load8_u", _ | "i32.store", _ | "i32.store8", _ | "memory_held", _ | "fd_write", _ | "proc_exit", _ => false
  | _, _ => true
/-- The operations bit by bit: of them nothing is said past the machine's own instruction. -/
def bitwise : List String := ["int.and", "int.or", "int.xor", "int.shl", "int.shr"]
/-- Whether a machine that keeps these ints past a word does an operation by its own code and has a place for what it gives. -/
def keeps (kept : List Int) (name : String) (outcome : Outcome) : Bool := !bitwise.contains name && match outcome with
  | .value (.int n) => inWord n || kept.contains n
  | _ => true
/-- Whether nothing is said of this operation in the room the program has. -/
def Program.outgrown (program : Program) (state : State) (name : String) (values : List Value) : Bool := match program.room with
  | .endless => false
  | .machine kept => state.outgrown name values || !(inside name values || keeps kept name (state.operate name values).2)
  | .words => state.outgrown name values || !inside name values
def Program.operate (program : Program) (state : State) (name : String) (values : List Value) : State × Outcome :=
  if program.outgrown state name values then (state, .stuck unsaid) else state.operate name values
/-- The program on a machine, or in its words alone. -/
def Program.within (program : Program) (room : Room) : Program := { program with room }

/-- What a `try` takes of an ending: a raised text. -/
def Outcome.caught : Outcome → Option Value
  | .raised (.text said) => some (.text said)
  | _ => none

/-- Runs forms in turn; the values where each gave one, else how the first that gave none ended. -/
def runAll (run : State → Form → State × Outcome) : State → List Form → State × (List Value ⊕ Outcome)
  | state, [] => (state, .inl [])
  | state, form :: forms =>
    match run state form with
    | (state, .value value) =>
      match runAll run state forms with
      | (state, .inl values) => (state, .inl (value :: values))
      | (state, .inr ending) => (state, .inr ending)
    | (state, ending) => (state, .inr ending)

/-- What a block of these values gives: its last one's. -/
def last (values : List Value) : Value := values.getLastD .nothing

/-- A call's result: the body's value or the value a return in it gives. A loop is left only from inside it. -/
def called : Outcome → Outcome
  | .given value => .value value
  | .left => .stuck "a break outside a loop"
  | .next => .stuck "a continue outside a loop"
  | ending => ending

/-- How a loop goes on after a round of its body: yes for one more round, else how the loop ends. -/
def roundEnds : Outcome → Bool ⊕ Outcome
  | .value _ => .inl true
  | .next => .inl true
  | .left => .inl false
  | ending => .inr ending

/-- The name a counted loop keeps its limit under, beside its place's. -/
def limitOf (key : String) : String := key ++ "·limit"
/-- A counted loop once its limit is kept: while the place lies below it, the place goes up by one and the body runs. -/
def counted (key : String) (body : Form) : Form :=
  .loop (.prim "int.lt" [.name key, .name (limitOf key)]) (.block [.set key (.prim "int.add" [.name key, .number 1]), body])
/-- The names a counted loop starts with. -/
def State.counting (state : State) (key : String) (limit : Int) : State := (state.write (limitOf key) (.int limit)).write key (.int 0)
/-- The least limit of which a counted loop's meaning is said: a machine word counts, and below this one a word is a big int's place. -/
def leastLimit : Int := -2 ^ 62
def Program.counts (program : Program) (limit : Int) : Prop := leastLimit ≤ limit ∧ (program.room = .words → inWord limit = true)
instance (program : Program) (limit : Int) : Decidable (program.counts limit) := by unfold Program.counts; infer_instance

/-- The run of a form, to a depth. -/
def run (program : Program) : Nat → State → Form → State × Outcome
  | 0, state, _ => (state, .deeper)
  | depth + 1, state, form =>
    match form with
    | .number value => (state, .value (.int value))
    | .truth value => (state, .value (.truth value))
    | .text value => (state, .value (.text value))
    | .nothing => (state, .value .nothing)
    | .name key =>
      match state.read key with
      | some value => (state, .value value)
      | none => (state, .stuck s!"{key} is read before it has a value")
    | .block statements =>
      match runAll (run program depth) state statements with
      | (state, .inl values) => (state, .value (last values))
      | (state, .inr ending) => (state, ending)
    | .set key value =>
      match run program depth state value with
      | (state, .value value) => (state.write key value, .value value)
      | ending => ending
    | .call key arguments =>
      match runAll (run program depth) state arguments with
      | (state, .inr ending) => (state, ending)
      | (state, .inl values) =>
        match program.function key with
        | none => (state, .stuck s!"no function {key}")
        | some function =>
          if function.parameters.length = values.length then
            let inside := { state with locals := function.parameters.zip values }
            let (after, ending) := run program depth inside function.body
            ({ after with locals := state.locals }, called ending)
          else (state, .stuck s!"{key} given {values.length} arguments")
    | .apply function arguments =>
      match runAll (run program depth) state (function :: arguments) with
      | (state, .inr ending) => (state, ending)
      | (state, .inl (.function key captured :: values)) =>
        match program.function key with
        | none => (state, .stuck s!"no function {key}")
        | some function =>
          if function.parameters.length = values.length then
            let (after, ending) := run program depth { state with locals := captured ++ function.parameters.zip values } function.body
            ({ after with locals := state.locals }, called ending)
          else (state, .stuck s!"{key} given {values.length} arguments")
      | (state, .inl _) => (state, .stuck "a call of no function")
    | .choose condition yes no =>
      match run program depth state condition with
      | (state, .value (.truth true)) => run program depth state yes
      | (state, .value (.truth false)) => run program depth state no
      | (state, .value _) => (state, .stuck "a choice by no truth")
      | ending => ending
    | .loop condition body =>
      match run program depth state condition with
      | (state, .value (.truth false)) => (state, .value .nothing)
      | (state, .value (.truth true)) =>
        let (state, ending) := run program depth state body
        match roundEnds ending with
        | .inl true => run program depth state (.loop condition body)
        | .inl false => (state, .value .nothing)
        | .inr ending => (state, ending)
      | (state, .value _) => (state, .stuck "a loop by no truth")
      | ending => ending
    | .count key limit body =>
      match run program depth state limit with
      | (state, .value (.int limit)) =>
        if program.counts limit then run program depth (state.counting key limit) (counted key body) else (state, .stuck unsaid)
      | (state, .value (.bare _)) => (state, .stuck unsaid)
      | (state, .value _) => (state, .stuck "a count that is no int")
      | ending => ending
    | .give value =>
      match run program depth state value with
      | (state, .value value) => (state, .given value)
      | ending => ending
    | .leave => (state, .left)
    | .again => (state, .next)
    | .prim name arguments =>
      match runAll (run program depth) state arguments with
      | (state, .inl values) => program.operate state name values
      | (state, .inr ending) => (state, ending)
    | .case word parts =>
      match runAll (run program depth) state parts with
      | (state, .inl values) => (state, .value (.case word values))
      | (state, .inr ending) => (state, ending)
    | .record word fields parts =>
      match runAll (run program depth) state parts with
      | (state, .inl values) => state.made (.record word (fields.zip values))
      | (state, .inr ending) => (state, ending)
    | .get subject field =>
      match run program depth state subject with
      | (state, .value value) => match state.part field value with
        | some part => (state, .value part)
        | none => (state, .stuck s!"no field {field}")
      | ending => ending
    | .put subject field value =>
      match runAll (run program depth) state [subject, value] with
      | (state, .inl values) => state.changed field values
      | (state, .inr ending) => (state, ending)
    | .fits subject patterns results =>
      match run program depth state subject with
      | (state, .value value) =>
        match chosen patterns results value with
        | some (held, result) => run program depth (state.hold held) result
        | none => (state, .value .nothing)
      | ending => ending
    | .sifts subject sieves results =>
      match run program depth state subject with
      | (state, .value value) =>
        match sifted state.objects sieves results value with
        | (.fits taken, result) => run program depth (state.takes taken) result
        | (.no, _) => (state, .value .nothing)
        | (.unsaid, _) => (state, .stuck "a list's pattern for no list")
      | ending => ending
    | .listed items =>
      match runAll (run program depth) state items with
      | (state, .inl values) => state.made (.list values)
      | (state, .inr ending) => (state, ending)
    | .function key captured =>
      match captured.mapM state.read with
      | some values => (state, .value (.function key (captured.zip values)))
      | none => (state, .stuck s!"{key} holds a variable before it has a value")
    | .shared key =>
      match state.globals.lookup key with
      | some value => (state, .value value)
      | none => (state, .stuck (if program.room ≠ .endless then unsaid else s!"{key} is read before it has a value"))
    | .share key value =>
      match run program depth state value with
      | (state, .value value) => (state.share key value, .value value)
      | ending => ending
    | .kept key value =>
      match state.globals.lookup key with
      | some value => (state, .value value)
      | none => match run program depth state value with
        | (state, .value value) => (state.share key value, .value value)
        | ending => ending
    | .tried body key handler =>
      match (run program depth state body).2.caught with
      | some value => run program depth ((run program depth state body).1.write key value) handler
      | none => run program depth state body
    | .other word => (state, .stuck (if program.room ≠ .endless then unsaid else s!"the form {word}"))

/-! ### More depth changes nothing about a run that ends -/

theorem runAll_deeper (shallow deep : State → Form → State × Outcome)
    (same : ∀ state form, (shallow state form).2 ≠ .deeper → deep state form = shallow state form) (forms : List Form) :
    ∀ state, (runAll shallow state forms).2 ≠ .inr .deeper → runAll deep state forms = runAll shallow state forms := by
  induction forms with
  | nil => intro state _; rfl
  | cons form forms ih =>
    intro state h
    have first : (shallow state form).2 ≠ .deeper := by
      intro e; apply h; unfold runAll
      split <;> simp_all
    unfold runAll; rw [same state form first]
    unfold runAll at h
    split
    · next state' value found =>
      rw [found] at h
      have : (runAll shallow state' forms).2 ≠ .inr .deeper := by
        intro e; apply h; dsimp only; split <;> simp_all
      rw [ih state' this]
    · rfl

/-- One more level of depth gives a run that ended the same end. -/
theorem run_deeper (program : Program) (depth : Nat) : ∀ state form,
    (run program depth state form).2 ≠ .deeper → run program (depth + 1) state form = run program depth state form := by
  induction depth with
  | zero => intro state form h; exact absurd rfl h
  | succ depth ih =>
    have all := fun state forms => runAll_deeper (run program depth) (run program (depth + 1)) ih forms state
    intro state form h
    rw [run.eq_def program (depth + 1 + 1), run.eq_def program (depth + 1)]
    rw [run.eq_def program (depth + 1)] at h
    cases form <;> dsimp only at h ⊢
    case block statements =>
      rw [all]; intro e; apply h; split <;> simp_all
    case prim name arguments =>
      rw [all]; intro e; apply h; split <;> simp_all
    case case word parts =>
      rw [all]; intro e; apply h; split <;> simp_all
    case record word fields parts =>
      rw [all]; intro e; apply h; split <;> simp_all
    case put subject field value =>
      rw [all]; intro e; apply h; split <;> simp_all
    case listed items =>
      rw [all]; intro e; apply h; split <;> simp_all
    case share key value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case kept key value =>
      cases there : state.globals.lookup key <;> simp only [there] at h ⊢
      rw [ih]; intro e; apply h; split <;> simp_all
    case apply function arguments =>
      have a : (runAll (run program depth) state (function :: arguments)).2 ≠ .inr .deeper := by
        intro e; apply h; split <;> simp_all
      rw [all _ _ a]
      split at h
      · simp_all
      · split at h
        · simp_all
        · split at h
          · next fits =>
            simp only [ite_eq_left fits]
            rw [ih _ _ fun e => h (by simp only [e, called])]
          · next unfit => simp only [ite_eq_right unfit]
      · simp_all
    case get subject field =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case fits subject patterns results | sifts subject patterns results =>
      have c : (run program depth state subject).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · split at h <;> simp_all
      · simp_all
    case tried body key handler =>
      have b : (run program depth state body).2 ≠ .deeper := by
        intro e; apply h; rw [e]; dsimp only [Outcome.caught]; exact e
      rw [ih _ _ b]
      split at h
      · exact ih _ _ h
      · rfl
    case set key value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case give value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case choose condition yes no =>
      have c : (run program depth state condition).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h <;> simp_all
    case count key limit body =>
      have c : (run program depth state limit).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · next limit is =>
        by_cases enough : program.counts limit
        · simp only [ite_eq_left enough] at h ⊢; exact ih _ _ h
        · simp only [ite_eq_right enough]
      · rfl
      · simp_all
      · simp_all
    case loop condition body =>
      have c : (run program depth state condition).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · simp_all
      · next state' found =>
        have b : (run program depth state' body).2 ≠ .deeper := by
          intro e; apply h; simp only [e, roundEnds]
        simp only [ih _ _ b]
        split at h <;> simp_all
      · simp_all
      · simp_all
    case call key arguments =>
      have a : (runAll (run program depth) state arguments).2 ≠ .inr .deeper := by
        intro e; apply h; split <;> simp_all
      rw [all _ _ a]
      split at h
      · simp_all
      · split at h
        · simp_all
        · split at h
          · next fits =>
            simp only [ite_eq_left fits]
            rw [ih _ _ fun e => h (by simp only [e, called])]
          · next unfit => simp only [ite_eq_right unfit]

/-- A run that ended ends so at every greater depth. -/
theorem run_from (program : Program) (depth more : Nat) (state : State) (form : Form)
    (h : (run program depth state form).2 ≠ .deeper) : run program (depth + more) state form = run program depth state form := by
  induction more with
  | zero => rfl
  | succ more ih => rw [← Nat.add_assoc, run_deeper, ih]; rw [ih]; exact h

/-! ### A machine's runs are the program's -/

theorem runAll_within (whole part : State → Form → State × Outcome)
    (same : ∀ state form, (part state form).2 ≠ .stuck unsaid → whole state form = part state form) (forms : List Form) :
    ∀ state, (runAll part state forms).2 ≠ .inr (.stuck unsaid) → runAll whole state forms = runAll part state forms := by
  induction forms with
  | nil => intro state _; rfl
  | cons form forms ih =>
    intro state h
    have first : (part state form).2 ≠ .stuck unsaid := by
      intro e; apply h; unfold runAll
      split <;> simp_all
    unfold runAll; rw [same state form first]
    unfold runAll at h
    split
    · next state' value found =>
      rw [found] at h
      have : (runAll part state' forms).2 ≠ .inr (.stuck unsaid) := by
        intro e; apply h; dsimp only; split <;> simp_all
      rw [ih state' this]
    · rfl

/-- What the program does in little room it does in any, but where nothing is said of the run. -/
theorem run_within (program : Program) (whole : program.room = .endless) (room : Room) (depth : Nat) : ∀ state form,
    (run (program.within room) depth state form).2 ≠ .stuck unsaid → run program depth state form = run (program.within room) depth state form := by
  induction depth with
  | zero => intro state form _; rfl
  | succ depth ih =>
    have all := fun state forms => runAll_within (run program depth) (run (program.within room) depth) ih forms state
    have found : ∀ key, (program.within room).function key = program.function key := fun _ => rfl
    intro state form h
    rw [run.eq_def program (depth + 1), run.eq_def (program.within room) (depth + 1)]
    rw [run.eq_def (program.within room) (depth + 1)] at h
    cases form <;> dsimp only at h ⊢
    case shared key => 
      cases there : state.globals.lookup key with
      | some => rfl
      | none =>
        simp only [there] at h ⊢
        split at h
        · exact absurd rfl h
        · next is => rw [whole, ite_eq_right is]; rfl
    case other word =>
      split at h
      · exact absurd rfl h
      · next is => rw [whole, ite_eq_right is]; rfl
    case block statements =>
      rw [all]; intro e; apply h; split <;> simp_all
    case prim name arguments =>
      rw [all _ _ (by intro e; apply h; split <;> simp_all)]
      split at h
      · next is =>
        unfold Program.operate at h ⊢
        rw [show ∀ state name values, program.outgrown state name values = false from fun _ _ _ => by unfold Program.outgrown; rw [whole]]
        split at h
        · exact absurd rfl h
        · next fits => rw [ite_eq_right fits]; rfl
      · simp_all
    case case word parts =>
      rw [all]; intro e; apply h; split <;> simp_all
    case record word fields parts =>
      rw [all]; intro e; apply h; split <;> simp_all
    case put subject field value =>
      rw [all]; intro e; apply h; split <;> simp_all
    case listed items =>
      rw [all]; intro e; apply h; split <;> simp_all
    case share key value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case kept key value =>
      cases there : state.globals.lookup key <;> simp only [there] at h ⊢
      rw [ih]; intro e; apply h; split <;> simp_all
    case apply function arguments =>
      have a : (runAll (run (program.within room) depth) state (function :: arguments)).2 ≠ .inr (.stuck unsaid) := by
        intro e; apply h; split <;> simp_all
      rw [all _ _ a]
      simp only [found] at h ⊢
      split at h
      · simp_all
      · split at h
        · simp_all
        · split at h
          · next fits =>
            simp only [ite_eq_left fits]
            rw [ih _ _ fun e => h (by simp only [e, called])]
          · next unfit => simp only [ite_eq_right unfit]
      · simp_all
    case get subject field =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case fits subject patterns results | sifts subject patterns results =>
      have c : (run (program.within room) depth state subject).2 ≠ .stuck unsaid := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · split at h <;> simp_all
      · simp_all
    case tried body key handler =>
      have b : (run (program.within room) depth state body).2 ≠ .stuck unsaid := by
        intro e; apply h; rw [e]; dsimp only [Outcome.caught]; exact e
      rw [ih _ _ b]
      split at h
      · exact ih _ _ h
      · rfl
    case set key value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case give value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case choose condition yes no =>
      have c : (run (program.within room) depth state condition).2 ≠ .stuck unsaid := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h <;> simp_all
    case count key limit body =>
      have c : (run (program.within room) depth state limit).2 ≠ .stuck unsaid := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · next limit is =>
        by_cases enough : (program.within room).counts limit
        · simp only [ite_eq_left enough] at h
          simp only [ite_eq_left (show program.counts limit from ⟨enough.1, by rw [whole]; nofun⟩), ite_eq_left enough]
          exact ih _ _ h
        · simp only [ite_eq_right enough] at h; exact absurd rfl h
      · rfl
      · simp_all
      · simp_all
    case loop condition body =>
      have c : (run (program.within room) depth state condition).2 ≠ .stuck unsaid := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · simp_all
      · next state' found =>
        have b : (run (program.within room) depth state' body).2 ≠ .stuck unsaid := by
          intro e; apply h; simp only [e, roundEnds]
        simp only [ih _ _ b]
        split at h <;> simp_all
      · simp_all
      · simp_all
    case call key arguments =>
      have a : (runAll (run (program.within room) depth) state arguments).2 ≠ .inr (.stuck unsaid) := by
        intro e; apply h; split <;> simp_all
      rw [all _ _ a]
      simp only [found] at h ⊢
      split at h
      · simp_all
      · split at h
        · simp_all
        · split at h
          · next fits =>
            simp only [ite_eq_left fits]
            rw [ih _ _ fun e => h (by simp only [e, called])]
          · next unfit => simp only [ite_eq_right unfit]

/-- What a function called with these values in this state does: at some depth its call ends so, leaving that state. -/
def Runs (program : Program) (before : State) (function : String) (values : List Value) (after : State) (outcome : Outcome) : Prop :=
  outcome ≠ .deeper ∧ ∃ depth body last ending, program.function function = some body ∧ body.parameters.length = values.length ∧
    run program depth { before with locals := body.parameters.zip values } body.body = (last, ending) ∧ called ending = outcome ∧ after = { last with locals := before.locals }

theorem called_deeper {outcome : Outcome} (h : called outcome ≠ .deeper) : outcome ≠ .deeper := by
  intro e; subst e; exact h rfl

/-! ### Runs without their depth: what a form ends in, form by form -/

/-- The form run in this state ends so, leaving that state. -/
def Ends (program : Program) (state : State) (form : Form) (after : State) (outcome : Outcome) : Prop :=
  outcome ≠ .deeper ∧ ∃ depth, run program depth state form = (after, outcome)

/-- A form ends in one way only. -/
theorem ends_once {program : Program} {state after after' : State} {form : Form} {one other : Outcome} (h : Ends program state form after one) (g : Ends program state form after' other) : after = after' ∧ one = other := by
  obtain ⟨ended, depth, gives⟩ := h
  obtain ⟨ended', depth', gives'⟩ := g
  have d := run_from program depth depth' _ _ (by rw [gives]; exact ended)
  have d' := run_from program depth' depth _ _ (by rw [gives']; exact ended')
  rw [Nat.add_comm, d', gives, gives'] at d
  cases d; exact ⟨rfl, rfl⟩

/-- A call ends in one way only. -/
theorem runs_once {program : Program} {function : String} {values : List Value} {before after after' : State} {one other : Outcome}
    (h : Runs program before function values after one) (g : Runs program before function values after' other) : after = after' ∧ one = other := by
  obtain ⟨ended, depth, body, _, _, known, _, gives, rfl, rfl⟩ := h
  obtain ⟨ended', depth', body', _, _, known', _, gives', rfl, rfl⟩ := g
  cases known.symm.trans known'
  obtain ⟨rfl, rfl⟩ := ends_once ⟨called_deeper ended, depth, gives⟩ ⟨called_deeper ended', depth', gives'⟩
  exact ⟨rfl, rfl⟩

/-- The forms run in turn give these values. -/
def Give (program : Program) (state : State) (forms : List Form) (after : State) (values : List Value) : Prop :=
  ∃ depth, runAll (run program depth) state forms = (after, .inl values)

variable {program : Program} {state after last' : State} {form subject : Form} {outcome : Outcome}

theorem ends_from {depth : Nat} (h : run program depth state form = (after, outcome)) (ended : outcome ≠ .deeper) (more : Nat) :
    run program (depth + more) state form = (after, outcome) := by
  rw [run_from _ _ _ _ _ (by rw [h]; exact ended), h]

theorem give_from {depth : Nat} {forms : List Form} {values : List Value}
    (h : runAll (run program depth) state forms = (after, .inl values)) (more : Nat) :
    runAll (run program (depth + more)) state forms = (after, .inl values) := by
  rw [runAll_deeper (run program depth) (run program (depth + more)) (fun s f d => run_from program depth more s f d) forms state
    (by rw [h]; exact Sum.inl_ne_inr), h]

theorem Give.nil : Give program state [] state [] := ⟨0, rfl⟩

theorem Give.cons {forms : List Form} {value : Value} {values : List Value} (first : Ends program state form after (.value value))
    (rest : Give program after forms last' values) : Give program state (form :: forms) last' (value :: values) := by
  obtain ⟨ended, a, first⟩ := first; obtain ⟨b, rest⟩ := rest
  refine ⟨a + b, ?_⟩
  unfold runAll
  rw [ends_from first ended b, Nat.add_comm a b]
  simp only [give_from rest a]

/-- Forms run after others start where those end. -/
theorem runAll_after (step : State → Form → State × Outcome) (more : List Form) (forms : List Form) : ∀ state, runAll step state (forms ++ more) = match runAll step state forms with
    | (now, .inl values) => match runAll step now more with
      | (last, .inl others) => (last, .inl (values ++ others))
      | (last, .inr ending) => (last, .inr ending)
    | (now, .inr ending) => (now, .inr ending) := by
  induction forms with
  | nil => intro state; simp only [List.nil_append, runAll]; rcases runAll step state more with ⟨_, _ | _⟩ <;> rfl
  | cons form forms ih =>
    intro state
    simp only [List.cons_append, runAll]
    rcases step state form with ⟨now, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> try rfl
    simp only [ih]
    rcases runAll step now forms with ⟨now', values | _⟩
    · dsimp only; rcases runAll step now' more with ⟨_, _ | _⟩ <;> rfl
    · rfl
theorem Give.append {forms others : List Form} {values more : List Value} (first : Give program state forms after values) (rest : Give program after others last' more) :
    Give program state (forms ++ others) last' (values ++ more) := by
  obtain ⟨a, first⟩ := first; obtain ⟨b, rest⟩ := rest
  exact ⟨a + b, by rw [runAll_after, give_from first b, Nat.add_comm a b]; simp only [give_from rest a]⟩

theorem Ends.number {value : Int} : Ends program state (.number value) state (.value (.int value)) := ⟨by simp, 1, rfl⟩
theorem Ends.truth {value : Bool} : Ends program state (.truth value) state (.value (.truth value)) := ⟨by simp, 1, rfl⟩
theorem Ends.text {value : String} : Ends program state (.text value) state (.value (.text value)) := ⟨by simp, 1, rfl⟩
theorem Ends.nothing : Ends program state .nothing state (.value .nothing) := ⟨by simp, 1, rfl⟩

theorem Ends.name {key : String} {value : Value} (h : state.read key = some value) : Ends program state (.name key) state (.value value) :=
  ⟨by simp, 1, by simp only [run, h]⟩

/-- A machine with some room says nothing of a form without a meaning. -/
theorem Ends.other {word : String} (machine : program.room ≠ .endless) : Ends program state (.other word) state (.stuck unsaid) := ⟨by simp, 1, by simp only [run]; rw [ite_eq_left machine]⟩

theorem Ends.block {forms : List Form} {values : List Value} (h : Give program state forms after values) :
    Ends program state (.block forms) after (.value (last values)) := by
  obtain ⟨d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩

theorem worded_called {name : String} {values : List Value} : called (worded name values) = worded name values := by
  unfold worded
  repeat' split
  all_goals rfl
theorem of_word_called {name : String} {values : List Value} : called (of_word name values) = of_word name values := by
  unfold of_word
  repeat' split
  all_goals first | rfl | exact worded_called
theorem item_called (item : Option Value) : called ((item.map .value).getD noItem) = (item.map .value).getD noItem := by cases item <;> rfl
theorem low_called {world : World} {n : Int} {go : UInt32 → World × Outcome} (inner : ∀ word, called (go word).2 = (go word).2) : called (low world n go).2 = (low world n go).2 := by
  unfold low; split
  · exact inner _
  · rfl
theorem outside_called {world : World} {name : String} {values : List Value} : called (outside world name values).2 = (outside world name values).2 := by
  unfold outside; split
  case h_8 => unfold operation; repeat' split
              all_goals first | rfl | exact of_word_called
  all_goals repeat' first | rfl | (refine low_called fun _ => ?_) | (unfold met) | split
/-- An operation ends with a value, a raise or a stop, as a call does. -/
theorem operate_called (state : State) (name : String) (values : List Value) : called (state.operate name values).2 = (state.operate name values).2 := by
  unfold State.operate
  repeat' split
  all_goals first | rfl | exact item_called _ | exact outside_called
/-- An operation neither reads nor writes the variables. -/
theorem operate_beside (state : State) (locals : List (String × Value)) (name : String) (values : List Value) :
    { state with locals := locals }.operate name values = ({ (state.operate name values).1 with locals := locals }, (state.operate name values).2) := by
  unfold State.operate
  simp only [State.items, State.made]
  repeat' split
  all_goals first | rfl | simp_all
theorem Program.operate_called (program : Program) (state : State) (name : String) (values : List Value) : called (program.operate state name values).2 = (program.operate state name values).2 := by
  unfold Program.operate; split
  · rfl
  · exact Language.Forms.operate_called ..
theorem Program.operate_beside (program : Program) (state : State) (locals : List (String × Value)) (name : String) (values : List Value) :
    program.operate { state with locals := locals } name values = ({ (program.operate state name values).1 with locals := locals }, (program.operate state name values).2) := by
  have outgrown : { state with locals := locals }.outgrown name values = state.outgrown name values := by
    unfold State.outgrown; split <;> first | rfl | rw [Language.Forms.operate_beside]
  have outgrown : program.outgrown { state with locals := locals } name values = program.outgrown state name values := by unfold Program.outgrown; rw [outgrown]; simp only [Language.Forms.operate_beside]
  unfold Program.operate; rw [outgrown]; split
  · rfl
  · exact Language.Forms.operate_beside ..

theorem Ends.prim {name : String} {forms : List Form} {values : List Value} (h : Give program state forms after values)
    (gives : program.operate after name values = (last', outcome)) (ended : outcome ≠ .deeper) : Ends program state (.prim name forms) last' outcome := by
  obtain ⟨d, h⟩ := h; exact ⟨ended, d + 1, by simp only [run, h, gives]⟩

theorem Ends.case {word : String} {forms : List Form} {values : List Value} (h : Give program state forms after values) :
    Ends program state (.case word forms) after (.value (.case word values)) := by
  obtain ⟨d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩
theorem Ends.record {word : String} {fields : List String} {forms : List Form} {values : List Value} (h : Give program state forms after values) :
    Ends program state (.record word fields forms) { after with objects := after.objects ++ [.record word (fields.zip values)] } (.value (.object after.objects.length)) := by
  obtain ⟨d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h, State.made]⟩
theorem Ends.listed {forms : List Form} {values : List Value} (h : Give program state forms after values) :
    Ends program state (.listed forms) { after with objects := after.objects ++ [.list values] } (.value (.object after.objects.length)) := by
  obtain ⟨d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h, State.made]⟩
theorem Ends.get {field : String} {value part : Value} (h : Ends program state form after (.value value)) (there : after.part field value = some part) :
    Ends program state (.get form field) after (.value part) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h, there]⟩
theorem Ends.put {field : String} {values : List Value} (h : Give program state [subject, form] after values) (changed : after.changed field values = (last', outcome)) (ended : outcome ≠ .deeper) :
    Ends program state (.put subject field form) last' outcome := by
  obtain ⟨d, h⟩ := h; exact ⟨ended, d + 1, by simp only [run, h, changed]⟩
theorem Ends.fits {patterns : List Pattern} {results : List Form} {value : Value} {held : List (String × Value)} {result : Form} (h : Ends program state form after (.value value))
    (first : chosen patterns results value = some (held, result)) (then_ : Ends program (after.hold held) result last' outcome) :
    Ends program state (.fits form patterns results) last' outcome := by
  obtain ⟨c, a, h⟩ := h; obtain ⟨ended, b, g⟩ := then_
  refine ⟨ended, a + b + 1, ?_⟩
  have g := ends_from g ended a
  rw [Nat.add_comm b a] at g
  simp only [run, ends_from h c b, first, g]

theorem Ends.sifts {sieves : List Sieve} {results : List Form} {value : Value} {taken : List (String × Taken)} {result : Form} (h : Ends program state form after (.value value))
    (first : sifted after.objects sieves results value = (.fits taken, result)) (then_ : Ends program (after.takes taken) result last' outcome) :
    Ends program state (.sifts form sieves results) last' outcome := by
  obtain ⟨c, a, h⟩ := h; obtain ⟨ended, b, g⟩ := then_
  refine ⟨ended, a + b + 1, ?_⟩
  have g := ends_from g ended a
  rw [Nat.add_comm b a] at g
  simp only [run, ends_from h c b, first, g]

theorem Ends.set {key : String} {value : Value} (h : Ends program state form after (.value value)) :
    Ends program state (.set key form) (after.write key value) (.value value) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩

theorem Ends.caught {key : String} {handler : Form} {value : Value} (h : Ends program state form after outcome) (is : outcome.caught = some value) (rest : Ends program (after.write key value) handler last' ending) :
    Ends program state (.tried form key handler) last' ending := by
  obtain ⟨ended, a, h⟩ := h; obtain ⟨rests, b, rest⟩ := rest
  refine ⟨rests, a + b + 1, ?_⟩
  have h := (run_from program a b state form (by rw [h]; exact ended)).trans h
  have rest := (run_from program b a _ handler (by rw [rest]; exact rests)).trans rest
  rw [Nat.add_comm] at rest
  simp only [run, h, is, rest]
theorem Ends.untried {key : String} {handler : Form} (h : Ends program state form after outcome) (is : outcome.caught = none) : Ends program state (.tried form key handler) after outcome := by
  obtain ⟨ended, d, h⟩ := h; exact ⟨ended, d + 1, by simp only [run, h, is]⟩

theorem Ends.shared {key : String} {value : Value} (there : state.globals.lookup key = some value) : Ends program state (.shared key) state (.value value) :=
  ⟨by simp, 1, by simp only [run, there]⟩
theorem Ends.unset {key : String} (machine : program.room ≠ .endless) (none : state.globals.lookup key = none) : Ends program state (.shared key) state (.stuck unsaid) :=
  ⟨by simp, 1, by simp only [run, none, ne_eq, machine, not_false_eq_true, ite_true]⟩
theorem Ends.share {key : String} {value : Value} (h : Ends program state form after (.value value)) : Ends program state (.share key form) (after.share key value) (.value value) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩
theorem Ends.kept {key : String} {value : Value} (there : state.globals.lookup key = some value) : Ends program state (.kept key form) state (.value value) :=
  ⟨by simp, 1, by simp only [run, there]⟩
theorem Ends.keeps_first {key : String} {value : Value} (none : state.globals.lookup key = none) (h : Ends program state form after (.value value)) : Ends program state (.kept key form) (after.share key value) (.value value) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, none, h]⟩

theorem Ends.choose {condition yes no : Form} {truth : Bool} (h : Ends program state condition after (.value (.truth truth)))
    (chosen : Ends program after (if truth then yes else no) last' outcome) : Ends program state (.choose condition yes no) last' outcome := by
  obtain ⟨c, a, h⟩ := h; obtain ⟨ended, b, chosen⟩ := chosen
  refine ⟨ended, a + b + 1, ?_⟩
  simp only [run, ends_from h c b]
  have := ends_from chosen ended a
  rw [Nat.add_comm b a] at this
  cases truth <;> exact this

/-- A call of a function the program defines: its arguments in turn, then its body on them alone. -/
theorem Ends.call {key : String} {forms : List Form} {values : List Value} {body : Function} (given : Give program state forms after values)
    (known : program.function key = some body) (fits : body.parameters.length = values.length)
    (h : Ends program { after with locals := body.parameters.zip values } body.body last' outcome) (ended : called outcome ≠ .deeper) :
    Ends program state (.call key forms) { last' with locals := after.locals } (called outcome) := by
  obtain ⟨a, given⟩ := given; obtain ⟨e, b, h⟩ := h
  refine ⟨ended, a + b + 1, ?_⟩
  have := ends_from h e a
  rw [Nat.add_comm b a] at this
  simp only [run, give_from given b, known, fits, ite_true, this]

/-- A call that ends has run its function's body to an end. -/
theorem Ends.of_call {key : String} {forms : List Form} {values : List Value} {body : Function} (given : Give program state forms after values)
    (known : program.function key = some body) (fits : body.parameters.length = values.length) (h : Ends program state (.call key forms) last' outcome) :
    ∃ last'' ending, Ends program { after with locals := body.parameters.zip values } body.body last'' ending ∧ last' = { last'' with locals := after.locals } ∧ outcome = called ending := by
  obtain ⟨a, given⟩ := given; obtain ⟨e, b, h⟩ := h
  have := ends_from h e (a + 1)
  rw [show b + (a + 1) = (a + b) + 1 by omega] at this
  simp only [run, give_from given b, known, fits, ite_true] at this
  cases is : run program (a + b) { after with locals := body.parameters.zip values } body.body with
  | mk last'' ending =>
  rw [is] at this
  cases this
  exact ⟨last'', ending, ⟨fun deeper => e (by rw [deeper]; rfl), _, is⟩, rfl, rfl⟩

/-- A function as a value holds what the variables it keeps hold. -/
theorem Ends.function {key : String} {captured : List String} {values : List Value} (there : captured.mapM state.read = some values) :
    Ends program state (.function key captured) state (.value (.function key (captured.zip values))) := ⟨by simp, 1, by simp only [run, there]⟩
theorem Ends.apply {key : String} {function : Form} {forms : List Form} {held : List (String × Value)} {values : List Value} {body : Function} (given : Give program state (function :: forms) after (.function key held :: values))
    (known : program.function key = some body) (fits : body.parameters.length = values.length)
    (h : Ends program { after with locals := held ++ body.parameters.zip values } body.body last' outcome) (ended : called outcome ≠ .deeper) :
    Ends program state (.apply function forms) { last' with locals := after.locals } (called outcome) := by
  obtain ⟨a, given⟩ := given; obtain ⟨e, b, h⟩ := h
  refine ⟨ended, a + b + 1, ?_⟩
  have := ends_from h e a
  rw [Nat.add_comm b a] at this
  simp only [run, give_from given b, known, fits, ite_true, this]

/-- What a call of a function does, from what its body does. -/
theorem runs_of_ends {key : String} {values : List Value} {before after : State} {body : Function} (known : program.function key = some body)
    (fits : body.parameters.length = values.length)
    (h : Ends program { before with locals := body.parameters.zip values } body.body after outcome) (ended : called outcome ≠ .deeper) :
    Runs program before key values { after with locals := before.locals } (called outcome) := by
  obtain ⟨_, d, h⟩ := h
  exact ⟨ended, d, body, _, _, known, fits, h, rfl, rfl⟩

/-! ### Runs that leave: forms run in turn until one ends without a value -/

/-- The forms run in turn until one of them ends so, without a value. -/
def Stops (program : Program) (state : State) (forms : List Form) (after : State) (ending : Outcome) : Prop :=
  ending ≠ .deeper ∧ ∃ depth, runAll (run program depth) state forms = (after, .inr ending)

theorem stops_from {depth : Nat} {forms : List Form} (h : runAll (run program depth) state forms = (after, .inr outcome)) (ended : outcome ≠ .deeper) (more : Nat) :
    runAll (run program (depth + more)) state forms = (after, .inr outcome) := by
  rw [runAll_deeper (run program depth) (run program (depth + more)) (fun s f d => run_from program depth more s f d) forms state
    (by rw [h]; simpa using ended), h]

theorem runAll_no_value {run : State → Form → State × Outcome} {value : Value} : ∀ {forms : List Form} {state : State}, runAll run state forms ≠ (after, .inr (.value value)) := by
  intro forms
  induction forms with
  | nil => intro _ h; simp [runAll] at h
  | cons form forms ih =>
    intro _ h
    unfold runAll at h
    split at h
    · split at h
      · cases h
      · next rest => cases h; exact ih rest
    · next no_value run => cases h; exact no_value _ rfl

theorem Stops.no_value {forms : List Form} {value : Value} : ¬ Stops program state forms after (.value value) := fun ⟨_, _, h⟩ => runAll_no_value h

theorem Ends.stops (h : Ends program state form after outcome) (none : ∀ value, outcome ≠ .value value) : Stops program state [form] after outcome := by
  obtain ⟨ended, d, h⟩ := h
  refine ⟨ended, d, ?_⟩
  unfold runAll; rw [h]
  cases outcome with
  | value v => exact absurd rfl (none v)
  | _ => rfl
theorem Stops.ends (h : Stops program state [form] after outcome) : Ends program state form after outcome := by
  obtain ⟨ended, d, h⟩ := h
  refine ⟨ended, d, ?_⟩
  unfold runAll at h
  split at h
  · simp [runAll] at h
  · next found => simp only [Prod.mk.injEq, Sum.inr.injEq] at h; rw [found, h.1, h.2]
theorem Give.ends {value : Value} (h : Give program state [form] after [value]) : Ends program state form after (.value value) := by
  obtain ⟨d, h⟩ := h
  refine ⟨by simp, d, ?_⟩
  unfold runAll at h
  split at h
  · next run => simp only [runAll, Prod.mk.injEq, Sum.inl.injEq, List.cons.injEq, and_true] at h; rw [run, h.1, h.2]
  · cases h

theorem Stops.here {forms : List Form} (h : Stops program state [form] after outcome) : Stops program state (form :: forms) after outcome := by
  obtain ⟨ended, d, run⟩ := h.ends
  refine ⟨ended, d, ?_⟩
  unfold runAll; rw [run]
  cases outcome with
  | value v => exact absurd h Stops.no_value
  | _ => rfl
theorem Stops.later {forms : List Form} {value : Value} {between : State} (first : Give program state [form] between [value]) (h : Stops program between forms after outcome) :
    Stops program state (form :: forms) after outcome := by
  obtain ⟨_, a, first⟩ := first.ends; obtain ⟨ended, b, h⟩ := h
  refine ⟨ended, a + b, ?_⟩
  unfold runAll
  have h := stops_from h ended a
  rw [Nat.add_comm b a] at h
  rw [ends_from first (by simp) b]; simp only [h]

theorem Stops.before {forms : List Form} (others : List Form) (h : Stops program state forms after outcome) : Stops program state (forms ++ others) after outcome := by
  obtain ⟨ended, d, h⟩ := h
  exact ⟨ended, d, by rw [runAll_after, h]⟩

/-- A form that runs forms in turn first ends as they do, where one of them ends without a value. -/
theorem Stops.inside {forms : List Form} (outer : Form) (step : ∀ depth, runAll (run program depth) state forms = (after, .inr outcome) → run program (depth + 1) state outer = (after, outcome))
    (h : Stops program state forms after outcome) : Stops program state [outer] after outcome :=
  let ⟨ended, d, run⟩ := h
  Ends.stops ⟨ended, d + 1, step d run⟩ fun _ same => Stops.no_value (same ▸ h)
theorem Stops.block {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.block forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.case {word : String} {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.case word forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.record {word : String} {fields : List String} {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.record word fields forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.listed {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.listed forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.put {field : String} (h : Stops program state [subject, form] after outcome) : Stops program state [.put subject field form] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.prim {name : String} {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.prim name forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.named {name : String} {forms : List Form} {words : List String} (h : Stops program state forms after outcome) : Stops program state [.prim name (forms ++ words.map .text)] after outcome := (h.before _).prim
theorem Stops.call {key : String} {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.call key forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.apply {function : Form} {forms : List Form} (h : Stops program state (function :: forms) after outcome) : Stops program state [.apply function forms] after outcome := h.inside _ fun _ h => by simp only [run, h]

/-- A form that runs one form first ends as it does, where that ends without a value. -/
theorem Stops.under (outer : Form) (step : ∀ depth, (∀ value, outcome ≠ .value value) → run program depth state form = (after, outcome) → run program (depth + 1) state outer = (after, outcome))
    (h : Stops program state [form] after outcome) : Stops program state [outer] after outcome :=
  let ⟨ended, d, run⟩ := h.ends
  have none := fun value same => Stops.no_value (value := value) (same ▸ h)
  Ends.stops ⟨ended, d + 1, step d none run⟩ none
macro "first_ends" : tactic => `(tactic| (intro depth none h; unfold run; simp only [h]; split <;> simp_all))
theorem Stops.get {field : String} (h : Stops program state [form] after outcome) : Stops program state [.get form field] after outcome := h.under _ (by first_ends)
theorem Stops.set {key : String} (h : Stops program state [form] after outcome) : Stops program state [.set key form] after outcome := h.under _ (by first_ends)
theorem Stops.share {key : String} (h : Stops program state [form] after outcome) : Stops program state [.share key form] after outcome := h.under _ (by first_ends)
theorem Stops.kept {key : String} (none : state.globals.lookup key = none) (h : Stops program state [form] after outcome) : Stops program state [.kept key form] after outcome :=
  h.under _ (by intro d no ran; simp only [run, none, ran]; split <;> simp_all)
theorem Stops.give (h : Stops program state [form] after outcome) : Stops program state [.give form] after outcome := h.under _ (by first_ends)
theorem Stops.choose {yes no : Form} (h : Stops program state [form] after outcome) : Stops program state [.choose form yes no] after outcome := h.under _ (by first_ends)
theorem Stops.fits {patterns : List Pattern} {results : List Form} (h : Stops program state [form] after outcome) : Stops program state [.fits form patterns results] after outcome := h.under _ (by first_ends)
theorem Stops.sifts {sieves : List Sieve} {results : List Form} (h : Stops program state [form] after outcome) : Stops program state [.sifts form sieves results] after outcome := h.under _ (by first_ends)
theorem Stops.count {key : String} {body : Form} (h : Stops program state [form] after outcome) : Stops program state [.count key form body] after outcome := h.under _ (by first_ends)
theorem Stops.loop {body : Form} (h : Stops program state [form] after outcome) : Stops program state [.loop form body] after outcome := h.under _ (by first_ends)

theorem Ends.give {value : Value} (h : Ends program state form after (.value value)) : Ends program state (.give form) after (.given value) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩
theorem Ends.leave : Ends program state .leave state .left := ⟨by simp, 1, rfl⟩
theorem Ends.again : Ends program state .again state .next := ⟨by simp, 1, rfl⟩

variable {condition body : Form} {between mid : State}

/-- A counted loop is its limit, then its rounds; nothing is said of one whose limit is too low. -/
theorem Ends.count {key : String} {limit : Form} {n : Int} {outcome : Outcome} (asked : Ends program state limit mid (.value (.int n))) (enough : program.counts n)
    (rounds : Ends program (mid.counting key n) (counted key body) after outcome) : Ends program state (.count key limit body) after outcome := by
  obtain ⟨_, a, asked⟩ := asked; obtain ⟨ended, b, rounds⟩ := rounds
  refine ⟨ended, a + b + 1, ?_⟩
  have rounds := ends_from rounds ended a
  rw [Nat.add_comm b a] at rounds
  simp only [run, ends_from asked (by simp) b, ite_eq_left enough, rounds]
theorem Ends.count_unsaid {key : String} {limit : Form} {n : Int} (asked : Ends program state limit mid (.value (.int n))) (low : ¬ program.counts n) : Ends program state (.count key limit body) mid (.stuck unsaid) := by
  obtain ⟨_, a, asked⟩ := asked
  exact ⟨by simp, a + 1, by simp only [run, asked, ite_eq_right low]⟩
theorem Ends.count_of_none {key : String} {limit : Form} {n : Int} (asked : Ends program state limit mid (.value (.bare n))) : Ends program state (.count key limit body) mid (.stuck unsaid) := by
  obtain ⟨_, a, asked⟩ := asked
  exact ⟨by simp, a + 1, by simp only [run, asked]⟩
/-- What a counted loop asks before a round, and how its place goes up. -/
theorem counted_asks {key : String} {n limit : Int} (at_ : state.read key = some (.int n)) (to : state.read (limitOf key) = some (.int limit))
    (inside_ : program.room = .words → inWord n = true ∧ inWord limit = true) :
    Ends program state (.prim "int.lt" [.name key, .name (limitOf key)]) state (.value (.truth (decide (n < limit)))) :=
  have row (state : State) : state.operate "int.lt" [.int n, .int limit] = (state, .value (.truth (decide (n < limit)))) := rfl
  have fits : program.outgrown state "int.lt" [.int n, .int limit] = false := by
    unfold Program.outgrown; split
    · rfl
    · next is => simp [inside, keeps, bitwise, State.outgrown, row]
    · next is => obtain ⟨one, two⟩ := inside_ is; simp [inside, one, two, State.outgrown, row]
  ⟨by simp, 2, by simp [run, runAll, at_, to, Program.operate, fits, row]⟩
theorem counted_up {key : String} {n : Int} (at_ : state.read key = some (.int n)) (one : inWord n = true) (two : inWord (n + 1) = true) :
    Ends program state (.set key (.prim "int.add" [.name key, .number 1])) (state.write key (.int (n + 1))) (.value (.int (n + 1))) :=
  have small : (n + 1).natAbs < 2 ^ 64 := by simp only [inWord, decide_eq_true_eq] at two; omega
  have fits : ¬ leastUnsaidBits ≤ (n + 1).natAbs.log2 := by
    by_cases zero : (n + 1).natAbs = 0
    · rw [zero]; decide
    · exact Nat.not_le.mpr (Nat.lt_trans ((Nat.log2_lt zero).mpr small) (by decide))
  have row (state : State) : state.operate "int.add" [.int n, .int 1] = (state, .value (.int (n + 1))) := rfl
  have fits : program.outgrown state "int.add" [.int n, .int 1] = false := by
    unfold Program.outgrown; split
    · rfl
    · simp [inside, one, two, State.outgrown, row, fits, show inWord 1 = true from rfl]
    · simp [inside, one, two, State.outgrown, row, fits, show inWord 1 = true from rfl]
  ⟨by simp, 3, by simp [run, runAll, at_, Program.operate, row, fits]⟩
theorem Ends.loop_done (h : Ends program state condition after (.value (.truth false))) : Ends program state (.loop condition body) after (.value .nothing) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩
/-- How a round of the body ends the loop, or what the loop does after it. -/
theorem Ends.loop_round {ending outcome : Outcome} (asked : Ends program state condition between (.value (.truth true))) (round : Ends program between body mid ending)
    (goes : match roundEnds ending with
      | .inl true => Ends program mid (.loop condition body) after outcome
      | .inl false => after = mid ∧ outcome = .value .nothing
      | .inr ending => after = mid ∧ outcome = ending) : Ends program state (.loop condition body) after outcome := by
  obtain ⟨_, a, asked⟩ := asked; obtain ⟨ended, b, round⟩ := round
  split at goes
  · next again =>
    obtain ⟨ended', c, goes⟩ := goes
    refine ⟨ended', a + b + c + 1, ?_⟩
    have asked := ends_from asked (by simp) (b + c)
    have round := ends_from round ended (a + c)
    have goes := ends_from goes ended' (a + b)
    rw [show a + (b + c) = a + b + c by omega] at asked
    rw [show b + (a + c) = a + b + c by omega] at round
    rw [show c + (a + b) = a + b + c by omega] at goes
    simp only [run, asked, round, again, goes]
  · next out =>
    obtain ⟨rfl, rfl⟩ := goes
    refine ⟨by simp, a + b + 1, ?_⟩
    have asked := ends_from asked (by simp) b
    have round := ends_from round ended a
    rw [Nat.add_comm b a] at round
    simp only [run, asked, round, out]
  · next out =>
    obtain ⟨rfl, rfl⟩ := goes
    refine ⟨by intro no; subst no; cases ending <;> simp_all [roundEnds], a + b + 1, ?_⟩
    have asked := ends_from asked (by simp) b
    have round := ends_from round ended a
    rw [Nat.add_comm b a] at round
    simp only [run, asked, round, out]

/-- What a call can end in that says something of the program: a value, a raise, a stop. -/
inductive Comes : Outcome → Prop where
  | value {value : Value} : Comes (.value value)
  | raised {value : Value} : Comes (.raised value)
  | stopped {why : String} : Comes (.stopped why)
  | unsaid {why : String} : why = unsaid → Comes (.stuck why)
theorem Comes.ends {out : Outcome} (h : Comes out) : out ≠ .deeper := by cases h <;> simp
theorem Comes.called {out : Outcome} (h : Comes out) : called out = out := by cases h <;> rfl
/-- A function's body that ends so without a value of its own ends any loop around it too. -/
theorem round_ends {ending out : Outcome} (is : Language.Forms.called ending = out) (comes : Comes out) (none : ∀ value, ending ≠ .value value) : roundEnds ending = .inr ending := by
  cases ending <;> first | rfl | exact absurd rfl (none _) | (simp only [Language.Forms.called] at is; subst is; cases comes; contradiction)

theorem lookup_there {α : Type} {key : String} {entries : List (String × α)} {entry : α} (h : entries.lookup key = some entry) : (key, entry) ∈ entries := by
  induction entries with
  | nil => simp at h
  | cons first entries ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)
/-- A function's parameters read back in turn give its arguments. -/
theorem names_give {program : Program} {parameters : List String} : ∀ {values : List Value} {state : State}, parameters.Nodup → parameters.length = values.length →
    (∀ key value, (parameters.zip values).lookup key = some value → state.locals.lookup key = some value) → Give program state (parameters.map .name) state values := by
  induction parameters with
  | nil => intro values _ _ size _; cases values <;> simp at size; exact .nil
  | cons first parameters ih =>
    intro values state apart size there
    cases values with
    | nil => simp at size
    | cons value values =>
      obtain ⟨other, apart⟩ := List.nodup_cons.mp apart
      refine .cons (.name ?_) (ih apart (by simpa using size) fun key value found => there key value ?_)
      · simp [State.read, there first value (by simp)]
      · rw [List.zip_cons_cons, List.lookup_cons]
        have : (key == first) = false := by
          simp only [beq_eq_false_iff_ne]
          intro same; subst same
          have := List.of_mem_zip (lookup_there found); exact other this.1
        rw [this]; exact found

/-- A form ends in one way only. -/
theorem Ends.same {state after after' : State} {form : Form} {one other : Outcome} (h : Ends program state form after one) (g : Ends program state form after' other) : after = after' ∧ one = other := by
  obtain ⟨some, a, h⟩ := h; obtain ⟨some', b, g⟩ := g
  have h := ends_from h some b
  rw [Nat.add_comm, ends_from g some' a] at h
  cases h; exact ⟨rfl, rfl⟩

/-- What a name holds after a write: the new value under its own, what it held under every other. -/
theorem lookup_replaced {key other : String} {value : Value} {variables : List (String × Value)} : (replaced key value variables).lookup other = if other = key then some value else variables.lookup other := by
  unfold replaced
  by_cases is : other = key
  · subst is; simp [List.lookup]
  · rw [look_past' is, ite_eq_right is]
    induction variables with
    | nil => rfl
    | cons first rest ih =>
      obtain ⟨name, held⟩ := first
      by_cases same : name = key
      · subst same; simp [List.filter, look_past' is, ih]
      · rw [List.filter_cons_of_pos (by simpa using same)]
        by_cases here : other = name
        · subst here; simp [List.lookup]
        · rw [look_past' here, look_past' here, ih]
where look_past' {key other : String} {value : Value} {rest : List (String × Value)} (h : ¬ key = other) : ((other, value) :: rest).lookup key = rest.lookup key := by simp [List.lookup, beq_eq_false_iff_ne.mpr h]
theorem read_write {state : State} {key other : String} {value : Value} : (state.write key value).read other = if other = key then some value else state.read other := lookup_replaced

/-! The evaluator itself, on 10! by its recursion. -/
def factorial : Program := ⟨[⟨"factorial", ["n"], .choose (.prim "int.lt" [.name "n", .number 2]) (.number 1)
  (.prim "int.mul" [.name "n", .call "factorial" [.prim "int.sub" [.name "n", .number 1]]])⟩], [], .endless, none⟩
#guard (run factorial 100 {} (.call "factorial" [.number 10])).2 == .value (.int 3628800)
def summed : Program := ⟨[⟨"summed", ["n"], .block [.set "total" (.number 0),
  .count "i" (.name "n") (.block [.choose (.prim "i64.eq" [.name "i", .number 3]) .again .nothing,
    .set "total" (.prim "int.add" [.name "total", .name "i"])]), .name "total"]⟩], [], .endless, none⟩
#guard (run summed 100 {} (.call "summed" [.number 10])).2 == .value (.int 52)

end Language.Forms
