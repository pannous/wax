/- What an operation of two ints runs to: the machine's own result where the guard falls through, else what the slow word
   gives, in a heap that holds every whole number a word stands for. -/
import guards
import forms
import index
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false

abbrev int64 (word : u64) : val := number (.I64 word)

theorem ends_one {v : val} (h : Within d z stack (val_to_instr v :: rest) after outcome) : Within d z (stack ++ [val_to_instr v]) rest after outcome :=
  values_within (given := [val_to_instr v]) (values_cons (val_to_instr_is_val _) values_nil) h

/-- `small`: an int whose size needs at most this many bits; `narrow`: an int's lower 32 bits, as the memory and the host take them; `inner`: this one function of the program
    as the struct of what it keeps, without a place in the table; `any`: a value of any type, as a reference, an int in a box; `unsaid`: a type of whose values nothing is said, so that none stands as one; `never`: the type of a form that ends without a value. -/
inductive Ty where | int | small (bits : Nat) | narrow | truth | text | enum (name : String) | record (name : String) | list (item : Ty) | seen (item : Ty) | optional (item : Ty) | function (kind : String) | inner (key : String) | any | unsaid | nothing | never
deriving DecidableEq, Repr
/-- How many values of the stack one of this type is. -/
def Ty.size : Ty → Nat | .nothing | .never => 0 | _ => 1
/-- Whether its values are references to structs, so that no reference may stand for a missing one. -/
def Ty.refers : Ty → Bool | .text | .enum _ | .record _ | .list _ | .seen _ | .function _ => true | _ => false
/-- This type's values and none: any value may be nothing already. -/
def Ty.maybe : Ty → Ty | .any => .any | type => .optional type
/-- Whether no value stands as one of it. -/
def Ty.empty : Ty → Bool | .never | .unsaid => true | _ => false
/-- Whether no value of it is a missing one. -/
def Ty.sure : Ty → Bool | .optional _ | .any => false | _ => true
theorem Ty.refers_sure {type : Ty} (refers : type.refers = true) : type.sure = true := by cases type <;> first | rfl | cases refers
/-- Whether a list of these items may be read as one of items that may be missing. -/
def Ty.seen_as (inner item : Ty) : Prop := inner = .optional item ∨ item.refers = true ∧ inner = item
instance {inner item : Ty} : Decidable (inner.seen_as item) := by unfold Ty.seen_as; infer_instance
/-- Whether its values are lists. -/
def Ty.lists : Ty → Bool | .list _ | .seen _ => true | _ => false
/-- Whether its values are objects, which have a place. -/
def Ty.object : Ty → Bool | .record _ | .list _ | .seen _ => true | _ => false
/-- Whether two of it are one where their references are: objects, also those that may be missing. -/
def Ty.identified : Ty → Bool | .optional type | type => type.object
/-- Every value of the one is one of the wider. -/
def Ty.fits : Ty → Ty → Prop
  | .small bits, .small more => bits ≤ more
  | .small _, .int => True
  | .list one, .seen item | .list one, .optional (.seen item) | .optional (.list one), .optional (.seen item) => one.seen_as item
  | one, .optional item => one = .optional item ∨ (item.refers = true ∧ one = item)
  | .optional item, .any => item = .int ∨ item = .truth ∨ item.refers = true
  | one, .any => one = .any ∨ one.refers = true
  | one, wider => one = wider
/-- The type of ints that hold this one's values. -/
def Ty.plain : Ty → Ty | .small _ => .int | type => type
instance {type wider : Ty} : Decidable (type.fits wider) := by unfold Ty.fits; split <;> infer_instance
theorem Ty.fits_plain (type : Ty) : type.fits type.plain := by cases type <;> simp [fits, plain]
theorem Ty.fits_self (type : Ty) : type.fits type := by cases type <;> simp [fits]
/-- Several, each one of its own wider type. -/
def Ty.all_fit : List Ty → List Ty → Prop
  | [], [] => True
  | type :: types, wider :: more => type.fits wider ∧ all_fit types more
  | _, _ => False
instance Ty.all_fit_decided : ∀ {types more : List Ty}, Decidable (Ty.all_fit types more)
  | [], [] => .isTrue trivial
  | _ :: types, _ :: more => have := @Ty.all_fit_decided types more; inferInstanceAs (Decidable (_ ∧ _))
  | [], _ :: _ | _ :: _, [] => .isFalse id
theorem Ty.all_fit_map {wider : Ty → Ty} (fits : ∀ type : Ty, type.fits (wider type)) : ∀ types, all_fit types (types.map wider)
  | [] => trivial
  | _ :: types => ⟨fits _, all_fit_map fits types⟩
/-- A number that is one of this type's values. -/
def Ty.has : Ty → Int → Prop | .int, _ => True | .small bits, n => n.natAbs < 2 ^ bits | _, _ => False
instance {type : Ty} : Decidable (type.has n) := by cases type <;> unfold Ty.has <;> infer_instance

/-- A case of an enum as its module holds it: a struct of its tag and its parts. -/
structure Shape where
  enum : String
  tag : u32
  place : typeidx
  parts : List Ty
deriving DecidableEq, Repr

/-- A class as its module holds its instances: as a case's value, but its fields can be written; and their names. -/
structure Class extends Shape where
  fields : List String
  /-- whether the struct begins with the tag: a map's begins with its keys -/
  tagged : Bool := true
deriving DecidableEq, Repr
/-- What stands in an instance's struct before its fields. -/
def Class.front (made : Class) : List val := if made.tagged then [number (.I32 made.tag)] else []

/-- A store and where in it the program's objects are, in the order they were made; the runtime may have made structs of
    the same types for itself. -/
structure Memory extends store where
  /-- each object's struct and type -/
  placed : List (structaddr × Ty)
  /-- the arrays its lists keep their items in -/
  arrays : List arrayaddr
  /-- the same of the program's other half in this store: the runtime that keeps the big ints for the program that is run, or that program for the runtime -/
  others : List (structaddr × Ty)
  otherArrays : List arrayaddr
  /-- the ints past a word that the runtime keeps, by their places -/
  ints : List Int
instance : Coe Memory store := ⟨Memory.tostore⟩
/-- The same store, seen by the program's other half. -/
def Memory.turned (s : Memory) : Memory := { s with placed := s.others, arrays := s.otherArrays, others := s.placed, otherArrays := s.arrays }

/-- How a module holds the lists of one type: a struct of the count, the items' array, where the items start in it and how
    far other lists share it; and the array's type. -/
structure Listing where
  place : typeidx
  items : typeidx
deriving DecidableEq, Repr
/-- A function's place in the module and its type. -/
structure Signature where
  place : funcidx
  takes : List Ty
  gives : Ty
deriving DecidableEq, Repr
/-- How a module holds a function used as a value: a struct of its place in the table, or one of its places, where it has any, and, where it keeps some of the variables
    around it, a struct of them; each place in the table says for which kind of function it is: what one there takes and gives. `owns` are the function itself and its copies, each given the second struct first. -/
structure Closure where
  slots : List (Nat × String)
  captured : List (String × Ty)
  kept : Option typeidx
  owns : List Signature
deriving DecidableEq, Repr
/-- The kind a function is as a constant of the module. -/
def Closure.kind (made : Closure) : String := (made.slots.head?.map (·.2)).getD ""

/-- The types whose structs nobody writes: those of the cases, of the functions as values, of what these keep and of the boxes. -/
def frozenOf (cases : Table Shape) (closing : Option typeidx) (closures : Table Closure) (boxes : List (Ty × typeidx)) : List typeidx :=
  cases.items.map (·.2.place) ++ (closing.toList ++ (closures.items.filterMap (·.2.kept) ++ boxes.map (·.2)))

/-- The struct an object of this type is. -/
def holder (classes : Table Class) (lists : List (Ty × Listing)) : Ty → Option typeidx
  | .record word => (classes.lookup word).map (·.place)
  | .list item => (lists.lookup item).map (·.place)
  | _ => none

/-- What a word is: the word of an int, or a word that is none's. -/
def Worded (holds : Memory → u64 → Int → Prop) (s : Memory) (word : u64) : Language.Forms.Value → Prop
  | .int n => holds s word n
  | .bare n => word.toBitVec.toInt = n ∧ ¬ Small n
  | _ => False

/-- What a global holds where a constant is kept: a text, or a word. -/
def Fills (holds : Memory → u64 → Int → Prop) (text : Memory → val → String → Prop) (s : Memory) (v : val) : Language.Forms.Value → Prop
  | .text t => text s v t
  | value => ∃ word, v = int64 word ∧ Worded holds s word value

/-- A constant a module computes where it is first asked for: the global that keeps it from then on, the one that says it is there, and the
    number it is. -/
structure Constant where
  held : globaladdr
  filled : globaladdr
  value : Language.Forms.Value
/-- A store in which a constant was kept. -/
def Memory.keeping (s : Memory) (c : Constant) (one two : globalinst) (v : val) : Memory :=
  { s with GLOBALS := (s.GLOBALS.set! c.held { one with VALUE := v }).set! c.filled { two with VALUE := number (.I32 1) } }

/-- Bytes as an array holds them. -/
def lettered (bytes : List byte) : Array fieldval := (bytes.map fun b => .pack (.PACK .I8 (UInt64.ofNat b.toNat))).toArray
/-- The type of the arrays that hold bytes. -/
def Bytes (m : moduleinst) (x : typeidx) (type : deftype) : Prop := m.TYPES[x.toNat]? = some type ∧ ∃ item, expanddt type = some (.ARRAY item) ∧ item.zt = .packtype .I8

/-- The type of the structs texts are: the bytes' array, where the text starts in it, how many bytes it has and one more number. -/
def Spelled (m : moduleinst) (x : typeidx) (type : deftype) : Prop :=
  m.TYPES[x.toNat]? = some type ∧ ∃ fields, expanddt type = some (.STRUCT fields) ∧ fields.length = 4 ∧ ∀ field ∈ fields, ∃ held, field.zt = .valtype held

/-- The code that makes a text of a data segment. -/
def text_code (made : Listing) (data : dataidx) (size : u32) : List instr :=
  [.CONST (.I32 0), .CONST (.I32 size), .ARRAY_NEW_DATA made.items data, .CONST (.I32 0), .CONST (.I32 size), .CONST (.I32 0), .STRUCT_NEW made.place]
/-- A store with one text more. -/
def Memory.written (s : Memory) (items place : deftype) (size : u32) (bytes : List byte) : Memory :=
  { s with ARRAYS := s.ARRAYS ++ #[⟨items, lettered bytes⟩],
           STRUCTS := s.STRUCTS ++ #[⟨place, #[.val (.ref (.REF_ARRAY_ADDR s.ARRAYS.size)), .val (number (.I32 0)), .val (number (.I32 size)), .val (number (.I32 0))]⟩] }

/-- What the struct of a text holds: its array, where the text starts in it, its bytes, and how many share the array. -/
def text_fields (array : arrayaddr) (start size shares : u32) : Array fieldval := #[.val (.ref (.REF_ARRAY_ADDR array)), .val (number (.I32 start)), .val (number (.I32 size)), .val (number (.I32 shares))]
/-- A store in which one more text shares the bytes of this one. -/
def Memory.viewed (s : Memory) (address : structaddr) (type : deftype) (array : arrayaddr) (start size shares skipped count : u32) : Memory :=
  { s with STRUCTS := s.STRUCTS.set! address ⟨type, text_fields array start size (shares + 1)⟩ ++ #[⟨type, text_fields array (start + skipped) count 1⟩] }

/-- A variable every function reads and writes, or a constant kept from its first read on: the global that holds it and its type, and for a
    constant the one that says whether it is there. -/
structure Shared where
  held : globaladdr
  filled : Option globaladdr
  type : Ty
def Shared.places (shared : Shared) : List globaladdr := shared.held :: shared.filled.toList

/-- A step the program's own code takes in its memory: it adds something of its own or writes in what is its own. -/
inductive Own (frozen : List typeidx) (holder : Ty → Option typeidx) (types : typeidx → Option deftype) (constants : List Constant) (shared : List (String × Shared)) (holds : Memory → u64 → Int → Prop) (text : Memory → val → String → Prop) (s : Memory) : Memory → Prop where
  | thrown added : Own frozen holder types constants shared holds text s { s with EXNS := s.EXNS ++ added }
  | frozen : place ∈ frozen → types place = some new.TYPE → Own frozen holder types constants shared holds text s { s with STRUCTS := s.STRUCTS ++ #[new] }
  | object : holder type = some place → types place = some new.TYPE →
      Own frozen holder types constants shared holds text s { s with STRUCTS := s.STRUCTS ++ #[new], placed := s.placed ++ [(s.STRUCTS.size, type)] }
  | array new : Own frozen holder types constants shared holds text s { s with ARRAYS := s.ARRAYS ++ #[new], arrays := s.arrays ++ [s.ARRAYS.size] }
  | field fields : (address, type) ∈ s.placed → s.STRUCTS[address]? = some kept → Own frozen holder types constants shared holds text s { s with STRUCTS := s.STRUCTS.set! address ⟨kept.TYPE, fields⟩ }
  | item items : array ∈ s.arrays → s.ARRAYS[array]? = some kept → Own frozen holder types constants shared holds text s { s with ARRAYS := s.ARRAYS.set! array ⟨kept.TYPE, items⟩ }
  | keep : c ∈ constants → Fills holds text s v c.value → s.GLOBALS[c.held]? = some one → s.GLOBALS[c.filled]? = some two → Own frozen holder types constants shared holds text s (s.keeping c one two v)
  | global : entry ∈ shared → address ∈ entry.2.places → s.GLOBALS[address]? = some kept → Own frozen holder types constants shared holds text s { s with GLOBALS := s.GLOBALS.set! address { kept with VALUE := v } }

/-- What the program shares with the host, as the store holds it: the program's memory, in pages, and what the host has seen, after the data
    segments that stood there at the start; and the host's answers are to come from there on. -/
structure Outside (place : memaddr) (start : Array datainst) (s : store) (world : Language.Host.World) : Prop where
  held : ∃ kept pages, s.MEMS[place]? = some kept ∧ kept.BYTES.data.toList = world.memory ∧ kept.TYPE.at_ = .I32 ∧ kept.BYTES.size = pages * Language.Host.page ∧ pages ≤ 65536
  seen : s.DATAS = start ++ (world.seen.map noted).toArray
  answers : world.answers = fun n => Hosted.answers (start.size + n)
/-- That is all of the store it looks at. -/
theorem Outside.as {s s' : store} (h : Outside place start s world) (memories : s'.MEMS = s.MEMS) (segments : s'.DATAS = s.DATAS) : Outside place start s' world :=
  ⟨by rw [memories]; exact h.held, segments.trans h.seen, h.answers⟩
theorem noted_one {one two : Language.Host.Event} (same : noted one = noted two) : one = two := by
  have words {a b : u32} (h : Language.Host.letters a = Language.Host.letters b) : a = b := UInt32.toNat_inj.mp (by rw [← Language.Host.letters_number a, h, Language.Host.letters_number])
  cases one <;> cases two <;> simp only [noted, datainst.mk.injEq, ByteArray.mk.injEq, Array.mk.injEq, List.cons_append, List.cons.injEq] at same <;> try exact absurd same.1 (by decide)
  · obtain ⟨a, b⟩ := List.append_inj same.2 (by simp [Language.Host.letters])
    rw [words a, b]
  · rw [words same.2]
/-- So the store shares one thing with the host. -/
theorem Outside.one (h : Outside place start s world) (h' : Outside place start s world') : world' = world := by
  obtain ⟨⟨kept, _, a, b, _⟩, c, d⟩ := h
  obtain ⟨⟨kept', _, a', b', _⟩, c', d'⟩ := h'
  cases a.symm.trans a'
  have seen := c.symm.trans c'
  simp only [Array.append_right_inj, Array.mk.injEq] at seen
  have seen := (List.map_inj_right fun _ _ => noted_one).mp seen
  cases world; cases world'; simp_all

/-- What the words and the texts of the running program stand for. A small int is its own word; what a big one's word stands for, and
    which stores are in order, the slow words' own proof says. -/
structure Heap (functions : Array funcinst) where
  ready : Memory → Prop
  holds : Memory → u64 → Int → Prop
  /-- a value is this text -/
  text : Memory → val → String → Prop
  /-- the struct a text is and the array of its bytes -/
  spelling : Option Listing
  /-- the program's cases, by their words, and the module's types -/
  cases : Table Shape
  classes : Table Class
  lists : List (Ty × Listing)
  types : typeidx → Option deftype
  constants : List Constant
  shared : List (String × Shared)
  /-- the functions used as values, by their keys, the struct each such value is, and where the table starts -/
  closures : Table Closure
  closing : Option typeidx
  base : u32
  /-- the structs that hold an int or a truth where it may be missing, by its type -/
  boxes : List (Ty × typeidx)
  /-- where the program's memory is, and the data segments of the start -/
  memory : memaddr
  start : Array datainst
  /-- the tag of the exceptions its raises throw -/
  tag : tagaddr
  functions_kept : ready s → s.FUNCS = functions
  small : ready s → Small word.toBitVec.toInt → (holds s word n ↔ word.toBitVec.toInt = n)
  /-- A word that stands for a number is not among the lowest: it is a small int or a big one's place above them. -/
  range : ready s → holds s word n → -2 ^ 62 ≤ word.toBitVec.toInt
  /-- Equal numbers have one word: a big one is kept once. -/
  one_word : ready s → holds s one a → holds s two b → (one = two ↔ a = b)
  /-- An object is no struct that nobody writes. -/
  separate {object : Ty} {place other : typeidx} {type : deftype} : holder classes lists object = some place → types place = some type → other ∈ frozenOf cases closing closures boxes → types other ≠ some type
  /-- The program's objects are where it knows them, each at a place of its own, and so are its arrays. -/
  placed : ready s → ∀ entry ∈ s.placed, ∃ place kept, holder classes lists entry.2 = some place ∧ s.STRUCTS[entry.1]? = some kept ∧ types place = some kept.TYPE
  placed_apart : ready s → (s.placed.map (·.1)).Nodup
  arrays_there : ready s → ∀ array ∈ s.arrays, ∃ kept, s.ARRAYS[array]? = some kept
  /-- A constant said to be there is. -/
  kept : ready s → ∀ c ∈ constants, c.held ≠ c.filled ∧ ∃ one two yes, s.GLOBALS[c.held]? = some one ∧ s.GLOBALS[c.filled]? = some two ∧ two.VALUE = number (.I32 yes) ∧
    (yes ≠ 0 → Fills holds text s one.VALUE c.value)
  /-- What is shared stands in globals of its own. -/
  shared_there : ready s → ∀ entry ∈ shared, ∀ address ∈ entry.2.places, ∃ kept, s.GLOBALS[address]? = some kept
  shared_apart : ∀ entry ∈ shared, ∀ other ∈ shared, entry.1 ≠ other.1 → ∀ address ∈ entry.2.places, address ∉ other.2.places
  shared_two : ∀ entry ∈ shared, entry.2.filled ≠ some entry.2.held
  constants_apart : ∀ entry ∈ shared, ∀ address ∈ entry.2.places, ∀ c ∈ constants, address ≠ c.held ∧ address ≠ c.filled
  /-- A struct of an array of a text's bytes, all of them, is this text, and one made disturbs nothing else. -/
  text_made : spelling = some made → types made.items = some items → types made.place = some place → ready s → size.toNat = t.toUTF8.size →
    ready (s.written items place size t.toUTF8.toList) ∧ (∀ word n, holds s word n → holds (s.written items place size t.toUTF8.toList) word n) ∧
      (∀ v u, text s v u → text (s.written items place size t.toUTF8.toList) v u) ∧ text (s.written items place size t.toUTF8.toList) (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)) t
  /-- A text is a reference to a struct. -/
  text_held : text s v t → ∃ address, v = .ref (.REF_STRUCT_ADDR address)
  /-- A text is such a struct, its bytes in the array from its start on. -/
  text_there : spelling = some made → ready s → text s v t → ∃ address type array start size more held, v = .ref (.REF_STRUCT_ADDR address) ∧
    s.STRUCTS[address]? = some ⟨type, text_fields array start size more⟩ ∧ types made.place = some type ∧ size.toNat = t.toUTF8.size ∧ start.toNat + size.toNat ≤ 2 ^ 32 ∧
    s.ARRAYS[array]? = some held ∧ ∀ (i : Nat) (b : byte), t.toUTF8.toList[i]? = some b → held.FIELDS[start.toNat + i]? = some (.pack (.PACK .I8 (UInt64.ofNat b.toNat)))
  /-- A text's struct is no object's, nor of a type whose structs nobody writes. -/
  text_apart : ready s → text s (.ref (.REF_STRUCT_ADDR address)) t → ∀ entry ∈ s.placed, entry.1 ≠ address
  text_free : spelling = some made → types made.place = some type → other ∈ frozenOf cases closing closures boxes → types other ≠ some type
  /-- A struct that shares a text's bytes is the part of it they spell, and one made disturbs nothing else. -/
  text_viewed : spelling = some made → types made.place = some type → ready s → text s (.ref (.REF_STRUCT_ADDR address)) t → s.STRUCTS[address]? = some ⟨type, text_fields array began size shares⟩ →
    t = first ++ part ++ rest → skipped.toNat = first.toUTF8.size → count.toNat = part.toUTF8.size →
    ready (s.viewed address type array began size shares skipped count) ∧ (∀ word n, holds s word n → holds (s.viewed address type array began size shares skipped count) word n) ∧
      (∀ v u, text s v u → text (s.viewed address type array began size shares skipped count) v u) ∧ text (s.viewed address type array began size shares skipped count) (.ref (.REF_STRUCT_ADDR s.STRUCTS.size)) part
  /-- What the program does with its own disturbs nothing else. -/
  own : ready s → Own (frozenOf cases closing closures boxes) (holder classes lists) types constants shared holds text s s' → ready s' ∧ (∀ word n, holds s word n → holds s' word n) ∧ ∀ v t, text s v t → text s' v t
  /-- What the program does with its memory and its host neither. -/
  beyond : ready s → Outside memory start s world → Outside memory start { s with MEMS := memories, DATAS := segments } world' → (∃ more, segments = s.DATAS ++ more) →
    ready { s with MEMS := memories, DATAS := segments } ∧ (∀ word n, holds s word n → holds { s with MEMS := memories, DATAS := segments } word n) ∧ ∀ v t, text s v t → text { s with MEMS := memories, DATAS := segments } v t

variable {functions : Array funcinst} (heap : Heap functions)

/-- What is shared with the host is this. -/
def Heap.outside (s : Memory) (world : Language.Host.World) : Prop := Outside heap.memory heap.start s world

/-- The struct an object of this type is. -/
def Heap.holder : Ty → Option typeidx := Language.Wasm.holder heap.classes heap.lists
/-- A struct of parts and what stands before them: a case's value or an instance of a class. -/
def Heap.makes (word : String) (made : Shape) (front : List val) : Prop :=
  (heap.cases.lookup word = some made ∧ front = [number (.I32 made.tag)]) ∨ ∃ one : Class, heap.classes.lookup word = some one ∧ one.toShape = made ∧ front = one.front
/-- The types whose structs nobody writes. -/
def Heap.frozen : List typeidx := frozenOf heap.cases heap.closing heap.closures heap.boxes
/-- Nothing changes a struct of this type. -/
def Heap.fixed (type : deftype) : Prop := ∃ place ∈ heap.frozen, heap.types place = some type
theorem lookup_mem {κ : Type} [BEq κ] [LawfulBEq κ] {key : κ} {table : List (κ × α)} (h : table.lookup key = some entry) : (key, entry) ∈ table := by
  induction table with
  | nil => simp at h
  | cons first table ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)
theorem Heap.case_frozen {heap : Heap functions} (known : heap.cases.lookup word = some made) : made.place ∈ heap.frozen :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, Table.mem known, rfl⟩)
theorem Heap.closing_frozen {heap : Heap functions} (known : heap.closing = some place) : place ∈ heap.frozen :=
  List.mem_append_right _ (List.mem_append_left _ (by simp [known]))
theorem Heap.kept_frozen {heap : Heap functions} (known : heap.closures.lookup key = some made) (kept : made.kept = some place) : place ∈ heap.frozen :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, Table.mem known, kept⟩)))
theorem Heap.box_frozen {heap : Heap functions} {item : Ty} (known : heap.boxes.lookup item = some place) : place ∈ heap.frozen :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, lookup_mem known, rfl⟩)))

/-- An exception of this store carries this text, as a raise throws it: the value raised and its text, here one. -/
def Heap.raised (s : Memory) (exception : exnaddr) (t : String) : Prop := ∃ v, s.EXNS[exception]? = some ⟨heap.tag, #[v, v]⟩ ∧ heap.text s v t

/-- From a store to a later one, still in order, each word stands for the number it stood for. -/
def Heap.Later (before after : Memory) : Prop :=
  heap.ready after ∧ (∀ word n, heap.holds before word n → heap.holds after word n) ∧ (∀ v t, heap.text before v t → heap.text after v t) ∧
    (∀ (address : structaddr) (kept : structinst), before.STRUCTS[address]? = some kept → heap.fixed kept.TYPE → after.STRUCTS[address]? = some kept) ∧
    ∀ (place : Nat) (entry : structaddr × Ty), before.placed[place]? = some entry → after.placed[place]? = some entry
/-- The same where no object is made or written, and nothing that is shared. -/
structure Heap.Calm (before after : Memory) : Prop where
  later : heap.Later before after
  objects : after.placed = before.placed
  arrays : after.arrays = before.arrays
  kept : ∀ entry ∈ before.placed, after.STRUCTS[entry.1]? = before.STRUCTS[entry.1]?
  items : ∀ array ∈ before.arrays, after.ARRAYS[array]? = before.ARRAYS[array]?
  globals : ∀ entry ∈ heap.shared, ∀ address ∈ entry.2.places, after.GLOBALS[address]? = before.GLOBALS[address]?
/-- And nothing of what is shared with the host. -/
structure Heap.Quiet (before after : Memory) : Prop extends heap.Calm before after where
  still : ∀ world, heap.outside before world → heap.outside after world

theorem Heap.Later.trans {heap : Heap functions} (first : heap.Later a b) (next : heap.Later b c) : heap.Later a c :=
  ⟨next.1, fun word n h => next.2.1 word n (first.2.1 word n h), fun v t h => next.2.2.1 v t (first.2.2.1 v t h),
    fun address kept there is => next.2.2.2.1 address kept (first.2.2.2.1 address kept there is) is,
    fun place entry there => next.2.2.2.2 place entry (first.2.2.2.2 place entry there)⟩
theorem Heap.Later.same {heap : Heap functions} (ready : heap.ready s) : heap.Later s s := ⟨ready, fun _ _ h => h, fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => h⟩
theorem Heap.Quiet.trans {heap : Heap functions} (first : heap.Quiet a b) (next : heap.Quiet b c) : heap.Quiet a c :=
  ⟨⟨first.later.trans next.later, next.objects.trans first.objects, next.arrays.trans first.arrays,
    fun entry member => (next.kept entry (first.objects ▸ member)).trans (first.kept entry member), fun array member => (next.items array (first.arrays ▸ member)).trans (first.items array member),
    fun entry member address there => (next.globals entry member address there).trans (first.globals entry member address there)⟩, fun world is => next.still world (first.still world is)⟩
theorem Heap.Quiet.same {heap : Heap functions} (ready : heap.ready s) : heap.Quiet s s := ⟨⟨.same ready, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ is => is⟩

/-- A property of a value in a store: it stands for this whole number, or for this truth. -/
abbrev Right := Memory → val → Prop
def Heap.whole (n : Int) : Right := fun s v => ∃ word, v = int64 word ∧ heap.holds s word n
def truth (yes : Bool) : Right := fun _ v => v = number (.I32 (boolToU32 yes))

/-- The word of a small result stands for it. -/
theorem Heap.small_whole {heap : Heap functions} (ready : heap.ready s) (small : Small word.toBitVec.toInt) (is : word.toBitVec.toInt = n) : heap.whole n s (int64 word) :=
  ⟨word, rfl, (heap.small ready small).mpr is⟩

/-- The function at this place answers a call with two ints it is asked by this operation on what they stand for: a finished run of less than
    2^62 steps with the call in it goes on with a right value in the call's place. -/
def Heap.Computes (m : moduleinst) (x : funcidx) (asked : Int → Int → Prop) (right : Int → Int → Right) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under one two a b type rest after outcome}, d ≤ 2 ^ 62 → asked a b → heap.ready s → heap.holds s one a → heap.holds s two b →
    Within d (s, own) (under ++ pushed [int64 two, int64 one] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ (s' : Memory) (v : val), heap.Quiet s s' ∧ right a b s' v ∧ Within d (s', own) (under ++ [val_to_instr v]) rest after outcome

/-- What the digits of a number may be at most for the runtime's own reading of them to be proven: 63 of them. -/
def Spellable (n : Nat) : Prop := n < 10 ^ 63
instance {n : Nat} : Decidable (Spellable n) := inferInstanceAs (Decidable (_ < _))
/-- The function at this place gives the number whose digits it is called with, where it is one of these ints. -/
def Heap.Counts (m : moduleinst) (x : funcidx) (ints : List Int) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under v type rest after outcome} {n : Nat}, d ≤ 2 ^ 62 → (n : Int) ∈ ints → Spellable n → heap.ready s → heap.text s v (toString n) →
    Within d (s, own) (under ++ pushed [v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ (s' : Memory) (word : u64), heap.Quiet s s' ∧ heap.holds s' word n ∧ Within d (s', own) (under ++ pushed [int64 word]) rest after outcome

/-- The function at this place raises the text it is called with: a finished run with the call in it ends in an exception. -/
def Heap.Raises (m : moduleinst) (x : funcidx) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under v t type rest after outcome}, heap.ready s → heap.text s v t →
    Within d (s, own) (under ++ pushed [v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ (s' : Memory) (exception : exnaddr), heap.Quiet s s' ∧ heap.raised s' exception t ∧ after = ((s' : store), own) ∧ outcome = .thrown exception

/-- The function at this place answers whether the two texts it is called with are one, in a run of less than 2^62 steps. -/
def Heap.Equates (m : moduleinst) (x : funcidx) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under v w a b type rest after outcome}, d ≤ 2 ^ 62 → heap.ready s → heap.text s v a → heap.text s w b →
    Within d (s, own) (under ++ pushed [w, v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ s' : Memory, heap.Quiet s s' ∧ Within d (s', own) (under ++ [val_to_instr (number (.I32 (boolToU32 (a = b))))]) rest after outcome

/-- The function at this place joins the two texts it is called with, where they are not too long for one. -/
def Heap.Joins (heap : Heap functions) (m : moduleinst) (x : funcidx) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d} {s : Memory} {own under v w a b type rest after outcome}, a.toUTF8.size + b.toUTF8.size < 2 ^ 32 → heap.ready s → heap.text s v a → heap.text s w b →
    Within d (s, own) (under ++ pushed [w, v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ (s' : Memory) (u : val), heap.Quiet s s' ∧ heap.text s' u (a ++ b) ∧ Within d (s', own) (under ++ [val_to_instr u]) rest after outcome

/-- The function at this place spells the numbers of a kind, each as this text, and changes nothing that is there. -/
def Heap.Tells (heap : Heap functions) (m : moduleinst) (x : funcidx) (kind : Int → Prop) (spelling : Int → String) : Prop :=
  ∃ address callee takes gives, m.FUNCS[x.toNat]? = some address ∧ functions[address]? = some callee ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ takes.length = 1 ∧
    ∀ {d} {s : Memory} {own under word n type rest after outcome}, kind n → heap.ready s → heap.holds s word n →
      Within d (s.tostore, own) (under ++ pushed [int64 word] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
        ∃ (s' : Memory) (u : val), heap.Quiet s s' ∧ heap.text s' u (spelling n) ∧ Within d (s'.tostore, own) (under ++ [val_to_instr u]) rest after outcome

/-- A function that throws its text twice, as the value raised and as its text, raises it. -/
theorem raises_text {heap : Heap functions} (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee) (typed : expanddt callee.TYPE = some (.FUNC [one] gives))
    (code : callee.CODE = .wasm ⟨place, [], [.LOCAL_GET 0, .LOCAL_GET 0, .THROW x']⟩)
    (carried : callee.MODULE.TAGS[x'.toNat]? = some heap.tag) (tagged : ∀ (s : Memory) locals, heap.ready s → ∃ tag type a b, tag_z (s, ⟨locals, callee.MODULE⟩) x' = some tag ∧ as_deftype tag.TYPE = some type ∧ expanddt type = some (.FUNC [a, b] [])) : heap.Raises m x := by
  refine ⟨address, at_address, fun {d s own under v t type rest after outcome} ready is h => ?_⟩
  obtain ⟨lower, between, inside, _, body, fallen, _, _⟩ := reference_ends (arguments := [v]) (by rw [heap.functions_kept ready]; exact found) typed code rfl h
  have thrown := straight_ends (code := [.LOCAL_GET 0, .LOCAL_GET 0]) (rest := [.THROW x']) (stack := []) (stack' := [v, v]) rfl body
  obtain ⟨under', held, next, given, shape, ⟨values, tag, tag_type, takes, tag_place, tag_known, is_type, expands, at_tag, size, rfl, rfl, rfl⟩, thrown⟩ := follows.ends rfl rfl thrown
  obtain ⟨tag', type', a, b, known, is_type', expands'⟩ := tagged s _ ready
  cases at_tag.symm.trans carried
  cases tag_known.symm.trans known
  cases is_type.symm.trans is_type'
  cases expands.symm.trans expands'
  obtain ⟨_, same⟩ := List.append_inj' (s₁ := []) shape (by simp [pushed, vals_to_instrs, size])
  obtain rfl : [v, v] = values := (List.map_inj_right fun _ _ => one_value).mp same
  obtain ⟨rfl, rfl⟩ := ends_thrown thrown
  obtain ⟨rfl, rfl⟩ := fallen (.inr ⟨_, rfl⟩)
  have apart := heap.own ready (.thrown #[⟨heap.tag, #[v, v]⟩])
  have later : heap.Quiet s { s with EXNS := s.EXNS ++ #[⟨heap.tag, #[v, v]⟩] } := ⟨⟨⟨apart.1, apart.2.1, apart.2.2, fun _ _ h _ => h, fun _ _ h => h⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ is => is.as rfl rfl⟩
  exact ⟨_, _, later, ⟨v, by simp [add_exninst, exninst_z], later.later.2.2.1 _ _ is⟩, rfl, rfl⟩
rests_on raises_text

/-- An operation as emitted: its guard on the stack, the slow word called where it says so, else the machine's result. -/
theorem guarded {heap : Heap functions} {s : Memory} {m : moduleinst} {stack : List val} {locals : Locals} (slow : test ≠ 0 → heap.Computes m x asked right) (short : d ≤ 2 ^ 62) (is_asked : asked a b) (ready : heap.ready s)
    (operands : straight locals [] push = some (locals, [int64 two, int64 one])) (result : straight locals [] fast_code = some (locals, [fast]))
    (one_holds : heap.holds s one a) (two_holds : heap.holds s two b) (exact_there : test = 0 → right a b s fast)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 test) :: stack)) (.IF (._RESULT (some type)) (push ++ [.CALL x]) fast_code :: rest) after outcome) :
    ∃ (s' : Memory) (v : val), heap.Quiet s s' ∧ right a b s' v ∧ Within d (s', ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome := by
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  split at body
  · next through =>
    have := straight_ends (rest := []) (stack := []) result (by rw [List.append_nil]; exact body)
    obtain ⟨rfl, rfl⟩ := ends_done this
    cases leaves
    exact ⟨s, fast, Heap.Quiet.same ready, exact_there through, by rw [pushed_cons]; exact ends_one h⟩
  · next past =>
    obtain ⟨address, known, answers⟩ := slow past
    obtain ⟨_, called⟩ := call_reference known (straight_ends (rest := [.CALL x]) (stack := []) operands body)
    obtain ⟨s', v, later, good, ends⟩ := answers (under := []) short is_asked ready one_holds two_holds called
    obtain ⟨rfl, rfl⟩ := ends_done ends
    cases leaves
    exact ⟨_, v, later, good, by rw [pushed_cons]; exact ends_one h⟩
end Language.Wasm
