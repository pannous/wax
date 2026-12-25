/- What an operation of two ints runs to: the machine's own result where the guard falls through, else what the slow word
   gives, in a heap that holds every whole number a word stands for. -/
import guards
namespace Language.Wasm
open _root_.Wasm Language.Words

abbrev int64 (word : u64) : val := number (.I64 word)

theorem ends_one {v : val} (h : Within d z stack (val_to_instr v :: rest) after outcome) : Within d z (stack ++ [val_to_instr v]) rest after outcome :=
  values_within (given := [val_to_instr v]) (values_cons (val_to_instr_is_val _) values_nil) h

/-- `never`: the type of a form that ends without a value. -/
inductive Ty where | int | truth | text | enum (name : String) | record (name : String) | nothing | never
deriving DecidableEq, Repr
/-- How many values of the stack one of this type is. -/
def Ty.size : Ty → Nat | .nothing | .never => 0 | _ => 1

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
deriving DecidableEq, Repr

/-- What the words and the texts of the running program stand for. A small int is its own word; what a big one's word stands for, and
    which stores are in order, the slow words' own proof says. -/
structure Heap (functions : Array funcinst) where
  ready : store → Prop
  holds : store → u64 → Int → Prop
  /-- a value is this text -/
  text : store → val → String → Prop
  /-- the program's cases, by their words, and the module's types -/
  cases : List (String × Shape)
  classes : List (String × Class)
  types : typeidx → Option deftype
  functions_kept : ready s → s.FUNCS = functions
  small : ready s → Small word.toBitVec.toInt → (holds s word n ↔ word.toBitVec.toInt = n)
  /-- A word that stands for a number is not among the lowest: it is a small int or a big one's place above them. -/
  range : ready s → holds s word n → -2 ^ 62 ≤ word.toBitVec.toInt
  /-- Equal numbers have one word: a big one is kept once. -/
  one_word : ready s → holds s one a → holds s two b → (one = two ↔ a = b)
  /-- An instance of a class is no case's value. -/
  separate {name word : String} {instance_ : Class} {made : Shape} {type : deftype} : classes.lookup name = some instance_ → types instance_.place = some type → cases.lookup word = some made → types made.place ≠ some type
  /-- A new case's value or a new instance disturbs nothing. -/
  grown : ready s → ∀ added word shape, (cases.lookup word = some shape ∨ ∃ fields, classes.lookup word = some ⟨shape, fields⟩) → types shape.place = some added.TYPE → let grown := { s with STRUCTS := s.STRUCTS ++ #[added] }
    ready grown ∧ (∀ word n, holds s word n → holds grown word n) ∧ ∀ v t, text s v t → text grown v t
  /-- Nor does a write to an instance's field. -/
  written {word : String} {instance_ : Class} {address : structaddr} {kept : structinst} : ready s → s.STRUCTS[address]? = some kept → classes.lookup word = some instance_ → types instance_.place = some kept.TYPE → ∀ fields, let written := { s with STRUCTS := s.STRUCTS.set! address ⟨kept.TYPE, fields⟩ }
    ready written ∧ (∀ word n, holds s word n → holds written word n) ∧ ∀ v t, text s v t → text written v t
  /-- Nothing here asks which exceptions a store has. -/
  apart : ready s → ∀ added, let thrown := { s with EXNS := s.EXNS ++ added }
    ready thrown ∧ (∀ word n, holds s word n → holds thrown word n) ∧ ∀ v t, text s v t → text thrown v t

variable {functions : Array funcinst} (heap : Heap functions)

/-- A struct this module makes: a case's value or an instance of a class. -/
def Heap.makes (word : String) (made : Shape) : Prop := heap.cases.lookup word = some made ∨ ∃ fields, heap.classes.lookup word = some ⟨made, fields⟩
/-- A struct of this type is a case's value, which nothing changes. -/
def Heap.fixed (type : deftype) : Prop := ∃ word shape, heap.cases.lookup word = some shape ∧ heap.types shape.place = some type

/-- A struct of this type is an instance of a class. -/
def Heap.changing (type : deftype) : Prop := ∃ word instance_, heap.classes.lookup word = some instance_ ∧ heap.types instance_.place = some type
/-- What a write leaves as it is: a struct's type and its tag. -/
def kind (s : store) (address : structaddr) : Option (deftype × Option fieldval) := s.STRUCTS[address]?.map fun kept => (kept.TYPE, kept.FIELDS[0]?)
open Classical in
noncomputable def Heap.counts (kind : Option (deftype × Option fieldval)) : Bool := decide (∃ type tag, kind = some (type, tag) ∧ heap.changing type)
/-- The program's objects in a store, in the order they were made: every struct that is an instance of a class. -/
noncomputable def Heap.objects (s : store) : List structaddr := (List.range s.STRUCTS.size).filter fun address => heap.counts (kind s address)

variable {heap} in
theorem Heap.objects_same {s s' : store} (size : s'.STRUCTS.size = s.STRUCTS.size) (same : ∀ address, kind s' address = kind s address) : heap.objects s' = heap.objects s := by
  simp only [Heap.objects, size, same]
variable {heap} in
/-- A new struct is the last object where it is an instance, else none. -/
theorem Heap.objects_grown {s : store} (new : structinst) :
    (heap.changing new.TYPE → heap.objects { s with STRUCTS := s.STRUCTS ++ #[new] } = heap.objects s ++ [s.STRUCTS.size]) ∧
    (¬ heap.changing new.TYPE → heap.objects { s with STRUCTS := s.STRUCTS ++ #[new] } = heap.objects s) := by
  have old : ∀ address ∈ List.range s.STRUCTS.size, kind { s with STRUCTS := s.STRUCTS ++ #[new] } address = kind s address := fun address member => by
    simp only [kind]; rw [Array.getElem?_append_left (List.mem_range.mp member)]
  have last : kind { s with STRUCTS := s.STRUCTS ++ #[new] } s.STRUCTS.size = some (new.TYPE, new.FIELDS[0]?) := by simp [kind]
  have split : heap.objects { s with STRUCTS := s.STRUCTS ++ #[new] } = heap.objects s ++ [s.STRUCTS.size].filter fun _ => heap.counts (some (new.TYPE, new.FIELDS[0]?)) := by
    simp only [Heap.objects, Array.size_append, List.size_toArray, List.length_singleton, List.range_succ, List.filter_append]
    congr 1
    · exact List.filter_congr fun address member => by rw [old address member]
    · exact List.filter_congr fun address member => by rw [List.mem_singleton.mp member, last]
  exact ⟨fun yes => by rw [split]; simp [Heap.counts, yes], fun no => by rw [split]; simp [Heap.counts, no]⟩
theorem Heap.objects_kept {heap : Heap functions} {address : structaddr} (member : address ∈ heap.objects s) : ∃ kept, s.STRUCTS[address]? = some kept ∧ heap.changing kept.TYPE := by
  simp only [Heap.objects, Heap.counts, List.mem_filter, decide_eq_true_eq] at member
  obtain ⟨_, type, tag, is, changing⟩ := member
  simp only [kind, Option.map_eq_some_iff, Prod.mk.injEq] at is
  obtain ⟨kept, there, rfl, _⟩ := is
  exact ⟨kept, there, changing⟩

/-- An exception of this store carries this text, as a raise throws it: the value raised and its text, here one. -/
def Heap.raised (s : store) (exception : exnaddr) (t : String) : Prop := ∃ tag v, s.EXNS[exception]? = some ⟨tag, #[v, v]⟩ ∧ heap.text s v t

/-- From a store to a later one, still in order, each word stands for the number it stood for. -/
def Heap.Later (before after : store) : Prop :=
  heap.ready after ∧ (∀ word n, heap.holds before word n → heap.holds after word n) ∧ (∀ v t, heap.text before v t → heap.text after v t) ∧
    (∀ (address : structaddr) (kept : structinst), before.STRUCTS[address]? = some kept → heap.fixed kept.TYPE → after.STRUCTS[address]? = some kept) ∧
    ∀ (place : Nat) (address : structaddr), (heap.objects before)[place]? = some address → (heap.objects after)[place]? = some address ∧ kind after address = kind before address
/-- The same where no object is made or written. -/
structure Heap.Quiet (before after : store) : Prop where
  later : heap.Later before after
  objects : heap.objects after = heap.objects before
  kept : ∀ address : structaddr, address ∈ heap.objects before → after.STRUCTS[address]? = before.STRUCTS[address]?

theorem Heap.Later.trans {heap : Heap functions} (first : heap.Later a b) (next : heap.Later b c) : heap.Later a c :=
  ⟨next.1, fun word n h => next.2.1 word n (first.2.1 word n h), fun v t h => next.2.2.1 v t (first.2.2.1 v t h),
    fun address kept there is => next.2.2.2.1 address kept (first.2.2.2.1 address kept there is) is,
    fun place address there => let one := first.2.2.2.2 place address there; let two := next.2.2.2.2 place address one.1; ⟨two.1, two.2.trans one.2⟩⟩
theorem Heap.Later.same {heap : Heap functions} (ready : heap.ready s) : heap.Later s s := ⟨ready, fun _ _ h => h, fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => ⟨h, rfl⟩⟩
theorem Heap.Quiet.trans {heap : Heap functions} (first : heap.Quiet a b) (next : heap.Quiet b c) : heap.Quiet a c :=
  ⟨first.later.trans next.later, next.objects.trans first.objects, fun address member => (next.kept address (first.objects ▸ member)).trans (first.kept address member)⟩
theorem Heap.Quiet.same {heap : Heap functions} (ready : heap.ready s) : heap.Quiet s s := ⟨.same ready, rfl, fun _ _ => rfl⟩

/-- A property of a value in a store: it stands for this whole number, or for this truth. -/
abbrev Right := store → val → Prop
def Heap.whole (n : Int) : Right := fun s v => ∃ word, v = int64 word ∧ heap.holds s word n
def truth (yes : Bool) : Right := fun _ v => v = number (.I32 (boolToU32 yes))

/-- The word of a small result stands for it. -/
theorem Heap.small_whole {heap : Heap functions} (ready : heap.ready s) (small : Small word.toBitVec.toInt) (is : word.toBitVec.toInt = n) : heap.whole n s (int64 word) :=
  ⟨word, rfl, (heap.small ready small).mpr is⟩

/-- The function at this place answers a call with two ints it is asked by this operation on what they stand for: a finished run with the
    call in it goes on with a right value in the call's place. -/
def Heap.Computes (m : moduleinst) (x : funcidx) (asked : Int → Int → Prop) (right : Int → Int → Right) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d s own under one two a b type rest after outcome}, asked a b → heap.ready s → heap.holds s one a → heap.holds s two b →
    Within d (s, own) (under ++ pushed [int64 two, int64 one] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ s' v, heap.Quiet s s' ∧ right a b s' v ∧ Within d (s', own) (under ++ [val_to_instr v]) rest after outcome

/-- The function at this place raises the text it is called with: a finished run with the call in it ends in an exception. -/
def Heap.Raises (m : moduleinst) (x : funcidx) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d s own under v t type rest after outcome}, heap.ready s → heap.text s v t →
    Within d (s, own) (under ++ pushed [v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ s' exception, heap.Quiet s s' ∧ heap.raised s' exception t ∧ after = (s', own) ∧ outcome = .thrown exception

/-- The function at this place answers whether the two texts it is called with are one. -/
def Heap.Equates (m : moduleinst) (x : funcidx) : Prop :=
  ∃ address, m.FUNCS[x.toNat]? = some address ∧ ∀ {d s own under v w a b type rest after outcome}, heap.ready s → heap.text s v a → heap.text s w b →
    Within d (s, own) (under ++ pushed [w, v] ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome →
      ∃ s', heap.Quiet s s' ∧ Within d (s', own) (under ++ [val_to_instr (number (.I32 (boolToU32 (a = b))))]) rest after outcome

/-- A function that throws its text twice, as the value raised and as its text, raises it. -/
theorem raises_text {heap : Heap functions} (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee) (typed : expanddt callee.TYPE = some (.FUNC [one] gives))
    (code : callee.CODE = .wasm ⟨place, [], [.LOCAL_GET 0, .LOCAL_GET 0, .THROW x']⟩)
    (tagged : ∀ s locals, heap.ready s → ∃ tag type a b, tag_z (s, ⟨locals, callee.MODULE⟩) x' = some tag ∧ as_deftype tag.TYPE = some type ∧ expanddt type = some (.FUNC [a, b] [])) : heap.Raises m x := by
  refine ⟨address, at_address, fun {d s own under v t type rest after outcome} ready is h => ?_⟩
  obtain ⟨lower, between, inside, _, body, fallen, _, _⟩ := reference_ends (arguments := [v]) (by rw [heap.functions_kept ready]; exact found) typed code rfl h
  have thrown := straight_ends (code := [.LOCAL_GET 0, .LOCAL_GET 0]) (rest := [.THROW x']) (stack := []) (stack' := [v, v]) rfl body
  obtain ⟨under', held, next, given, shape, ⟨values, tag, tag_type, takes, tag_place, tag_known, is_type, expands, size, rfl, rfl, rfl⟩, thrown⟩ := follows.ends rfl rfl thrown
  obtain ⟨tag', type', a, b, known, is_type', expands'⟩ := tagged s _ ready
  cases tag_known.symm.trans known
  cases is_type.symm.trans is_type'
  cases expands.symm.trans expands'
  obtain ⟨_, same⟩ := List.append_inj' (s₁ := []) shape (by simp [pushed, vals_to_instrs, size])
  obtain rfl : [v, v] = values := (List.map_inj_right fun _ _ => one_value).mp same
  obtain ⟨rfl, rfl⟩ := ends_thrown thrown
  obtain ⟨rfl, rfl⟩ := fallen (.inr ⟨_, rfl⟩)
  have apart := heap.apart ready #[⟨tag_place, #[v, v]⟩]
  have later : heap.Quiet s { s with EXNS := s.EXNS ++ #[⟨tag_place, #[v, v]⟩] } := ⟨⟨apart.1, apart.2.1, apart.2.2, fun _ _ h _ => h, fun _ _ h => ⟨h, rfl⟩⟩, rfl, fun _ _ => rfl⟩
  exact ⟨_, _, later, ⟨tag_place, v, by simp [add_exninst, exninst_z], later.later.2.2.1 _ _ is⟩, rfl, rfl⟩
rests_on raises_text

/-- An operation as emitted: its guard on the stack, the slow word called where it says so, else the machine's result. -/
theorem guarded {heap : Heap functions} {s : store} {m : moduleinst} {stack : List val} {locals : Locals} (slow : heap.Computes m x asked right) (is_asked : asked a b) (ready : heap.ready s)
    (operands : straight locals [] push = some (locals, [int64 two, int64 one])) (result : straight locals [] fast_code = some (locals, [fast]))
    (one_holds : heap.holds s one a) (two_holds : heap.holds s two b) (exact_there : test = 0 → right a b s fast)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 test) :: stack)) (.IF (._RESULT (some type)) (push ++ [.CALL x]) fast_code :: rest) after outcome) :
    ∃ s' v, heap.Quiet s s' ∧ right a b s' v ∧ Within d (s', ⟨locals, m⟩) (pushed (v :: stack)) rest after outcome := by
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  split at body
  · next through =>
    have := straight_ends (rest := []) (stack := []) result (by rw [List.append_nil]; exact body)
    obtain ⟨rfl, rfl⟩ := ends_done this
    cases leaves
    exact ⟨s, fast, Heap.Quiet.same ready, exact_there through, by rw [pushed_cons]; exact ends_one h⟩
  · obtain ⟨address, known, answers⟩ := slow
    obtain ⟨_, called⟩ := call_reference known (straight_ends (rest := [.CALL x]) (stack := []) operands body)
    obtain ⟨s', v, later, good, ends⟩ := answers (under := []) is_asked ready one_holds two_holds called
    obtain ⟨rfl, rfl⟩ := ends_done ends
    cases leaves
    exact ⟨_, v, later, good, by rw [pushed_cons]; exact ends_one h⟩
end Language.Wasm
