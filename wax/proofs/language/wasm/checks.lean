/- Reads the forms and the code of one function together and says which code stands for which form; what it accepts is
   `Compiled`, so a run of the kernel on a real function is the proof that it was compiled right. -/
import sound
import helpers
import closures
import slices
import held
import tags
import index
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Form Function Pattern Program limitOf Sieve)
variable [Hosted]
set_option linter.unusedSectionVars false

instance {type one : Ty} : Decidable (type.or_never one) := inferInstanceAs (Decidable (_ ∨ _))

/-- The code after a row's: its operands into scratch locals, the machine's result and the guards, then the choice. -/
def after_row (row : Row) (l r o : localidx) (slow : funcidx) (code : List instr) : Option (List instr) :=
  match after_code ([.LOCAL_SET r, .LOCAL_SET l, .LOCAL_GET l, .LOCAL_GET r, row.machine, .LOCAL_SET o] ++ row.test l r o) code with
  | some (.IF (._RESULT type) one other :: rest) =>
    if type = some row.result then match after_code ([.LOCAL_GET l, .LOCAL_GET r] ++ [.CALL slow]) one, after_code [.LOCAL_GET o] other with
      | some [], some [] => some rest
      | _, _ => none
    else none
  | _ => none
theorem after_row_is (h : after_row row l r o slow code = some rest) : code = row_code row l r o slow ++ rest := by
  unfold after_row at h
  split at h <;> try cases h
  next head =>
  split at h <;> try cases h
  next is =>
  split at h <;> cases h
  next one other =>
  rw [after_code_is head, after_code_is one, after_code_is other, is, row_code]
  simp

/-- What reading forms and code gives: the types the forms' values have, the names known after them, and the code left. -/
abbrev Read := List Ty × Slots × List instr
/-- The type of a choice between two arms: one that never ends takes the other's, of two the wider, and where neither is wider any. -/
def Ty.joined (yes no : Ty) : Ty := if yes = .never ∨ yes.fits no then no else if no = .never ∨ no.fits yes then yes else .any
/-- What an operation on a list takes with it: its item may be of a type that fits. -/
def taking : List Ty → List Ty
  | .list item :: types => .list item :: types.map fun type => if type.fits item then item else type.plain
  | types => types.map Ty.plain
/-- The struct a reference to a value of this type names. -/
def Module.struct (m : Module) : Ty → Option typeidx
  | .list item => (m.lists.lookup item).map (·.place)
  | .seen item => (m.lists.lookup (.optional item)).map (·.place)
  | .record word => (m.classes.lookup word).map (·.place)
  | .enum _ => (m.cases.find? (·.2.parts = [])).map (·.2.place)
  | .text => m.spelling.map (·.place)
  | .function _ => m.closing
  | item => m.boxes.lookup item
/-- A value that is always there is one that may be missing. -/
theorem Ty.fits_missing {type : Ty} (refers : type.refers = true) : type.fits (.optional type) := by
  cases type <;> first | exact Or.inr ⟨refers, rfl⟩ | cases refers
/-- The type of what is missing, by the struct its reference names: one that is wanted here, or the first. Where it names a case's struct it is what is wanted,
    and where it names none that, or any, as what is given and dropped. -/
def Module.missing (m : Module) (wants : List Ty) : heaptype → Option Ty
  | .typeuse (._IDX place) => ((wants.map fun | .optional item => item | type => type).find? (m.struct · = some place)) <|> ((m.boxes.find? (·.2 = place)).map (·.1)) <|>
      ((m.classes.find? (·.2.place = place)).map (.record ·.1)) <|> ((m.lists.find? (·.2.place = place)).map (.list ·.1)) <|> ((m.spelling.filter (·.place = place)).map fun _ => .text) <|> wanted
  | _ => wanted <|> some .text
where wanted : Option Ty := wants.findSome? fun | .optional item => some item | _ => none

/-- The type of a list's items, by its struct and the items it is made of: one that is wanted here, or the first. -/
def Module.listing (m : Module) (wants : List Ty) (place : typeidx) (types : List Ty) : Option Ty :=
  let holds (item : Ty) : Bool := Ty.all_fit types (List.replicate types.length item)
  let wanted (item : Ty) : Option Ty := if m.struct (.list item) = some place ∧ holds item then some item else none
  (wants.findSome? fun | .list item | .optional (.list item) => wanted item | .seen item | .optional (.seen item) => wanted (.optional item) | _ => none) <|>
    (m.lists.find? fun (item, made) => made.place = place ∧ holds item).map (·.1)

theorem either {one other : Option α} (h : (one.orElse fun _ => other) = some value) : one = some value ∨ other = some value := by
  cases one <;> simp_all [Option.orElse]

def always : Form → Bool | .truth yes => yes | _ => false
theorem always_is (h : always condition = true) : condition = .truth true := by
  unfold always at h; split at h
  · subst h; rfl
  · cases h

/-- A loop's type, where its body was read so and only the jump to the next round is left. -/
def reads_round (body : Bool → Option Read) (out : labelidx) (forever isOpen : Bool) : Option Ty := match body isOpen with
  | some ([type], _, code) => match after_code (dropped type) code with
    | some [.BR round] => if out = 1 ∧ round = 0 ∧ (isOpen = false → forever = true) then some (if isOpen then .nothing else .never) else none
    | _ => none
  | _ => none
theorem reads_round_is (h : reads_round body out forever isOpen = some type) :
    out = 1 ∧ (isOpen = false → forever = true) ∧ type = (if isOpen then .nothing else .never) ∧ ∃ round after, body isOpen = some ([round], after, dropped round ++ [.BR 0]) := by
  unfold reads_round at h
  split at h <;> try cases h
  split at h <;> try cases h
  next left =>
  split at h <;> cases h
  next is =>
  obtain ⟨rfl, rfl, shut⟩ := is
  exact ⟨rfl, shut, rfl, _, _, by rw [← after_code_is left]; assumption⟩

/-- Code that never goes on ends in an `unreachable`, a tail call written `return` in one too. -/
def past_end : Read → Read
  | ([.never], after, .UNREACHABLE :: rest) | ([.never], after, .RETURN :: rest) => ([.never], after, rest)
  | read => read

/-- What the choices of a match's arms leave; a match of one arm has none. -/
def choice_of (m : Places) (of : Ty) (place : localidx) (patterns : List Pattern) (code : List instr) : Option (Option valtype) := match patterns with
  | pattern :: _ :: _ => match (tested m pattern of [.LOCAL_GET place]).bind (after_code · code) with
    | some (.IF (._RESULT result) _ _ :: _) => some result
    | _ => none
  | _ => some none

/-- The type of a choice's arm, whose value is dropped where the choice gives none. -/
def chosen (read : Bool → Option Read) (last : Bool) : Option Ty := match read last with
  | some ([type], _, []) => some type
  | some _ => match read false with
    | some ([type], _, rest) => match after_code (dropped type) rest with
      | some [] => some .nothing
      | _ => none
    | _ => none
  | none => none
theorem chosen_is {read : Bool → Option Read} (h : chosen read last = some type) : (∃ after, read last = some ([type], after, [])) ∨ (type = .nothing ∧ ∃ one after, read false = some ([one], after, dropped one)) := by
  unfold chosen at h
  split at h
  · next is => cases h; exact .inl ⟨_, is⟩
  · split at h <;> try cases h
    next is =>
    split at h <;> cases h
    next same => exact .inr ⟨rfl, _, _, by rw [is, after_code_is same, List.append_nil]⟩
  · cases h

/-- What puts the value raised in the handler's variable, read: the variable's place, the type it is kept at and the code left. -/
def reads_caught (m : Module) (size : Nat) (slots : Slots) (x : tagidx) : List instr → Option (localidx × Ty × List instr)
  | .LOCAL_SET place :: .DROP :: code => some (place, .any, code)
  | .LOCAL_SET value :: .LOCAL_SET said :: code => match m.spelling, (code[6]? : Option instr) with
    | some made, some (.LOCAL_SET place) => if (slots.unused value ∧ value.toNat < size) ∧ (slots.unused said ∧ said.toNat < size) then
        (after_code ((caught_code made.place x value said place).drop 2) code).map (place, .text, ·) else none
    | _, _ => none
  | _ => none

/-- A caught form read with its code: the form and the handler, each by `self`, and between them the code that keeps what was raised. -/
def reads_tried (m : Module) (size : Nat) (self : Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (labels : List Label) (slots : Slots) (body : Form) (key : String) (handler : Form) : List instr → Option (Ty × List instr)
  | .BLOCK (._RESULT result) (.BLOCK (._IDX caught) [.TRY_TABLE (._RESULT _) [.CATCH x 0] inside, .BR 1] :: code) :: rest => match reads_caught m size slots x code with
    | some (place, held, code) => match chosen (fun last => self last (.tried :: .arm :: .arm :: labels) slots [body] inside) false, chosen (fun last => self last (.arm :: labels) ((.own key, place, held) :: slots) [handler] code) last with
      | some one, some other =>
        let type := one.joined other
        if m.catching = some (x, caught) ∧ slots.takes key place size held ∧ type.or_never one ∧ type.or_never other ∧ (type = .never ∨ result.toList.length = type.size) then some (type, rest) else none
      | _, _ => none
    | none => none
  | _ => none

/-- A match's arms read with their code, each result by `self`: their types and the code left. -/
def reads_arms (m : Places) (size : Nat) (self : Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (subject : localidx) (of : Ty) (result : Option valtype) (slots : Slots) :
    List String → List Label → List Pattern → List Form → List instr → Option (List Ty × List instr)
  | taken, labels, [pattern], [form], code => match opened m.cases size subject pattern of [.LOCAL_GET subject] slots code with
    | some (inside, code) => if covers m.cases taken pattern of = true then match chosen (fun last => self last labels inside [form] code) last with
        | some type => some ([type], [])
        | none => match self last labels inside [form] code with
          | some ([type], _, rest) => some ([type], rest)
          | _ => none
      else none
    | none => none
  | taken, labels, pattern :: patterns, form :: forms, code => match tested m pattern of [.LOCAL_GET subject] with
    | some test => match after_code test code with
      | some (.IF (._RESULT made) code others :: rest) => match opened m.cases size subject pattern of [.LOCAL_GET subject] slots code with
        | some (inside, code) => match chosen (fun last => self last (.arm :: labels) inside [form] code) last, reads_arms m size self last subject of result slots (takes_all m.cases pattern ++ taken) (.arm :: labels) patterns forms others with
          | some type, some (types, []) => if made = result then some (type :: types, rest) else none
          | _, _ => none
        | none => none
      | _ => none
    | none => none
  | _, _, _, _, _ => none

mutual
/-- The locals this code writes, in its order; of a choice only those its first arm does, of a block none. -/
def locals_set : List instr → List localidx | [] => [] | one :: rest => locals_set_by one ++ locals_set rest
def locals_set_by : instr → List localidx | .LOCAL_SET x | .LOCAL_TEE x => [x] | .IF _ yes _ => locals_set yes | _ => []
end
mutual
/-- Each instruction of this code, those inside others too. -/
def all_in : List instr → List instr | [] => [] | one :: rest => one :: (all_within one ++ all_in rest)
def all_within : instr → List instr | .IF _ yes no => all_in yes ++ all_in no | .BLOCK _ code | .LOOP _ code => all_in code | _ => []
end
def used_in (code : List instr) : Used :=
  let all := all_in code
  { functions := all.filterMap fun | .CALL x => some x | _ => none
    globals := all.filterMap fun | .GLOBAL_GET x => some x | _ => none
    data := all.filterMap fun | .ARRAY_NEW_DATA _ x => some x | _ => none }
/-- What a match's code uses: of a text that a constant holds and that is made in place as well, only the one its tests, which stand first, read. -/
def Sieving.used_by (m : Sieving) (code : List instr) : Used :=
  let all := all_in code
  let used := used_in code
  let late (x : globalidx) : Bool := match (m.texts.find? (·.2 = x)).bind fun (t, _) => m.literals.find? fun one => one.1 = t ∧ one.2 ∈ used.data with
    | some (_, y) => all.findIdx (fun | .ARRAY_NEW_DATA _ made => made = y | _ => false) < all.findIdx fun | .GLOBAL_GET held => held = x | _ => false
    | none => false
  { used with globals := used.globals.filter (!late ·) }
/-- An arm that needs no test: its names' code and its result, by `self`. -/
def reads_bound (m : Sieving) (size : Nat) (self : Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (labels : List Label) (subject : localidx) (of : Ty) (slots : Slots) (sieve : Sieve) (form : Form) (code : List instr) : Option (Ty × List instr) :=
  match binds m size sieve.apart of [subject] [.LOCAL_GET subject] slots (locals_set code) with
  | some (names, inside, _) => match after_code names code with
    | some code => match chosen (fun last => self last labels inside [form] code) last with
      | some type => some (type, [])
      | none => match self last labels inside [form] code with
        | some ([type], _, rest) => some (type, rest)
        | _ => none
    | none => none
  | none => none
/-- The arms of a match of sieves read with their code, each result by `self`: their types and the code left. -/
def reads_sifts (m : Sieving) (size : Nat) (self : Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (subject : localidx) (of : Ty) (result : Option valtype) (slots : Slots) (full : Bool) :
    List Label → List Sieve → List Form → List instr → Option (List Ty × List instr)
  | _, [], [], code => if full = true then match code with
      | .UNREACHABLE :: rest => some ([], rest)
      | _ => none
    else if result = none then some ([], code) else none
  | labels, sieve :: sieves, form :: forms, code => match if full = true ∧ sieves = [] ∧ forms = [] then reads_bound m size self last labels subject of slots sieve form code else none with
    | some (type, rest) => some ([type], rest)
    | none => match asks m slots size sieve.apart of [subject] [.LOCAL_GET subject] (locals_set code) with
      | some (test, _) => match after_code test code with
        | some (.IF (._RESULT made) code others :: rest) => match binds m size sieve.apart of [subject] [.LOCAL_GET subject] slots (locals_set code) with
          | some (names, inside, _) => match after_code names code with
            | some code => match chosen (fun last => self last (.arm :: labels) inside [form] code) last, reads_sifts m size self last subject of result slots full (.arm :: labels) sieves forms others with
              | some type, some (types, []) => if made = result then some (type :: types, rest) else none
              | _, _ => none
            | none => none
          | none => none
        | _ => none
      | none => none
  | _, _, _, _ => none
/-- What the choices of a match of sieves leave. -/
def sifts_result (m : Sieving) (slots : Slots) (size : Nat) (of : Ty) (subject : localidx) (code : List instr) : List Sieve → Option valtype
  | sieve :: _ => match (asks m slots size sieve.apart of [subject] [.LOCAL_GET subject] (locals_set code)).bind fun (test, _) => after_code test code with
    | some (.IF (._RESULT result) _ _ :: _) => result
    | _ => none
  | [] => none
/-- A match of sieves read with its code, its subject in its local. -/
def reads_sifted (m : Module) (size : Nat) (self : Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (labels : List Label) (subject : localidx) (of : Ty) (slots : Slots) (sieves : List Sieve) (results : List Form) (code : List instr) : Option (Ty × List instr) :=
  let full := complete m.cases (Sieve.allApart sieves) of
  let sieving : Sieving := { m.toSieving with called := m.toSieving.used_by code }
  match (match sieves, results with | [sieve], [form] => if full = true then reads_bound sieving size self last labels subject of slots sieve form code else none | _, _ => none) with
  | some read => some read
  | none =>
    let result := sifts_result sieving slots size of subject code sieves
    match reads_sifts sieving size self last subject of result slots full labels sieves results code with
    | some (types, rest) =>
      let type := if full = true then types.foldr Ty.joined .never else .nothing
      if (∀ one ∈ types, type.or_never one) ∧ (type = .never ∨ result.toList.length = type.size) then some (type, rest) else none
    | none => none

/-- The bits a number needs. -/
def bitsOf (n : Int) : Nat := if n = 0 then 0 else n.natAbs.log2 + 1
/-- A variable's type, given a value of this one: a bounded int where the variable is known to hold no larger. -/
def Module.sized (m : Module) (key : String) : Ty → Ty
  | .small bits => match m.bounds.lookup key with
    | some more => if bits ≤ more then .small more else .int
    | none => .int
  | type => type
theorem Module.sized_fits {m : Module} (type : Ty) : type.fits (m.sized key type) := by
  cases type <;> simp only [sized] <;> try (simp [Ty.fits]; done)
  split
  · split
    · assumption
    · trivial
  · trivial
/-- The type of a variable set to a value of this one: its own, where it has one the value fits. -/
def Module.settled (m : Module) (slots : Slots) (key : String) (one : Ty) : Ty := match slots.lookup (.own key) with
  | some (_, known) => if one.fits known then known else m.sized key one
  | none => m.sized key one
/-- Read as ints of any size. -/
def plain (read : Read) : Read := (read.1.map Ty.plain, read.2)

/-- Ints read with their code, of each the lower half. -/
def reads_narrow (self : Slots → List Form → List instr → Option Read) : Slots → List Form → List instr → Option (Slots × List instr)
  | slots, [], code => some (slots, code)
  | slots, form :: forms, code => match self slots [form] code with
    | some ([type], between, .CVTOP (.inn .I32) (.inn .I64) .WRAP :: rest) => if type.plain = .int then reads_narrow self between forms rest else none
    | _ => none

/-- Values read with their code, of each int the lower half. -/
def reads_halved (self : Slots → List Form → List instr → Option Read) : Slots → List Form → List instr → Option (List Ty × Slots × List instr)
  | slots, [], code => some ([], slots, code)
  | slots, form :: forms, code => match self slots [form] code with
    | some ([type], between, .CVTOP (.inn .I32) (.inn .I64) .WRAP :: rest) => if type.plain = .int then (reads_halved self between forms rest).map fun (types, read) => (.narrow :: types, read) else none
    | some ([type], between, rest) => (reads_halved self between forms rest).map fun (types, read) => (type :: types, read)
    | _ => none
/-- A word taken for an int, or an int for a word, with its code: what is tested is the given one or the result. -/
def reads_taken (size : Nat) (self : Slots → List Form → List instr → Option Read) (slots : Slots) (given : Bool) (form : Form) (code : List instr) : Option Read := match self slots [form] code with
  | some ([type], after, .LOCAL_SET a :: .LOCAL_GET a' :: .NOP :: .LOCAL_SET o :: rest) =>
    if type.plain = .int ∧ after.unused a ∧ after.unused o ∧ a.toNat < size ∧ o.toNat < size then match rest.drop (result_test o).length with
      | .IF _ [_, .CALL slow] _ :: _ => (after_code (taken_code a o (if given then a else o) slow) (.LOCAL_SET a :: .LOCAL_GET a' :: .NOP :: .LOCAL_SET o :: rest)).map fun rest => ([type], after, rest)
      | _ => none
    else none
  | _ => none
/-- What an operation without a meaning gives, and the instruction its code ends with. -/
def unmeant_ends : String → Option (Ty × (instr → Bool))
  | "array.new_default" => some (.text, (· matches .STRUCT_NEW _))
  | "array.set" => some (.nothing, (· matches .ARRAY_SET _))
  | "array.copy" => some (.nothing, (· matches .ARRAY_COPY _ _))
  | "ref.eq" => some (.truth, (· matches .REF_EQ))
  | "same_parts" => some (.truth, fun _ => true)
  | "f64.add" | "f64.sub" | "f64.mul" | "f64.div" | "f64.neg" | "f64.floor" | "f64.ceil" | "f64.convert_i64_s" | "f64.promote_f32" | "f64.reinterpret_i64" => some (.unsaid, fun _ => true)
  | "f64.eq" | "f64.ne" | "f64.lt" | "f64.gt" | "f64.ge" => some (.truth, fun _ => true)
  | "i64.reinterpret_f64" | "i64.trunc_f64_s" => some (.int, fun _ => true)
  | "args_sizes_get" | "args_get" | "environ_sizes_get" | "environ_get" | "path_open" | "fd_seek" | "fd_read" | "fd_close" | "fd_readdir" | "clock_time_get" | "random_get" => some (.small 32, (· matches .CVTOP _ _ _))
  | "function_name" => some (.text, (· matches .CALL_INDIRECT _ _))
  | _ => none
/-- The type an operation names, by the word its values say of themselves. -/
def Module.type_said (m : Module) : String → Ty
  | "int" | "i64" => .int
  | "i32" | "codepoint" => .narrow
  | "text" => .text
  | "bool" => .truth
  | word => match m.cases.lookup word with
    | some made => .enum made.enum
    | none => if (m.classes.lookup word).isSome then .record word else .unsaid
/-- What an operation that names types gives, and the code after its own. -/
def Module.naming_ends (m : Module) (operation : String) (words : List String) (code : List instr) : Option (Ty × List instr) := match operation, words, code with
  | "boxed_test", _, _ :: rest => some (.truth, rest)
  | "f64.const", _, _ => some (.never, [])
  | "held_value", word :: _, _ :: .STRUCT_GET none _ 0 :: rest | "held_value", word :: _, _ :: rest => some (m.type_said word, rest)
  | "cast", word :: _, code => some (m.type_said word, (code.dropWhile fun i => !(i matches .CALL _)).drop 1)
  | _, _, _ => none
theorem Module.naming_ends_is {m : Module} (h : m.naming_ends operation words code = some (type, rest)) : ∃ used, code = used ++ rest := by
  unfold Module.naming_ends at h
  split at h <;> cases h
  · exact ⟨[_], rfl⟩
  · exact ⟨code, by simp⟩
  · exact ⟨[_, _], rfl⟩
  · exact ⟨[_], rfl⟩
  · exact ⟨code.takeWhile (fun i => !(i matches .CALL _)) ++ (code.dropWhile fun i => !(i matches .CALL _)).take 1, by rw [List.append_assoc, List.take_append_drop, List.takeWhile_append_dropWhile]⟩
/-- The words of forms that are texts. -/
def texts_only : List Form → Option (List String)
  | [] => some []
  | .text word :: forms => (texts_only forms).map (word :: ·)
  | _ => none
theorem texts_only_is : ∀ {forms words}, texts_only forms = some words → forms = words.map .text
  | [], _, h => by cases h; rfl
  | .text word :: forms, _, h => by obtain ⟨_, more, rfl⟩ := Option.map_eq_some_iff.mp h; rw [texts_only_is more]; rfl
/-- How many operands an operation has before the types it names. -/
def operands_before (forms : List Form) : Nat := forms.length - (forms.reverse.takeWhile (· matches .text _)).length
/-- The code of such an operation: an int's own, or, of any other type, code nothing is said of. -/
def reads_named (m : Module) (self : Slots → List Form → List instr → Option Read) (slots : Slots) (operation : String) (forms : List Form) (code : List instr) : Option Read :=
  let operands := forms.take (operands_before forms)
  match texts_only (forms.drop (operands_before forms)), self slots operands code with
    | some words, some (types, after, rest) =>
      if words = [] then none else
      if ¬ (operation = "cast" ∨ words ≠ ["int"]) then match operation, operands, types, rest with
        | "boxed_test", [_], [held], .REF_TEST type :: rest => match m.boxes.lookup .int with
          | some box => if (held = .optional .int ∨ held = .any) ∧ type = ⟨.REF none (.typeuse (._IDX box)), rfl⟩ then some ([.truth], after, rest) else none
          | none => none
        | "held_value", [_], [held], .REF_CAST type :: .STRUCT_GET none place 0 :: rest => match m.boxes.lookup .int with
          | some box => if (held = .optional .int ∨ held = .any) ∧ type = ⟨.REF none (.typeuse (._IDX box)), rfl⟩ ∧ place = box then some ([.int], after, rest) else none
          | none => none
        | _, _, _, _ => none
      else (m.naming_ends operation words rest).map fun (type, rest) => ([type], after, rest)
    | _, _ => none
/-- The code after such an operation's. -/
def reads_unmeant (self : Slots → List Form → List instr → Option Read) (slots : Slots) (operation : String) (forms : List Form) (code : List instr) : Option Read :=
  match unmeant_ends operation, reads_halved self slots forms code with
  | some (type, last), some (_, after, rest) => some ([type], after, (rest.dropWhile fun i => !last i).drop 1)
  | _, _ => none

/-- The code after what puts on the stack what stands before an instance's fields. -/
def Class.started (made : Class) : List instr → Option (List instr)
  | .CONST (.I32 tag) :: code => if made.tagged then if tag = made.tag then some code else none else some (.CONST (.I32 tag) :: code)
  | code => if made.tagged then none else some code
theorem started_is {made : Class} (h : made.started code = some rest) : code = made.start ++ rest := by
  unfold Class.started at h; unfold Class.start
  split at h
  · split at h
    · next is => split at h <;> cases h; next same => simp [is, same]
    · next no => cases h; simp [no]
  · split at h <;> cases h; next no => simp [no]

/-- What is given to a function, read, and then the call of one of these functions; or the call in place of the function around it. -/
def calling (gives : Ty) (last : Bool) (labels : List Label) (signatures : List Signature) : Option Read → Option Read
  | some (types, after, .CALL place :: rest) => (signatures.find? fun signature => Ty.all_fit types signature.takes ∧ place = signature.place).map fun signature => ([signature.gives], after, rest)
  | some (types, after, .RETURN_CALL place :: rest) => match signatures.find? fun signature => Ty.all_fit types signature.takes ∧ place = signature.place with
    | some signature => if last = true ∧ signature.gives.fits gives ∧ catchers labels = [] then some ([.never], after, rest) else none
    | none => none
  | _ => none
theorem calling_is {given : Option Read} (h : calling gives last labels signatures given = some (types, after, rest)) : ∃ found signature tail, given = some (found, after, tail) ∧ signature ∈ signatures ∧ Ty.all_fit found signature.takes ∧
    ((types = [signature.gives] ∧ tail = .CALL signature.place :: rest) ∨ (last = true ∧ signature.gives.fits gives ∧ .tried ∉ labels ∧ types = [.never] ∧ tail = .RETURN_CALL signature.place :: rest)) := by
  unfold calling at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨signature, found, is⟩ := h
    cases is
    have is := List.find?_some found
    simp only [decide_eq_true_eq] at is
    obtain ⟨fits, rfl⟩ := is
    exact ⟨_, signature, _, rfl, List.mem_of_find?_eq_some found, fits, .inl ⟨rfl, rfl⟩⟩
  · split at h <;> try cases h
    next signature found =>
    split at h <;> cases h
    next hands =>
    have is := List.find?_some found
    simp only [decide_eq_true_eq] at is
    obtain ⟨fits, rfl⟩ := is
    exact ⟨_, signature, _, rfl, List.mem_of_find?_eq_some found, fits, .inr ⟨hands.1, hands.2.1, catchers_none hands.2.2, rfl, rfl⟩⟩
  · cases h

/-- A constant, read from its global. -/
def prebuilt_read (m : Module) (slots : Slots) (form : Form) (x : globalidx) (rest : List instr) : Option Read := do
  let one ← prebuilt form
  let type ← one.type m.cases m.closures
  if (one, x) ∈ m.built then some ([type], slots, rest) else none
theorem prebuilt_compiled (h : prebuilt_read m slots form x code = some (types, after, rest)) : ∃ used, .GLOBAL_GET x :: code = used ++ rest ∧ Compiled m size gives last labels slots [form] types used after := by
  simp only [prebuilt_read, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨one, is, type, typed, h⟩ := h
  split at h <;> cases h
  next fixed => exact ⟨[_], rfl, .built is typed fixed⟩
/-- A function's place in the table, the function read without it, and the struct of both. -/
def tabled (m : Module) (read : List instr → Option Read) : List instr → Option Read
  | .GLOBAL_GET start :: .CONST (.I32 n) :: .BINOP (.inn .I32) (.int .ADD) :: code => match read code with
    | some ([.inner key], after, .STRUCT_NEW struct :: rest) => match m.closures.lookup key with
      | some made => match m.bases.findSome? fun (x, far) => if x = start then (made.slots.find? fun slot => far ≤ slot.1 && n = UInt32.ofNat (slot.1 - far)).map ((far, ·)) else none with
        | some (_, _, kind) => if m.closing = some struct then some ([.function kind], after, rest) else none
        | none => none
      | none => none
    | _ => none
  | _ => none
theorem tabled_is {read : List instr → Option Read} (h : tabled m read code = some (types, after, rest)) : ∃ start far slot kind key made inside place, (start, far) ∈ m.bases ∧ m.closing = some place ∧ m.closures.lookup key = some made ∧ (far + slot, kind) ∈ made.slots ∧
    code = table_place start slot ++ inside ∧ read inside = some ([.inner key], after, .STRUCT_NEW place :: rest) ∧ types = [.function kind] := by
  unfold tabled at h
  split at h <;> try cases h
  split at h <;> try cases h
  next struct _ inner =>
  split at h <;> try cases h
  next known =>
  split at h <;> try cases h
  next far slot kind placed =>
  by_cases closing : m.closing = some struct
  · rw [if_pos closing] at h; cases h
    obtain ⟨⟨begins, back⟩, based, placed⟩ := List.exists_of_findSome?_eq_some placed
    dsimp only at placed
    split at placed <;> try cases placed
    next at_start =>
    obtain ⟨_, found, is⟩ := Option.map_eq_some_iff.mp placed
    cases is
    have fits := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    obtain ⟨before, rfl⟩ := fits
    exact ⟨begins, far, slot - far, kind, _, _, _, _, based, closing, known, by rw [Nat.add_sub_cancel' before]; exact List.mem_of_find?_eq_some found, by rw [← at_start]; rfl, inner, rfl⟩
  · rw [if_neg closing] at h; cases h
/-- Forms read one after the other, each for the type that is wanted of it where it stands: a list written there is one of that type. -/
def aimed (wanting : List Ty → Bool → List Label → Slots → List Form → List instr → Option Read) : List Ty → Bool → List Label → Slots → List Form → List instr → Option Read
  | types, _, labels, slots, form :: next :: forms, code => match wanting (types.take 1) false labels slots [form] code with
    | some ([type], between, code) => match aimed wanting (types.drop 1) false labels between (next :: forms) code with
      | some (types, after, code) => some (type :: types, after, code)
      | none => none
    | _ => none
  | types, last, labels, slots, forms, code => wanting types last labels slots forms code

/-- The type of what is put into a field of what is read. -/
def Module.put_in (m : Module) (field : String) : Option Read → List Ty
  | some ([.record word], _, _) => ((m.classes.lookup word).bind fun made => (made.fields.idxOf? field).bind (made.parts[·]?)).toList
  | _ => []

/-- A match of sieves whose subject is read: its local is set and the arms follow. -/
def reads_sifting (m : Module) (size : Nat) (self : Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (labels : List Label) (sieves : List Sieve) (results : List Form) : Option Read → Option Read
  | some ([of], between, .LOCAL_SET place :: code) => if of ≠ .nothing ∧ between.unused place ∧ place.toNat < size then
      (reads_sifted m size self last labels place of between sieves results code).map fun (type, rest) => ([type], between, rest) else none
  | _ => none

/-- What the functions of one name take: the copies of one function take the same. -/
def takenBy (signatures : List Signature) : List Ty := (signatures.head?.map (·.takes)).getD []
/-- A call: a constant's value in its place, a word's meaning in its place, or the function called. -/
def reads_call (m : Module) (gives : Ty) (own self : Bool → List Label → Slots → List Form → List instr → Option Read) (wanting : List Ty → Bool → List Label → Slots → List Form → List instr → Option Read) (last : Bool) (labels : List Label) (slots : Slots) (key : String) (forms : List Form) (code : List instr) : Option Read :=
  match m.constant key, forms, (m.operator key forms).bind fun form => own last labels slots [form] code with
  | some form, [], _ => match own false labels slots [form] code with
    | some ([type], after, rest) => if after = slots then some ([type], slots, rest) else none
    | _ => calling gives last labels (m.functions key) (self false labels slots [] code)
  | _, _, some ([type], after, rest) => some ([type], after, rest)
  | _, forms, _ => calling gives last labels (m.functions key) (aimed wanting (takenBy (m.functions key)) false labels slots forms code)

/-- What is left after half a word that holds this number. -/
def half_read (n : Int) : List instr → Option (List instr)
  | .CONST (.I32 half) :: rest => if (UInt64.ofInt n).toBitVec.toInt = n ∧ Small n ∧ half = (UInt64.ofInt n).toUInt32 then some rest else none
  | _ => none
theorem half_read_compiled {m : Module} (h : half_read n code = some rest) : ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.number n] [.narrow] used slots := by
  unfold half_read at h
  split at h <;> try cases h
  split at h <;> cases h
  next is => exact ⟨[_], rfl, is.2.2 ▸ .half_number is.1 is.2.1⟩
/-- What is left after the code that asks for one tag after the other, where that gives each case the text its match gives. -/
def telling (m : Module) (gives : Ty) (slots : Slots) : Form → List instr → Option (List instr)
  | .fits (.name key) patterns results, code => match slots.lookup (.own key) with
    | some (place, .enum enum) => let (blocks, left) := tag_blocks place m.root code
      if (!blocks.isEmpty && decide (Ty.text.fits gives) && m.cases.all fun (word, made) => made.enum != enum || match told_of word made.parts.length patterns results, blocks.find? (·.1 == made.tag) with
        | some t, some block => (letters { m.toSieving with called := used_in block.2 } t).any fun code => all_alike (code ++ [.RETURN]) block.2
        | _, _ => false) = true then some left else none
    | _ => none
  | _, _ => none
theorem telling_compiled {m : Module} {value : Form} (h : telling m gives slots value code = some rest) :
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.give value] [.never] used slots := by
  unfold telling at h
  split at h <;> try cases h
  split at h <;> try cases h
  next known =>
  dsimp only at h
  split at h <;> cases h
  next right =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at right
  refine ⟨_, tag_blocks_is _ _ _, .by_tag known (fun word made there of => ?_) right.1.2⟩
  have right := List.all_eq_true.mp right.2 _ (lookup_mem there)
  simp only [of, bne_self_eq_false, Bool.false_or] at right
  split at right <;> try cases right
  next t block told found =>
  obtain ⟨made_, is, same⟩ := (Option.any_eq_true ..).mp right
  exact ⟨t, block, _, made_, told, found, is, (all_alike_is same).symm⟩

/-- One form read with its code, the forms in it by `self`, by `own` where the size of an int counts, by `wanting` where types are wanted of them; none where the code is another. -/
def reads_one (m : Module) (wants : List Ty) (size : Nat) (gives : Ty) (own self : Bool → List Label → Slots → List Form → List instr → Option Read) (wanting : List Ty → Bool → List Label → Slots → List Form → List instr → Option Read)
    (last : Bool) (labels : List Label) (slots : Slots) (forms : List Form) (code : List instr) : Option Read :=
    match forms, code with
    | [], code => some ([], slots, code)
    | form :: next :: forms, code =>
      match own false labels slots [form] code with
      | some ([type], between, code) => match own false labels between (next :: forms) code with
        | some (types, after, code) => some (type :: types, after, code)
        | none => none
      | _ => none
    | [.number n], .CONST (.I64 word) :: rest => if word.toBitVec.toInt = n ∧ Small n ∧ n.natAbs < 2 ^ bitsOf n then some ([.small (bitsOf n)], slots, rest) else none
    | [.number n], code => if n ∈ m.large then match self false labels slots [.text (toString n.toNat)] code with
        | some ([.text], after, .CALL x :: rest) => if x ∈ m.digits ∧ n = n.toNat then some ([.int], after, rest) else none
        | _ => none
      else (half_read n code).map fun rest => ([.narrow], slots, rest)
    | [.text t], .GLOBAL_GET x :: rest => if (t, x) ∈ m.texts then some ([.text], slots, rest) else none
    | [.text t], .CONST (.I32 0) :: .CONST (.I32 n) :: .ARRAY_NEW_DATA items x :: .CONST (.I32 0) :: .CONST (.I32 n') :: .CONST (.I32 0) :: .STRUCT_NEW place :: rest => match m.spelling with
      | some made => if (t, x) ∈ m.literals ∧ n.toNat = t.toUTF8.size ∧ n' = n ∧ items = made.items ∧ place = made.place then some ([.text], slots, rest) else none
      | none => none
    | [.shared key], .GLOBAL_GET x :: rest => match m.shared.lookup key with
      | some sharing => if x = sharing.held then some ([sharing.type], slots, rest) else none
      | none => none
    | [.share key value], code => match m.shared.lookup key, self false labels slots [value] code with
      | some sharing, some ([type], after, .GLOBAL_SET put :: .GLOBAL_GET again :: rest) =>
        if type.fits sharing.type ∧ put = sharing.held ∧ again = sharing.held ∧ sharing.filled = none ∧ sharing.type ≠ .nothing then some ([sharing.type], after, rest) else none
      | _, _ => none
    | [.kept key value], .GLOBAL_GET filled :: .IF (._RESULT result) [.GLOBAL_GET held] inside :: rest => match m.shared.lookup key, self false (.arm :: labels) slots [value] inside with
      | some sharing, some ([type], _, [.GLOBAL_SET put, .CONST (.I32 1), .GLOBAL_SET full, .GLOBAL_GET again]) =>
        if type.fits sharing.type ∧ held = sharing.held ∧ put = sharing.held ∧ again = sharing.held ∧ full = filled ∧ sharing.filled = some filled ∧ sharing.type ≠ .nothing ∧ result.toList.length = 1 then some ([sharing.type], slots, rest) else none
      | _, _ => none
    | [.case word forms], .GLOBAL_GET x :: rest => prebuilt_read m slots (.case word forms) x rest
    | [.case word forms], .CONST (.I32 tag) :: code => match m.cases.lookup word, self false labels slots forms code with
      | some made, some (types, after, .STRUCT_NEW place :: rest) =>
        if tag = made.tag ∧ Ty.all_fit types made.parts ∧ place = made.place ∧ ∀ type ∈ made.parts, type ≠ .nothing then some ([.enum made.enum], after, rest) else none
      | _, _ => none
    | [.record word fields forms], code => match m.classes.lookup word with
      | some made => match made.started code with
        | some code => match aimed wanting made.parts false labels slots forms code with
          | some (types, after, .STRUCT_NEW place :: rest) =>
            if fields = made.fields ∧ made.fields.Nodup ∧ made.fields.length = made.parts.length ∧ Ty.all_fit types made.parts ∧ place = made.place ∧ ∀ type ∈ made.parts, type ≠ .nothing then
              some ([.record word], after, rest) else none
          | _ => none
        | none => none
      | none => none
    | [.get subject field], code => match self false labels slots [subject] code with
      | some ([.record word], after, .STRUCT_GET none place at_ :: rest) => match m.classes.lookup word with
        | some made => match made.fields.idxOf? field with
          | some i => match made.fields[i]?, made.parts[i]? with
            | some name, some type => if name = field ∧ place = made.place ∧ at_ = UInt32.ofNat (i + made.front.length) then some ([type], after, rest) else none
            | _, _ => none
          | none => none
        | none => none
      | _ => none
    | [.put subject field value], code => match aimed wanting (.nothing :: m.put_in field (self false labels slots [subject] code)) false labels slots [subject, value] code with
      | some ([.record word, given], after, .STRUCT_SET place at_ :: rest) => match m.classes.lookup word with
        | some made => match made.fields.idxOf? field with
          | some i => match made.fields[i]?, made.parts[i]? with
            | some name, some type => if name = field ∧ made.fields.Nodup ∧ given.fits type ∧ type ≠ .nothing ∧ place = made.place ∧ at_ = UInt32.ofNat (i + made.front.length) then some ([.nothing], after, rest) else none
            | _, _ => none
          | none => none
        | none => none
      | _ => none
    | [.truth yes], .CONST (.I32 word) :: rest => if word = boolToU32 yes then some ([.truth], slots, rest) else none
    | [.nothing], .REF_NULL named :: rest => match m.missing wants named with
      | some item => some ([.optional item], slots, rest)
      | none => some ([.nothing], slots, .REF_NULL named :: rest)
    | [.nothing], code => some ([.nothing], slots, code)
    | [.prim "box" [form]], code => match self false labels slots [form] code with
      | some ([item], after, .STRUCT_NEW box :: rest) => if m.boxes.lookup item = some box ∧ (item = .int ∨ item = .truth) then some ([.optional item], after, rest) else none
      | _ => none
    | [.prim "ref.is_null" [form]], code => match self false labels slots [form] code with
      | some ([.optional _], after, .REF_IS_NULL :: rest) | some ([.any], after, .REF_IS_NULL :: rest) => some ([.truth], after, rest)
      | some ([type], after, .REF_IS_NULL :: rest) => if type.refers then some ([.truth], after, rest) else none
      | _ => none
    | [.prim "optional_value" [form]], code => match own false labels slots [form] code with
      | some ([.optional item], after, .REF_AS_NON_NULL :: .STRUCT_GET none box 0 :: rest) => if m.boxes.lookup item = some box ∧ (item = .int ∨ item = .truth) then some ([item], after, rest)
        else if item.refers then some ([item], after, .STRUCT_GET none box 0 :: rest) else none
      | some ([.optional item], after, .REF_AS_NON_NULL :: rest) => if item.refers then some ([item], after, rest) else none
      | some ([.optional _], _, _) => none
      | some ([type], after, rest) => if type ≠ .nothing ∧ type.sure = true then some ([type], after, rest) else none
      | _ => none
    | [.name key], .GLOBAL_GET start :: code => tabled m (self false labels slots [.name key]) (.GLOBAL_GET start :: code)
    | [.name key], .LOCAL_GET x :: rest => match slots.lookup (.own key) with
      | some (place, type) => if x = place then some ([type], slots, rest) else none
      | none => none
    | [.set key value], code => match own false labels slots [value] code with
      | some ([one], after, .LOCAL_TEE place :: rest) =>
        let type := m.settled after key one
        if one.fits type ∧ type ≠ .nothing ∧ after.free place key ∧ place.toNat < size ∧ (after.lookup (.own key) = none ∨ after.lookup (.own key) = some (place, type)) then
          some ([type], (key, place, type) :: after, rest) else none
      | _ => none
    | [.block [form]], code => match self last labels slots [form] code with
      | some ([type], after, rest) => some ([type], after, rest)
      | _ => none
    | [.block (form :: next :: forms)], code => match self false labels slots [form] code with
      | some ([type], between, code) => match after_code (dropped type) code with
        | some code => match self last labels between [.block (next :: forms)] code with
          | some ([final], after, rest) => some ([final], after, rest)
          | _ => none
        | none => none
      | _ => none
    | [.choose condition yes no], code => match self false labels slots [condition] code with
      | some ([.truth], between, .IF (._RESULT result) one other :: rest) =>
        match chosen (fun last => self last (.arm :: labels) between [yes] one) last, chosen (fun last => self last (.arm :: labels) between [no] other) last with
        | some yes_type, some no_type =>
          let type := yes_type.joined no_type
          if type.or_never yes_type ∧ type.or_never no_type ∧ (type = .never ∨ result.toList.length = type.size) then some ([type], between, rest) else none
        | _, _ => none
      | _ => none
    | [.tried body key handler], code => (reads_tried m size self last labels slots body key handler code).map fun (type, rest) => ([type], slots, rest)
    | [.fits subject patterns results], code => match self false labels slots [subject] code with
      | some ([.enum enum], between, .STRUCT_GET none _ 0 :: .CONST (.I32 first) :: rest) =>
        if numbers_all m.cases enum first patterns results = true then (after_code [.BINOP (.inn .I32) (.int .SUB), widen] rest).map fun rest => ([.small 32], between, rest) else none
      | read => reads_sifting m size self last labels (patterns.map .whole) results read
    | [.sifts subject sieves results], code => reads_sifting m size self last labels sieves results (self false labels slots [subject] code)
    | [.loop condition body], .BLOCK (._RESULT none) [.LOOP (._RESULT none) inside] :: rest => match self false (.arm :: .arm :: labels) slots [condition] inside with
      | some ([.truth], between, .TESTOP (.inn .I32) .EQZ :: .BR_IF out :: inside) =>
        /- a loop its body never leaves is read as such, and the code after it is never reached -/
        let read := reads_round (fun isOpen => self false (.round slots :: .exit slots isOpen :: labels) between [body] inside) out (always condition)
        match if always condition then (read false).orElse fun _ => read true else read true with
        | some type => some ([type], slots, rest)
        | none => none
      | _ => none
    | [.count key limit body], code => match own false labels slots [limit] code with
      | some ([one], between, .LOCAL_SET limit_place :: .CONST (.I64 zero) :: .LOCAL_TEE place :: .DROP :: .BLOCK (._RESULT none) [.LOOP (._RESULT none) inside] :: rest) =>
        let whole := m.sized key one
        let known := counting between key limit_place place whole
        if zero = 0 ∧ whole.has 0 ∧ between.takes (limitOf key) limit_place size whole ∧ Slots.takes ((limitOf key, limit_place, whole) :: between) key place size whole ∧
            body.writes key = false ∧ body.writes (limitOf key) = false then
          match after_code (count_done limit_place place ++ (.BR_IF 1 :: count_up place)) inside with
          | some round => match reads_round (fun isOpen => self false (.round known :: .exit known isOpen :: labels) known [body] round) 1 false true with
            | some _ => some ([.nothing], between, rest)
            | none => none
          | none => none
        else none
      | _ => none
    | [.leave], .BR label :: rest => match first Label.exits labels with
      | some (place, known, true) => if known.inside slots ∧ label.toNat = place then some ([.never], slots, rest) else none
      | _ => none
    | [.again], .BR label :: rest => match first Label.rounds labels with
      | some (place, known) => if known.inside slots ∧ label.toNat = place then some ([.never], slots, rest) else none
      | none => none
    | [.give value], code => match telling m gives slots value code with
      | some rest => some ([.never], slots, rest)
      | none => match self true labels slots [value] code with
      | some ([.never], after, rest) => some ([.never], after, rest)
      | some ([type], after, .RETURN :: rest) => if gives.or_never type then some ([.never], after, rest) else none
      | _ => none
    | [.prim "i64.eq" forms], code => match self false labels slots forms code with
      | some ([.int, .int], after, .RELOP (.inn .I64) (.int .EQ) :: rest) => some ([.truth], after, rest)
      | _ => none
    | [.prim "i64.ne" forms], code => match self false labels slots forms code with
      | some ([.int, .int], after, .RELOP (.inn .I64) (.int .NE) :: rest) => some ([.truth], after, rest)
      | _ => none
    | [.prim "same_object" forms], code => match self false labels slots forms code with
      | some ([.enum _, .enum _], after, .REF_EQ :: rest) => some ([.truth], after, rest)
      | some ([one, other], after, .REF_EQ :: rest) => if one.object = true ∧ other.object = true then some ([.truth], after, rest) else none
      | _ => none
    | [.prim "raise_text" forms], code => match self false labels slots forms code with
      | some ([.text], after, .CALL place :: rest) => if place ∈ m.raise then some ([.never], after, rest) else none
      | _ => none
    | [.prim "text.equal" forms], code => match self false labels slots forms code with
      | some ([.text, .text], after, .CALL place :: rest) => if place ∈ m.equal then some ([.truth], after, rest) else none
      | _ => none
    | [.prim "text.join" forms], code => match self false labels slots forms code with
      | some ([.text, .text], after, .CALL place :: rest) => if place ∈ m.join then some ([.text], after, rest) else none
      | _ => none
    | [.prim "int.text" forms], code => match self false labels slots forms code with
      | some ([type], after, .CALL place :: rest) => if type.plain = .int ∧ place ∈ m.tells then some ([.text], after, rest) else none
      | some ([type], after, .RETURN_CALL place :: rest) => if type.plain = .int ∧ place ∈ m.tells ∧ last = true ∧ Ty.text.fits gives ∧ catchers labels = [] then some ([.never], after, rest) else none
      | _ => none
    | [.prim "array.len" [subject]], code => match self false labels slots [subject] code, m.spelling with
      | some ([.text], after, .STRUCT_GET none place 2 :: .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U) :: rest), some made => if place = made.place then some ([.small 32], after, rest) else none
      | _, _ => none
    | [.prim "array.get_u" forms], code => match self false labels slots forms code, m.spelling with
      | some ([.text, held], after, a :: .LOCAL_SET i :: .LOCAL_SET t :: rest), some made =>
        if held.plain = .int ∧ after.unused t ∧ after.unused i ∧ (t.toNat < size ∧ i.toNat < size) ∧ t ≠ i then
          (after_code (letter_code made t i) (a :: .LOCAL_SET i :: .LOCAL_SET t :: rest)).map fun rest => ([.small 8], after, rest)
        else none
      | _, _ => none
    | [.prim "text.view" forms], code => match reads_halved (self false labels) slots forms code, m.spelling with
      | some ([.text, .narrow, .narrow], after, .LOCAL_SET j :: .LOCAL_SET i :: .LOCAL_SET t :: rest), some made =>
        if after.unused t ∧ after.unused i ∧ after.unused j ∧ (t.toNat < size ∧ i.toNat < size ∧ j.toNat < size) ∧ t ≠ i ∧ t ≠ j ∧ i ≠ j then
          (after_code (view_code made t i j) (.LOCAL_SET j :: .LOCAL_SET i :: .LOCAL_SET t :: rest)).map fun rest => ([.text], after, rest)
        else none
      | _, _ => none
    | [.prim "int.small" [form]], code => match self false labels slots [form] code with
      | some ([type], after, .LOCAL_SET o :: rest) => if type.plain = .int ∧ after.unused o ∧ o.toNat < size then (after_code (result_test o ++ [.TESTOP (.inn .I32) .EQZ]) rest).map fun rest => ([.truth], after, rest) else none
      | _ => none
    | [.prim "int.reinterpret_i64" [form]], code | [.prim "i64.reinterpret_int" [form]], code => match self false labels slots [form] code with
      | some ([type], after, .NOP :: rest) => if type.plain = .int then some ([.int], after, rest) else none
      | _ => none
    | [.prim "int.of_i64" [form]], code => reads_taken size (own false labels) slots false form code
    | [.prim "i64.of_int" [form]], code => reads_taken size (own false labels) slots true form code
    | [.prim "foreign" (.text _ :: .text _ :: forms)], code => (reads_halved (self false labels) slots forms code).map fun (_, after, rest) => ([.narrow], after, (rest.dropWhile fun i => !(i matches .CALL _)).drop 1)
    | [.prim "i32.wrap_i64" [form]], code => match self false labels slots [form] code with
      | some ([type], after, .CVTOP (.inn .I32) (.inn .I64) .WRAP :: rest) => if type.plain = .int then some ([.narrow], after, rest) else none
      | _ => none
    | [.prim "i64.extend_i32_u" [form]], code => match self false labels slots [form] code with
      | some ([.narrow], after, .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U) :: rest) => some ([.small 32], after, rest)
      | _ => none
    | [.prim "i64.extend_i32_s" [form]], code => match self false labels slots [form] code with
      | some ([.narrow], after, .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .S) :: rest) => some ([.small 32], after, rest)
      | _ => none
    | [.prim "list_count" [subject]], code => match self false labels slots [subject] code with
      | some ([type], after, .STRUCT_GET none _ 0 :: .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U) :: rest) => if type.lists then some ([.small 32], after, rest) else none
      | _ => none
    | [.listed forms], .CONST (.I32 n) :: code => match self false labels slots forms code with
      | some (types, after, .ARRAY_NEW_FIXED x n' :: .CONST (.I32 0) :: .CONST (.I32 0) :: .STRUCT_NEW place :: rest) => match m.listing wants place types with
        | some item => match m.lists.lookup item with
          | some made => if item ≠ .nothing ∧ n.toNat = forms.length ∧ Ty.all_fit types (List.replicate forms.length item) ∧ x = made.items ∧ n' = n ∧ place = made.place then some ([.list item], after, rest) else none
          | none => none
        | none => none
      | _ => none
    | [.function key names], .GLOBAL_GET start :: code => prebuilt_read m slots (.function key names) start code <|> tabled m (self false labels slots [.function key names]) (.GLOBAL_GET start :: code)
    | [.function key names], code => match m.closures.lookup key with
      | some made => match code, made.kept with
        | .REF_NULL _ :: rest, none => if names = [] then some ([.inner key], slots, rest) else none
        | .STRUCT_NEW place :: rest, none => if names = [] ∧ m.hollow place = true then some ([.inner key], slots, rest) else none
        | code, some inner => match gathered slots made.captured with
          | some taken => if names = made.captured.map (·.1) then (after_code (taken ++ [.STRUCT_NEW inner]) code).map fun rest => ([.inner key], slots, rest) else none
          | none => none
        | _, _ => none
      | none => none
    | [.apply function arguments], code => match self false labels slots [function] code with
      | some ([.function word], between, .LOCAL_SET place :: .LOCAL_GET again :: .STRUCT_GET none struct 1 :: code) => match m.kinds.lookup word, m.closing with
        | some kind, some closing =>
          if again = place ∧ struct = closing ∧ between.unused place ∧ place.toNat < size ∧ between.lookup (.asked between.length) = none then
            match self false (catchers labels) ((.asked between.length, place, .function word) :: between) arguments code with
            | some (types, _, .LOCAL_GET last :: .STRUCT_GET none struct' 0 :: .CALL_INDIRECT table type :: rest) =>
              if Ty.all_fit types kind.takes ∧ last = place ∧ struct' = closing ∧ table = 0 ∧ type = .ofIdx kind.place then some ([kind.gives], between, rest) else none
            | _ => none
          else none
        | _, _ => none
      | some ([.inner key], _, _) => calling gives last labels (m.signed (.keeping key)) (aimed wanting (takenBy (m.signed (.keeping key))) false labels slots (function :: arguments) code)
      | _ => none
    | [.prim operation forms], code => if operation ∈ Language.Forms.naming then reads_named m (own false labels) slots operation forms code else if operation ∈ Language.Forms.unmeant then reads_unmeant (own false labels) slots operation forms code else match m.crossing operation forms.length with
      | first :: others => match reads_narrow (own false labels) slots forms code with
        | some (after, rest) => (first :: others).findSome? fun (type, crossing) => (after_code crossing rest).map fun rest => ([type], after, rest)
        | none => none
      | [] => match own false labels slots forms code, rowOf operation with
      | some (types, after, .CALL place :: rest), none => match (if Ty.all_fit types (taking types) then (m.helpers operation (taking types)).find? (·.place = place) else none) with
        | some signature => some ([signature.gives], after, rest)
        | none => none
      | some (types, after, machine :: rest), none => match wordMachine operation with
        | some own => if types.map Ty.plain = [.int, .int] then (after_code [own] (machine :: rest)).map fun rest => ([.int], after, rest) else none
        | none => none
      | some (types, after, .LOCAL_SET r :: .LOCAL_SET l :: a :: b :: c :: .LOCAL_SET o :: rest), some row =>
        if types.map Ty.plain = [.int, .int] ∧ after.unused l ∧ after.unused r ∧ after.unused o ∧ (l.toNat < size ∧ r.toNat < size ∧ o.toNat < size) ∧ (l ≠ r ∧ l ≠ o ∧ r ≠ o) then
          match (m.slow row).findSome? fun slow => after_row row l r o slow (.LOCAL_SET r :: .LOCAL_SET l :: a :: b :: c :: .LOCAL_SET o :: rest) with
          | some rest => some ([row.ty], after, rest)
          | none => none
        else none
      | some ([.small one, .small other], after, machine :: rest), some row => match row.bare one other with
        | some type => (after_code [row.machine] (machine :: rest)).map fun rest => ([type], after, rest)
        | none => none
      | _, _ => none
    | [.call key forms], code => reads_call m gives own self wanting last labels slots key forms code
    | _, _ => none

/-- Whether this is the number the other value is. -/
def numbers : Option Language.Forms.Value → Language.Forms.Value → Bool
  | some (.int a), .int b => a = b
  | some (.bare a), .bare b => a = b
  | some (.text a), .text b => a = b
  | _, _ => false
theorem numbers_is (h : numbers one other = true) : one = some other := by
  unfold numbers at h
  split at h <;> simp_all
/-- The constant this code computes once and keeps, its number that of these forms. -/
def keeping (m : Module) (fuel : Nat) (forms : List Form) (code : List instr) : Option (Keep × Form × Option valtype × List instr × List instr) := match forms, code with
  | [form], .GLOBAL_GET filled :: .IF (._RESULT result) [.GLOBAL_GET held] inside :: rest => match m.kept.find? (·.filled = filled) with
    | some keep => if keep.held = held ∧ keep.filled = filled ∧ result.toList.length = 1 ∧ numbers (numbered m false fuel [] form) keep.value then some (keep, form, result, inside, rest) else none
    | none => none
  | _, _ => none
theorem keeping_is {result : Option valtype} (h : keeping m fuel forms code = some (keep, form, result, inside, rest)) : forms = [form] ∧ keep ∈ m.kept ∧ result.toList.length = 1 ∧ numbered m false fuel [] form = some keep.value ∧
    code = [.GLOBAL_GET keep.filled, .IF (._RESULT result) [.GLOBAL_GET keep.held] inside] ++ rest := by
  unfold keeping at h
  split at h <;> try cases h
  split at h <;> try cases h
  next found =>
  split at h <;> cases h
  next is => obtain ⟨rfl, rfl, one, number⟩ := is; exact ⟨rfl, List.mem_of_find?_eq_some found, one, numbers_is number, rfl⟩

/-- How deep an operation without a meaning is looked for in a form and the functions it calls. -/
def silentDepth : Nat := 24
/-- Where nothing is said of a form its code is not looked at: all that is left here is taken for it. -/
def reads_silent (m : Module) (slots : Slots) : List Form → Option Read
  | [form] => if Language.Forms.silent m.defined silentDepth (fun key => (slots.lookup (.own key)).isSome) form then some ([.never], slots, []) else none
  | _ => none
theorem reads_silent_is (h : reads_silent m slots forms = some (types, after, rest)) : rest = [] ∧ Compiled m size gives last labels slots forms types code after := by
  unfold reads_silent at h
  split at h <;> try cases h
  split at h <;> cases h
  next quiet => exact ⟨rfl, .silent quiet⟩

/-- A form whose number is known before the program runs, by the number in its place. -/
def reads_folded (m : Module) (fuel : Nat) (slots : Slots) : List Form → List instr → Option Read
  | [form], .CONST (.I64 word) :: rest => match numbered m false fuel [] form with
    | some (.int n) => if word.toBitVec.toInt = n ∧ Small n ∧ n.natAbs < 2 ^ bitsOf n then some ([.small (bitsOf n)], slots, rest) else none
    | _ => none
  | _, _ => none
theorem reads_folded_is (h : reads_folded m fuel slots forms code = some (types, after, rest)) : ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots forms types used after := by
  unfold reads_folded at h
  split at h <;> try cases h
  split at h <;> try cases h
  next number =>
  split at h <;> cases h
  next is => exact ⟨[_], rfl, .folded number is.1 is.2.1 is.2.2⟩

/-- Whether a form seems to give no value: nothing is said of it, or of something it asks for first, or of both its ways. -/
def falls (m : Module) (slots : Slots) : Nat → Form → Bool
  | 0, _ => false
  | fuel + 1, form => (reads_silent m slots [form]).isSome || gives_none form || form.operands.any (falls m slots fuel) || match form with
    | .choose _ yes no => falls m slots fuel yes && falls m slots fuel no
    | _ => false
where gives_none : Form → Bool
  | .call key _ => ((m.functions key).head?.map (·.gives.empty)).getD false
  | _ => false
/-- The tag or count a form pushes before what it asks for, with the code after it. -/
def fronted : Form → List instr → Option u32 × List instr
  | .case .., .CONST (.I32 n) :: code | .record .., .CONST (.I32 n) :: code | .listed _, .CONST (.I32 n) :: code => (some n, code)
  | _, code => (none, code)
theorem fronted_is (form : Form) (code : List instr) : code = (fronted form code).1.toList.map (.CONST ∘ .I32) ++ (fronted form code).2 := by
  unfold fronted; split <;> rfl
/-- Whether one of these forms, each read with its code, never gives a value. -/
def reads_fallen (own : Slots → List Form → List instr → Option Read) : Slots → List Form → List instr → Bool
  | slots, form :: forms, code => match own slots [form] code with
    | some ([type], between, code) => type.empty || reads_fallen own between forms code
    | _ => false
  | _, [], _ => false
def reads_fell (m : Module) (own : Bool → List Label → Slots → List Form → List instr → Option Read) (labels : List Label) (slots : Slots) : List Form → List instr → Option Read
  | [form], code => if form.operands.any (falls m slots silentDepth) && reads_fallen (own false labels) slots form.operands (fronted form code).2 then some ([.never], slots, []) else none
  | _, _ => none
def reads_for (m : Module) (size : Nat) (gives : Ty) : Nat → List Ty → Bool → List Label → Slots → List Form → List instr → Option Read
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, wants, last, labels, slots, forms, code => match keeping m fuel forms code with
    | some (keep, form, _, inside, rest) => match (reads_for m size gives fuel wants false (.arm :: labels) slots [form] inside).map plain with
      | some ([type], _, [.GLOBAL_SET held, .CONST (.I32 1), .GLOBAL_SET filled, .GLOBAL_GET again]) => if type = kept_type keep.value ∧ held = keep.held ∧ filled = keep.filled ∧ again = keep.held then some ([type], slots, rest) else none
      | _ => none
    | none => match reads_one m wants size gives (reads_for m size gives fuel wants) (fun last labels slots forms code => (reads_for m size gives fuel wants last labels slots forms code).map plain)
        (fun wanted last labels slots forms code => (reads_for m size gives fuel (wanted ++ wants) last labels slots forms code).map plain) last labels slots forms code with
      | some read => some (past_end read)
      | none => (reads_folded m fuel slots forms code).orElse fun _ => (reads_silent m slots forms).orElse fun _ => reads_fell m (reads_for m size gives fuel wants) labels slots forms code
abbrev reads (m : Module) (wants : List Ty) (size : Nat) (gives : Ty) (fuel : Nat) : Bool → List Label → Slots → List Form → List instr → Option Read := reads_for m size gives fuel wants

/-- What this reads is compiled. -/
def Reads (m : Module) (size : Nat) (gives : Ty) (self : Bool → List Label → Slots → List Form → List instr → Option Read) : Prop :=
  ∀ {last labels slots forms code types after rest}, self last labels slots forms code = some (types, after, rest) →
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots forms types used after

theorem reads_fallen_is {own : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives own) : ∀ {forms : List Form} {slots : Slots} {code : List instr}, reads_fallen (own false labels) slots forms code = true →
    ∃ first others types used rest after, first ≠ [] ∧ forms = first ++ others ∧ code = used ++ rest ∧ types.any Ty.empty = true ∧ Compiled m size gives false labels slots first types used after
  | [], _, _, h => by simp [reads_fallen] at h
  | form :: forms, slots, code, h => by
    unfold reads_fallen at h
    split at h
    · next read =>
      rw [Bool.or_eq_true] at h
      rcases h with none | h
      · obtain ⟨used, same, compiled⟩ := ih read
        exact ⟨[form], forms, _, used, _, _, by simp, rfl, same, by simp [none], compiled⟩
      obtain ⟨used, rfl, compiled⟩ := ih read
      obtain ⟨first, others, types, used', rest, after, some_, rfl, rfl, never, more⟩ := reads_fallen_is ih h
      cases first with
      | nil => cases some_ rfl
      | cons one first => exact ⟨form :: one :: first, others, _, used ++ used', rest, after, by simp, rfl, by simp, by simp [never], .cons compiled more⟩
    · cases h
theorem reads_fell_is {own : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives own) (h : reads_fell m own labels slots forms code = some (types, after, rest)) :
    rest = [] ∧ Compiled m size gives last labels slots forms types code after := by
  unfold reads_fell at h
  split at h <;> try cases h
  split at h <;> cases h
  next is =>
  simp only [Bool.and_eq_true] at is
  obtain ⟨_, _, _, _, _, _, _, asks, same, never, compiled⟩ := reads_fallen_is ih is.2
  rw [fronted_is _ code, same]
  exact ⟨rfl, .fell _ compiled never asks⟩

theorem Reads.plain (h : Reads m size gives own) : Reads m size gives fun last labels slots forms code => (own last labels slots forms code).map Wasm.plain := by
  intro _ _ _ _ _ _ _ _ read
  simp only [Option.map_eq_some_iff] at read
  obtain ⟨⟨types, after, rest⟩, read, is⟩ := read
  cases is
  obtain ⟨used, same, compiled⟩ := h read
  exact ⟨used, same, .widened _ Ty.fits_plain compiled⟩

theorem sized (type : Ty) : ∃ result : Option valtype, result.toList.length = type.size := by
  cases type <;> first | exact ⟨none, rfl⟩ | exact ⟨some (.numtype (.inn .I32)), rfl⟩

/-- The one arm of a match is chosen without a choice, so it says nothing of what one leaves. -/
theorem Arms.lone {result : Option valtype} (h : Arms m size subject of result slots taken labels patterns arms code) (one : patterns.length = 1) (other : Option valtype) :
    Arms m size subject of other slots taken labels patterns arms code := by
  cases h with
  | last opens all same => exact .last opens all same
  | arm _ _ _ more => cases more <;> simp at one

theorem chosen_compiled {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (h : chosen (fun last => self last labels slots [form] code) last = some type) :
    ∃ after, Compiled m size gives last labels slots [form] [type] code after := by
  rcases chosen_is h with ⟨_, read⟩ | ⟨rfl, _, _, read⟩
  · obtain ⟨_, same, is⟩ := ih read; rw [List.append_nil] at same; subst same; exact ⟨_, is⟩
  · obtain ⟨_, same, is⟩ := ih read; subst same; exact ⟨_, .dropped is⟩

theorem reads_caught_is (h : reads_caught m size slots x code = some (place, held, rest)) : ∃ taking, code = taking ++ rest ∧ Caught m size slots x place held taking := by
  unfold reads_caught at h
  split at h
  · cases h; exact ⟨_, rfl, .any⟩
  · split at h <;> try cases h
    next spelled _ =>
    split at h <;> try cases h
    next is =>
    obtain ⟨_, kept, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact ⟨_, by rw [after_code_is kept]; rfl, .text spelled is.1 is.2⟩
  · cases h

theorem reads_tried_compiled {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (h : reads_tried m size self last labels slots body key handler code = some (type, rest)) :
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.tried body key handler] [type] used slots := by
  unfold reads_tried at h
  split at h <;> try cases h
  split at h <;> try cases h
  next kept =>
  split at h <;> try cases h
  next one other =>
  dsimp only at h
  generalize Ty.joined _ _ = type at h
  split at h <;> cases h
  next is =>
  obtain ⟨catching, takes, one_fits, other_fits, shape⟩ := is
  obtain ⟨_, rfl, taken⟩ := reads_caught_is kept
  obtain ⟨_, body_is⟩ := chosen_compiled ih one
  obtain ⟨_, handler_is⟩ := chosen_compiled ih other
  exact ⟨[_], rfl, .tried body_is catching taken takes handler_is one_fits other_fits shape⟩

theorem reads_arms_compiled {result : Option valtype} {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) :
    ∀ {patterns forms taken labels code types rest}, reads_arms m.toPlaces size self last subject of result slots taken labels patterns forms code = some (types, rest) →
      ∃ arms used, code = used ++ rest ∧ arms.map Arm.result = forms ∧ arms.map Arm.type = types ∧ Arms m.toPlaces size subject of result slots taken labels patterns arms used ∧
        ∀ arm ∈ arms, Compiled m size gives last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after := by
  intro patterns
  induction patterns with
  | nil => intro _ _ _ _ _ _ h; simp [reads_arms] at h
  | cons pattern patterns more =>
    intro forms taken labels code types rest h
    unfold reads_arms at h
    split at h
    · next is =>
      cases is
      split at h <;> try cases h
      next opens =>
      split at h <;> try cases h
      next all =>
      obtain ⟨binds, rfl, again⟩ := opened_splits _ opens
      split at h
      · next inner =>
        cases h
        obtain ⟨_, compiled⟩ := chosen_compiled ih inner
        exact ⟨[⟨_, _, _, _, _, _⟩], _, (List.append_nil _).symm, rfl, rfl, .last opens all rfl, by simpa using compiled⟩
      · split at h <;> cases h
        next inner =>
        obtain ⟨used, rfl, compiled⟩ := ih inner
        exact ⟨[⟨_, _, _, _, _, _⟩], binds ++ used, by simp, rfl, rfl, .last (again used) all rfl, by simpa using compiled⟩
    · next is =>
      cases is
      split at h <;> try cases h
      next test =>
      split at h <;> try cases h
      next head =>
      split at h <;> try cases h
      next opens =>
      split at h <;> try cases h
      next inner others =>
      split at h <;> cases h
      next same =>
      subst same
      obtain ⟨_, compiled⟩ := chosen_compiled ih inner
      obtain ⟨arms, used', same', rfl, rfl, stand, all⟩ := more others
      rw [List.append_nil] at same'; subst same'
      exact ⟨⟨_, _, _, _, _, _⟩ :: arms, _, by rw [after_code_is head, List.append_assoc]; rfl, rfl, rfl, .arm test opens rfl stand, by simpa using ⟨compiled, all⟩⟩
    · cases h

theorem reads_narrow_is {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) : ∀ {forms slots code after rest}, reads_narrow (self false labels) slots forms code = some (after, rest) →
    ∃ used, code = used ++ rest ∧ Compiled m size gives false labels slots forms (List.replicate forms.length .narrow) used after
  | [], _, _, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | form :: forms, _, _, _, _, h => by
    unfold reads_narrow at h
    split at h <;> try cases h
    next read =>
    split at h <;> try cases h
    next plain =>
    obtain ⟨first, rfl, first_is⟩ := ih read
    have first_is := first_is.widened Ty.plain Ty.fits_plain
    rw [List.map_cons, plain] at first_is
    cases forms with
    | nil =>
      simp only [reads_narrow, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨first ++ [narrow], by simp, .narrowed first_is⟩
    | cons next forms =>
      obtain ⟨used, rfl, compiled⟩ := reads_narrow_is ih h
      exact ⟨(first ++ [narrow]) ++ used, by simp, .cons (.narrowed first_is) compiled⟩
theorem reads_halved_is {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) : ∀ {forms slots code types after rest}, reads_halved (self false labels) slots forms code = some (types, after, rest) →
    ∃ used, code = used ++ rest ∧ Compiled m size gives false labels slots forms types used after
  | [], _, _, _, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | form :: forms, _, _, _, _, _, h => by
    have joined {slots type one between rest types after rest'} (first : Compiled m size gives false labels slots [form] [type] one between)
        (h : reads_halved (self false labels) between forms rest = some (types, after, rest')) : ∃ used, one ++ rest = used ++ rest' ∧ Compiled m size gives false labels slots (form :: forms) (type :: types) used after := by
      cases forms with
      | nil => cases h; exact ⟨one, rfl, first⟩
      | cons next forms =>
        obtain ⟨used, rfl, compiled⟩ := reads_halved_is ih h
        exact ⟨one ++ used, by simp, .cons first compiled⟩
    unfold reads_halved at h
    split at h <;> try cases h
    · next read =>
      split at h <;> try cases h
      next plain =>
      obtain ⟨⟨types, after', rest'⟩, more, same⟩ := Option.map_eq_some_iff.mp h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih read
      have first_is := first_is.widened Ty.plain Ty.fits_plain
      rw [List.map_cons, plain] at first_is
      simpa using joined (.narrowed first_is) more
    · next read =>
      obtain ⟨⟨types, after', rest'⟩, more, same⟩ := Option.map_eq_some_iff.mp h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih read
      exact joined first_is more
theorem reads_taken_is {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (known : ∀ a o : localidx, (operation, if given then a else o) ∈ [("int.of_i64", o), ("i64.of_int", a)])
    (h : reads_taken size (self false labels) slots given form code = some (types, after, rest)) : ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.prim operation [form]] types used after := by
  unfold reads_taken at h
  split at h <;> try cases h
  next inner =>
  split at h <;> try cases h
  next is =>
  split at h <;> try cases h
  obtain ⟨plain, a_unused, o_unused, inside⟩ := is
  rw [Option.map_eq_some_iff] at h
  obtain ⟨rest, tail, same⟩ := h
  cases same
  obtain ⟨first, rfl, first_is⟩ := ih inner
  rw [after_code_is tail]
  exact ⟨first ++ taken_code _ _ _ _, (List.append_assoc _ _ _).symm, .taken first_is plain (known _ _) a_unused o_unused inside⟩
theorem reads_unmeant_is {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (known : operation ∈ Language.Forms.unmeant)
    (h : reads_unmeant (self false labels) slots operation forms code = some (types, after, rest)) : ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.prim operation forms] types used after := by
  unfold reads_unmeant at h
  split at h <;> cases h
  next type ends _ rest' _ read =>
  obtain ⟨first, rfl, first_is⟩ := reads_halved_is ih read
  refine ⟨first ++ (rest'.takeWhile (fun i => !ends i) ++ (rest'.dropWhile fun i => !ends i).take 1), ?_, .unmeant first_is known⟩
  rw [List.append_assoc, List.append_assoc, List.take_append_drop, List.takeWhile_append_dropWhile]
theorem reads_named_is {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (known : operation ∈ Language.Forms.naming)
    (h : reads_named m (self false labels) slots operation forms code = some (types, after, rest)) : ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.prim operation forms] types used after := by
  unfold reads_named at h
  have apart := List.take_append_drop (operands_before forms) forms
  generalize forms.take (operands_before forms) = operands at h apart
  dsimp only at h
  generalize named : texts_only (forms.drop (operands_before forms)) = said at h
  generalize read : self false labels slots operands code = given at h
  rcases said with _ | words
  · cases h
  rcases given with _ | ⟨found, between, tail⟩
  · cases h
  dsimp only at h
  rw [texts_only_is named] at apart
  subst apart
  split at h <;> try cases h
  next some_word =>
  obtain ⟨first, rfl, first_is⟩ := ih read
  split at h
  · next ints =>
    obtain rfl : words = ["int"] := Decidable.not_not.mp fun other => ints (.inr other)
    split at h <;> try cases h
    · split at h <;> try cases h
      next box =>
      split at h <;> cases h
      next is => obtain ⟨held, rfl⟩ := is; exact ⟨first ++ [_], by simp, .whether_int first_is held box⟩
    · split at h <;> try cases h
      next box =>
      split at h <;> cases h
      next is => obtain ⟨held, rfl, rfl⟩ := is; exact ⟨first ++ [_, _], by simp, .held_int first_is held box⟩
  · next other =>
    obtain ⟨⟨type, rest'⟩, ends, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    obtain ⟨more, rfl⟩ := Module.naming_ends_is ends
    exact ⟨first ++ more, by simp, .named first_is known some_word (Decidable.not_not.mp other)⟩
set_option maxHeartbeats 1000000 in
theorem tabled_compiled (ih : Reads m size gives self) (h : tabled m (self false labels slots [form]) code = some (types, after, rest)) :
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [form] types used after := by
  obtain ⟨_, _, _, _, _, _, _, _, base, closing, known, placed, rfl, inner, rfl⟩ := tabled_is h
  obtain ⟨first, rfl, first_is⟩ := ih inner
  exact ⟨table_place _ _ ++ (first ++ [_]), by simp, .closure first_is known placed closing base⟩

theorem calling_compiled {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self)
    (h : calling gives last labels (m.functions key) (self false labels slots forms code) = some (types, after, rest)) :
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.call key forms] types used after := by
  obtain ⟨given, signature, tail, inner, member, fits, ⟨rfl, rfl⟩ | ⟨rfl, same, free, rfl, rfl⟩⟩ := calling_is h
  · obtain ⟨first, rfl, first_is⟩ := ih inner
    exact ⟨first ++ [_], by simp, .call (.fitted fits first_is) member⟩
  · obtain ⟨first, rfl, first_is⟩ := ih inner
    exact ⟨first ++ [_], by simp, .hand (.fitted fits first_is) member same free⟩

theorem aimed_reads {wanting : List Ty → Bool → List Label → Slots → List Form → List instr → Option Read} (each : ∀ types, Reads m size gives (wanting types)) : ∀ types, Reads m size gives (aimed wanting types) := by
  intro types last labels slots forms
  induction forms generalizing types last slots with
  | nil => intro _ _ _ _ h; unfold aimed at h; exact each _ h
  | cons form forms ih =>
    intro _ _ _ _ h
    unfold aimed at h
    split at h
    · next is =>
      cases is
      split at h <;> try cases h
      next one =>
      split at h <;> cases h
      next two =>
      obtain ⟨first, rfl, first_is⟩ := each _ one
      obtain ⟨next, rfl, next_is⟩ := ih _ two
      exact ⟨_, (List.append_assoc ..).symm, .cons first_is next_is⟩
    · exact each _ h

theorem reads_call_compiled {own self : Bool → List Label → Slots → List Form → List instr → Option Read} {wanting : List Ty → Bool → List Label → Slots → List Form → List instr → Option Read} (own_ih : Reads m size gives own) (ih : Reads m size gives self) (each : ∀ types, Reads m size gives (wanting types))
    (h : reads_call m gives own self wanting last labels slots key forms code = some (types, after, rest)) :
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots [.call key forms] types used after := by
  unfold reads_call at h
  split at h
  · next known =>
    split at h
    next inner =>
      split at h <;> cases h
      next same =>
      subst same
      obtain ⟨first, rfl, first_is⟩ := own_ih inner
      exact ⟨first, rfl, .constant known first_is⟩
    exact calling_compiled ih h
  · next found =>
    cases h
    obtain ⟨form, known, inner⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨first, rfl, first_is⟩ := own_ih inner
    exact ⟨first, rfl, .word known first_is⟩
  exact calling_compiled (aimed_reads each _) h

theorem reads_bound_compiled {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (h : reads_bound { m.toSieving with called } size self last labels subject of slots sieve form code = some (type, rest)) :
    ∃ names inside left used after, code = names ++ used ++ rest ∧ binds { m.toSieving with called } size sieve.apart of [subject] [.LOCAL_GET subject] slots (locals_set code) = some (names, inside, left) ∧ Compiled m size gives last labels inside [form] [type] used after := by
  unfold reads_bound at h
  split at h <;> try cases h
  next names_is =>
  split at h <;> try cases h
  next there =>
  have code_is := after_code_is there
  split at h
  · next inner =>
    cases h
    obtain ⟨_, compiled⟩ := chosen_compiled ih inner
    exact ⟨_, _, _, _, _, by rw [code_is, List.append_nil], names_is, compiled⟩
  · split at h <;> cases h
    next inner =>
    obtain ⟨used, rfl, compiled⟩ := ih inner
    exact ⟨_, _, _, _, _, by rw [code_is, List.append_assoc], names_is, compiled⟩

theorem reads_sifts_compiled {result : Option valtype} {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) {full : Bool} :
    ∀ {sieves forms labels code types rest}, reads_sifts { m.toSieving with called } size self last subject of result slots full labels sieves forms code = some (types, rest) →
      ∃ arms used, code = used ++ rest ∧ arms.map Arm.result = forms ∧ arms.map Arm.type = types ∧ Sifts { m.toSieving with called } size subject of result slots full labels sieves arms used ∧
        ∀ arm ∈ arms, Compiled m size gives last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after := by
  intro sieves
  induction sieves with
  | nil =>
    intro forms labels code types rest h
    cases forms with
    | cons => simp [reads_sifts] at h
    | nil =>
      unfold reads_sifts at h
      split at h
      · next yes =>
        split at h <;> cases h
        exact ⟨[], [_], rfl, rfl, rfl, .over yes, nofun⟩
      · next no =>
        split at h <;> cases h
        next none => exact ⟨[], [], rfl, rfl, rfl, .nothing (by simpa using no) none, nofun⟩
  | cons sieve sieves more =>
    intro forms labels code types rest h
    cases forms with
    | nil => simp [reads_sifts] at h
    | cons form forms =>
    unfold reads_sifts at h
    split at h
    · next bound =>
      cases h
      split at bound <;> try cases bound
      next alone =>
      obtain ⟨yes, rfl, rfl⟩ := alone
      obtain ⟨names, inside, left, used, after, code_is, names_is, compiled⟩ := reads_bound_compiled ih bound
      exact ⟨[⟨_, _, _, _, _, _⟩], names ++ used, code_is, rfl, rfl, .last yes names_is rfl, by simpa using compiled⟩
    · split at h <;> try cases h
      next test =>
      split at h <;> try cases h
      next head =>
      split at h <;> try cases h
      next names_is =>
      split at h <;> try cases h
      next there =>
      split at h <;> try cases h
      next yes others =>
      split at h <;> cases h
      next same =>
      obtain ⟨after, compiled⟩ := chosen_compiled ih yes
      obtain ⟨arms, used, others_is, rfl, rfl, stand, all⟩ := more others
      rw [List.append_nil] at others_is
      subst others_is; subst same
      refine ⟨⟨_, _, _, _, _, after⟩ :: arms, _ ++ [_], by rw [after_code_is head, List.append_assoc]; rfl, rfl, rfl, by rw [after_code_is there] at names_is ⊢; exact .arm test names_is rfl stand, ?_⟩
      intro arm member
      rcases List.mem_cons.mp member with rfl | member
      · exact compiled
      · exact all arm member

theorem reads_sifted_compiled {m : Module} {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (h : reads_sifted m size self last labels subject of slots sieves results code = some (type, rest)) :
    ∃ (result : Option valtype) (arms : List Arm) (full : Bool) (used : List instr) (called : Used), code = used ++ rest ∧ arms.map Arm.result = results ∧ Sifts { m.toSieving with called } size subject of result slots full labels sieves arms used ∧ (full = true → complete m.cases (Sieve.allApart sieves) of = true) ∧ (full = false → type = .nothing) ∧
      (∀ arm ∈ arms, Compiled m size gives last arm.labels arm.slots [arm.result] [arm.type] arm.code arm.after) ∧ (∀ arm ∈ arms, type.or_never arm.type) ∧ (type = .never ∨ result.toList.length = type.size) := by
  unfold reads_sifted at h
  dsimp only at h
  split at h
  · next bound =>
    cases h
    split at bound <;> try cases bound
    split at bound <;> try cases bound
    next yes =>
    obtain ⟨names, inside, left, used, after, code_is, names_is, compiled⟩ := reads_bound_compiled ih bound
    obtain ⟨result, sized_⟩ := sized type
    exact ⟨result, [⟨_, _, _, _, _, _⟩], true, names ++ used, _, code_is, rfl, .last rfl names_is rfl, fun _ => yes, nofun, by simpa using compiled, by simpa using .inl type.fits_self, .inr sized_⟩
  · split at h <;> try cases h
    next read =>
    generalize type_is : (if complete m.cases (Sieve.allApart sieves) of = true then _ else Ty.nothing) = type' at h
    split at h <;> cases h
    next fits =>
    obtain ⟨arms, used, rfl, rfl, rfl, stand, all⟩ := reads_sifts_compiled ih read
    exact ⟨_, arms, _, used, _, rfl, rfl, stand, id, fun no => by rw [← type_is, no]; rfl, all, fun arm member => fits.1 _ (List.mem_map_of_mem member), fits.2⟩

theorem reads_sifting_compiled {m : Module} {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) (h : reads_sifting m size self last labels sieves results (self false labels slots [subject] code) = some (types, after, rest)) :
    ∃ type used, types = [type] ∧ code = used ++ rest ∧ Compiled m size gives last labels slots [.sifts subject sieves results] [type] used after := by
  unfold reads_sifting at h
  split at h <;> try cases h
  next inner =>
  split at h <;> try cases h
  next is =>
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, read, same⟩ := h
  cases same
  obtain ⟨first, rfl, first_is⟩ := ih inner
  obtain ⟨result, arms, full, used, _, rfl, rfl, stand, whole, nothing_left, all, types, size_is⟩ := reads_sifted_compiled ih read
  exact ⟨_, _, rfl, (List.append_assoc first (_ :: used) _).symm, .sifts first_is is.1 is.2.1 is.2.2 stand whole nothing_left all types size_is⟩

set_option maxHeartbeats 1000000 in
theorem reads_one_compiled (own_ih : Reads m size gives own) (ih : Reads m size gives self) (each : ∀ types, Reads m size gives (wanting types)) : Reads m size gives (reads_one m wants size gives own self wanting) := by
    intro last labels slots forms code types after rest h
    unfold reads_one at h
    split at h
    · cases h; exact ⟨[], rfl, .nil⟩
    · split at h <;> try cases h
      next one =>
      split at h <;> cases h
      next two =>
      obtain ⟨first, rfl, first_is⟩ := own_ih one
      obtain ⟨next, rfl, next_is⟩ := own_ih two
      exact ⟨_, (List.append_assoc ..).symm, .cons first_is next_is⟩
    · split at h <;> cases h
      next is => exact ⟨[_], rfl, .number is.1 is.2.1 is.2.2⟩
    · split at h
      · next large =>
        split at h <;> try cases h
        next inner =>
        split at h <;> cases h
        next is =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        rw [is.2] at large ⊢
        exact ⟨first ++ [_], by simp, .digits is.1 large first_is⟩
      · obtain ⟨_, read, same⟩ := Option.map_eq_some_iff.mp h
        cases same
        exact half_read_compiled read
    · split at h <;> cases h
      next is => exact ⟨[_], rfl, .text is⟩
    · split at h <;> try cases h
      next spelled =>
      split at h <;> cases h
      next is => obtain ⟨known, size, rfl, rfl, rfl⟩ := is; exact ⟨text_code _ _ _, rfl, .written spelled known size⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => subst is; exact ⟨[_], rfl, .shared known⟩
    · split at h <;> try cases h
      next known inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨fits, rfl, rfl, unfilled, some_type⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_, _], by simp, .share known unfilled some_type (first_is.one_fits fits)⟩
    · split at h <;> try cases h
      next known inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨fits, rfl, rfl, rfl, rfl, has, some_type, one⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨kept_code _ _ _ first, by simp [kept_code], .keeping known has some_type one (first_is.one_fits fits)⟩
    · exact prebuilt_compiled h
    · split at h <;> try cases h
      next known inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, fits, rfl, some_values⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨_ :: (first ++ [_]), by simp, .made known some_values (.fitted fits first_is)⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> try cases h
      next begun =>
      split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, apart, sizes, fits, rfl, some_values⟩ := is
      obtain ⟨first, rfl, first_is⟩ := aimed_reads each _ inner
      obtain rfl := started_is begun
      exact ⟨_ ++ (first ++ [_]), by simp, .record known apart sizes some_values (.fitted fits first_is)⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next known =>
      split at h <;> try cases h
      split at h <;> try cases h
      next field_is type_is =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, rfl, rfl⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .get first_is known field_is type_is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next known =>
      split at h <;> try cases h
      split at h <;> try cases h
      next field_is type_is =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, apart, fits, some_value, rfl, rfl⟩ := is
      obtain ⟨first, rfl, first_is⟩ := aimed_reads each _ inner
      exact ⟨first ++ [_], by simp, .put (.fitted (show Ty.all_fit [_, _] [_, _] from ⟨Ty.fits_self _, fits, trivial⟩) first_is) known apart field_is type_is some_value⟩
    · split at h <;> cases h
      next is => subst is; exact ⟨[_], rfl, .truth⟩
    · split at h
      · cases h; exact ⟨[_], rfl, .absent⟩
      · cases h; exact ⟨[], rfl, .nothing⟩
    · cases h; exact ⟨[], rfl, .nothing⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .boxed first_is is.1 is.2⟩
    · split at h <;> try cases h
      · next inner =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .missing first_is (.inl ⟨_, rfl⟩)⟩
      · next inner =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .missing first_is (.inr rfl)⟩
      · next inner =>
        split at h <;> cases h
        next refers =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .missing (.fitted (show Ty.all_fit [_] [_] from ⟨Ty.fits_missing refers, trivial⟩) first_is) (.inl ⟨_, rfl⟩)⟩
    · split at h <;> try cases h
      · next inner =>
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        split at h
        · next is => cases h; exact ⟨first ++ [_, _], by simp, .opened first_is is.1 is.2⟩
        · split at h <;> cases h
          next refers => exact ⟨first ++ [_], by simp, .found first_is refers⟩
      · next inner =>
        split at h <;> cases h
        next refers _ =>
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first ++ [_], by simp, .found first_is refers⟩
      · next inner =>
        split at h <;> cases h
        next is _ _ =>
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first, rfl, .there first_is is.1 is.2⟩
    · exact tabled_compiled ih h
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => subst is; exact ⟨[_], rfl, .name known⟩
    · split at h <;> try cases h
      next inner =>
      dsimp only at h
      generalize Module.settled _ _ _ _ = type at h
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := own_ih inner
      exact ⟨first ++ [_], by simp, .set (first_is.one_fits is.1) is.2.1 is.2.2.1 is.2.2.2.1 is.2.2.2.2⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first, rfl, .only first_is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next left =>
      split at h <;> cases h
      next more =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      obtain rfl := after_code_is left
      obtain ⟨next, rfl, next_is⟩ := ih more
      exact ⟨first ++ (dropped _ ++ next), by simp, .block first_is next_is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next yes no =>
      dsimp only at h
      generalize Ty.joined _ _ = type at h
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      obtain ⟨_, one_is⟩ := chosen_compiled ih yes
      obtain ⟨_, other_is⟩ := chosen_compiled ih no
      exact ⟨first ++ [_], by simp, .choose first_is one_is other_is is.1 is.2.1 is.2.2⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, _⟩, read, is⟩ := h
      cases is
      obtain ⟨used, same, compiled⟩ := reads_tried_compiled ih read
      exact ⟨used, same, compiled⟩
    · split at h
      · next inner =>
        split at h <;> try cases h
        next all =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨rest, tail, same⟩ := h
        cases same
        obtain ⟨first, rfl, first_is⟩ := ih inner
        rw [after_code_is tail]
        exact ⟨first ++ number_code _ _, by rw [List.append_assoc]; rfl, .numbering first_is all⟩
      obtain ⟨_, used, rfl, same, compiled⟩ := reads_sifting_compiled ih h
      exact ⟨used, same, .sieved compiled⟩
    · obtain ⟨_, used, rfl, same, compiled⟩ := reads_sifting_compiled ih h
      exact ⟨used, same, compiled⟩
    · split at h <;> try cases h
      next inner =>
      dsimp only at h
      split at h <;> cases h
      next read =>
      obtain ⟨isOpen, read⟩ : ∃ isOpen, reads_round _ _ _ isOpen = some _ := by
        split at read
        · rcases either read with read | read <;> exact ⟨_, read⟩
        · exact ⟨_, read⟩
      obtain ⟨rfl, shut, rfl, _, _, round⟩ := reads_round_is read
      obtain ⟨one, rfl, one_is⟩ := ih inner
      obtain ⟨other, rfl, other_is⟩ := ih round
      exact ⟨[_], rfl, .loop one_is other_is fun is => always_is (shut is)⟩
    · split at h <;> try cases h
      next inner =>
      dsimp only at h
      split at h <;> try cases h
      next is =>
      split at h <;> try cases h
      next head =>
      split at h <;> cases h
      next read =>
      obtain ⟨rfl, some_number, limit_takes, place_takes, alone⟩ := is
      obtain ⟨-, -, -, _, _, round⟩ := reads_round_is read
      obtain ⟨one, rfl, one_is⟩ := own_ih inner
      obtain ⟨other, same, other_is⟩ := ih round
      rw [after_code_is head, same]
      exact ⟨one ++ count_code _ _ (other ++ (dropped _ ++ [.BR 0])), by simp [count_code], .count (.widened _ Module.sized_fits one_is) some_number limit_takes place_takes other_is alone⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => exact ⟨[_], rfl, .leave known is.1 is.2⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => exact ⟨[_], rfl, .again known is.1 is.2⟩
    · split at h
      · next told => cases h; exact telling_compiled told
      split at h <;> try cases h
      · next inner =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first, rfl, .handed first_is⟩
      · next inner =>
        split at h <;> cases h
        next is =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .give first_is is⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .equal false first_is⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .equal true first_is⟩
    · split at h
      · next inner => cases h; obtain ⟨first, rfl, first_is⟩ := ih inner; exact ⟨first ++ [_], by simp, .alike first_is⟩
      · next inner =>
        split at h <;> cases h
        next are => obtain ⟨first, rfl, first_is⟩ := ih inner; exact ⟨first ++ [_], by simp, .itself first_is are.1 are.2⟩
      · cases h
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .raise first_is is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .same first_is is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .joined first_is is⟩
    · split at h <;> try cases h
      · next inner =>
        split at h <;> cases h
        next is =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .told (by have fitted := Compiled.widened Ty.plain Ty.fits_plain first_is; rw [List.map_cons, is.1] at fitted; exact fitted) is.2⟩
      · next inner =>
        split at h <;> cases h
        next is =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        obtain rfl := is.2.2.1
        exact ⟨first ++ [_], by simp, .hand_told (by have fitted := Compiled.widened Ty.plain Ty.fits_plain first_is; rw [List.map_cons, is.1] at fitted; exact fitted) is.2.1 is.2.2.2.1 (catchers_none is.2.2.2.2)⟩
    · split at h <;> try cases h
      next inner known =>
      split at h <;> cases h
      next is =>
      subst is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_, _], by rw [List.append_assoc]; rfl, .letters first_is known⟩
    · split at h <;> try cases h
      next held _ _ _ _ _ _ inner known =>
      split at h <;> try cases h
      next is =>
      obtain ⟨plain, t_unused, i_unused, sizes, apart⟩ := is
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, tail, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih inner
      rw [after_code_is tail]
      exact ⟨first ++ letter_code _ _ _, by simp, .letter (by have fitted := Compiled.widened Ty.plain Ty.fits_plain first_is; rw [List.map_cons, List.map_cons, plain] at fitted; exact fitted) known t_unused i_unused sizes apart⟩
    · split at h <;> try cases h
      next inner known =>
      split at h <;> try cases h
      next is =>
      obtain ⟨t_unused, i_unused, j_unused, sizes, apart⟩ := is
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, tail, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := reads_halved_is ih inner
      rw [after_code_is tail]
      exact ⟨first ++ view_code _ _ _ _, by simp, .view first_is known t_unused i_unused j_unused sizes apart⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next is =>
      obtain ⟨plain, unused, inside⟩ := is
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, tail, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih inner
      rw [after_code_is tail]
      exact ⟨first ++ .LOCAL_SET _ :: (result_test _ ++ [_]), by simp, .small (by have fitted := Compiled.widened Ty.plain Ty.fits_plain first_is; rw [List.map_cons, plain] at fitted; exact fitted) unused inside⟩
    iterate 2
      split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next plain =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .reread (by simp) (by have fitted := Compiled.widened Ty.plain Ty.fits_plain first_is; rw [List.map_cons, plain] at fitted; exact fitted)⟩
    · exact reads_taken_is own_ih (by simp) h
    · exact reads_taken_is own_ih (by simp) h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨_, _, _⟩, read, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := reads_halved_is ih read
      exact ⟨first ++ (List.takeWhile _ _ ++ List.take 1 _), by rw [List.append_assoc, List.append_assoc, List.take_append_drop, List.takeWhile_append_dropWhile], .foreign first_is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next plain =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .halved (by have fitted := Compiled.widened Ty.plain Ty.fits_plain first_is; rw [List.map_cons, plain] at fitted; exact fitted)⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .whole first_is⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .signed first_is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next lists =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_, _], by rw [List.append_assoc]; rfl, .counted first_is lists⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is =>
      obtain ⟨some_item, size, fits, rfl, rfl, rfl⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨_ :: (first ++ [_, _, _, _]), by simp, .listed known some_item size (.fitted fits first_is)⟩
    · cases read : prebuilt_read m slots _ _ _ with
      | some found => rw [read] at h; exact prebuilt_compiled (read.trans h)
      | none => rw [read] at h; exact tabled_compiled ih h
    · split at h <;> try cases h
      next known =>
      split at h <;> try cases h
      · next none_kept =>
        split at h <;> cases h
        next is => subst is; exact ⟨[_], rfl, .free known ‹_›⟩
      · next none_kept =>
        split at h <;> cases h
        next is => obtain ⟨rfl, empty⟩ := is; exact ⟨[_], rfl, .hollow known ‹_› empty⟩
      · next kept =>
        split at h <;> try cases h
        next taken =>
        split at h <;> try cases h
        next is =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, tail, is_read⟩ := h
        cases is_read
        subst is
        exact ⟨_, after_code_is tail, .inner known ‹_› taken⟩
    · split at h <;> try cases h
      · next inner =>
        split at h <;> try cases h
        next known closing =>
        split at h <;> try cases h
        next is =>
        obtain ⟨rfl, rfl, unused, inside, fresh⟩ := is
        split at h <;> try cases h
        next given =>
        split at h <;> cases h
        next is =>
        obtain ⟨fits, rfl, rfl, rfl, rfl⟩ := is
        obtain ⟨first, rfl, first_is⟩ := ih inner
        obtain ⟨used, rfl, compiled⟩ := ih given
        exact ⟨first ++ .LOCAL_SET _ :: .LOCAL_GET _ :: .STRUCT_GET none _ 1 :: (used ++ [_, _, _]), by simp, .apply first_is known closing unused inside fresh (.fitted fits compiled)⟩
      obtain ⟨given, signature, tail, inner, member, fits, ⟨rfl, rfl⟩ | ⟨rfl, same, free, rfl, rfl⟩⟩ := calling_is h
      · obtain ⟨first, rfl, first_is⟩ := aimed_reads each _ inner
        exact ⟨first ++ [_], by simp, .apply_own (.fitted fits first_is) member⟩
      · obtain ⟨first, rfl, first_is⟩ := aimed_reads each _ inner
        exact ⟨first ++ [_], by simp, .hand_own (.fitted fits first_is) member same free⟩
    · split at h
      · next known => exact reads_named_is own_ih known h
      split at h
      · next known => exact reads_unmeant_is own_ih known h
      split at h
      · next known =>
        split at h <;> try cases h
        next inner =>
        obtain ⟨⟨type, crossing⟩, one_of, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨rest, tail, same⟩ := Option.map_eq_some_iff.mp h
        cases same
        obtain ⟨first, rfl, first_is⟩ := reads_narrow_is own_ih inner
        rw [after_code_is tail]
        exact ⟨first ++ _, by simp, .crossed first_is (known ▸ one_of)⟩
      split at h <;> try cases h
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at known <;> try cases known
        next fits =>
        have is := List.find?_some known
        simp only [decide_eq_true_eq] at is
        subst is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first ++ [_], by simp, .helped (.fitted fits first_is) (List.mem_of_find?_eq_some known)⟩
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at h <;> try cases h
        next types =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, head, is⟩ := h
        cases is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        rw [after_code_is head]
        exact ⟨first ++ [_], by simp, .worded (types ▸ .widened _ Ty.fits_plain first_is) known⟩
      · next inner known =>
        split at h <;> try cases h
        next is =>
        split at h <;> cases h
        next left =>
        obtain ⟨types, l_unused, r_unused, o_unused, sizes, apart⟩ := is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        obtain ⟨slow, among, left⟩ := List.exists_of_findSome?_eq_some left
        rw [after_row_is left]
        exact ⟨first ++ row_code _ _ _ _ _, by simp, .row (types ▸ .widened _ Ty.fits_plain first_is) known l_unused r_unused o_unused sizes apart among⟩
      next inner known =>
      split at h <;> try cases h
      next none_fails =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, head, is⟩ := h
      cases is
      obtain ⟨first, rfl, first_is⟩ := own_ih inner
      rw [after_code_is head]
      exact ⟨first ++ [_], by simp, .bare first_is known none_fails⟩
    · exact reads_call_compiled own_ih ih each h
    · cases h

theorem reads_compiled : ∀ fuel, Reads m size gives (reads m wants size gives fuel) := by
  intro fuel
  induction fuel generalizing wants with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro last labels slots forms code types after rest h
    unfold reads reads_for at h
    split at h
    · next keeps =>
      obtain ⟨rfl, member, one, number, rfl⟩ := keeping_is keeps
      split at h <;> try cases h
      next read =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := is
      obtain ⟨used, rfl, compiled⟩ := ih.plain read
      exact ⟨_, rfl, .kept member number one compiled⟩
    split at h; rotate_left
    · rcases folds : reads_folded m fuel slots _ _ with _ | read <;> rw [folds] at h
      rotate_left; · cases h; exact reads_folded_is folds
      rcases quiet : reads_silent m slots _ with _ | read <;> rw [quiet] at h
      · obtain ⟨rfl, compiled⟩ := reads_fell_is ih h
        exact ⟨code, by simp, compiled⟩
      · cases h
        obtain ⟨rfl, compiled⟩ := reads_silent_is quiet
        exact ⟨code, by simp, compiled⟩
    next read one =>
    have is := Option.some.inj h
    unfold past_end at is
    split at is
    · cases is
      obtain ⟨used, rfl, compiled⟩ := reads_one_compiled ih ih.plain (fun _ => ih.plain) one
      exact ⟨used ++ [.UNREACHABLE], by simp, .dead compiled⟩
    · cases is
      obtain ⟨used, rfl, compiled⟩ := reads_one_compiled ih ih.plain (fun _ => ih.plain) one
      exact ⟨used ++ [.RETURN], by simp, .dead compiled⟩
    · subst is; exact reads_one_compiled ih ih.plain (fun _ => ih.plain) one

/-! ### A module's functions at once -/

/-- What a call stands for in the code, of a function that is one operation on its parameters in turn, reads one field of its parameter or picks a number by its parameter's case. -/
def operatorOf (function : Option Function) (given : List Form) : Option Form := match function with
  | some ⟨_, parameters, .prim operation forms⟩ =>
    if parameters.Nodup ∧ forms.length = parameters.length ∧ (parameters.zip forms).all (fun (name, form) => named form == some name) ∧ parameters.length = given.length then some (.prim operation given) else none
  | some ⟨_, [parameter], .get (.name subject) field⟩ => match given with
    | [form] => if subject = parameter then some (.get form field) else none
    | _ => none
  | some ⟨_, [parameter], .fits (.name subject) patterns results⟩ => match given with
    | [form] => if subject = parameter ∧ patterns.all nameless = true ∧ results.all (· matches .number _) = true then some (.fits form patterns results) else none
    | _ => none
  | _ => none
where named : Form → Option String | .name key => some key | _ => none
theorem all_named : ∀ {parameters : List String} {forms : List Form}, forms.length = parameters.length →
    (parameters.zip forms).all (fun (name, form) => operatorOf.named form == some name) = true → forms = parameters.map .name
  | [], [], _, _ => rfl
  | name :: parameters, form :: forms, count, all => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨one, all⟩ := all
    unfold operatorOf.named at one
    split at one <;> cases one
    rw [all_named (by simpa using count) all]; rfl
theorem operatorOf_is (h : operatorOf (program.function key) given = some form) {state after : Language.Forms.State} {ending : Language.Forms.Outcome} (ends : Language.Forms.Ends program state form after ending) : Language.Forms.Ends program state (.call key given) after ending := by
  unfold operatorOf at h
  split at h <;> try cases h
  · next found =>
    split at h <;> cases h
    next is => exact word_ends (by rw [found, all_named is.2.1 is.2.2.1]) is.1 is.2.2.2 ends
  · next found =>
    split at h <;> try cases h
    split at h <;> cases h
    next is => subst is; exact field_read_ends found ends
  · next found =>
    split at h <;> try cases h
    split at h <;> cases h
    next is => obtain ⟨rfl, plain, numbers⟩ := is; exact pick_ends found plain numbers ends

/-- A function of no parameters that is one literal. -/
def constantOf (function : Option Function) : Option Form := match function with
  | some ⟨_, [], form⟩ => match form with
    | .number _ | .truth _ | .text _ => some form
    | _ => none
  | _ => none
theorem constantOf_is (h : constantOf (program.function key) = some form) :
    (∃ value, ∀ state, Language.Forms.Ends program state form state (.value value)) ∧ ∃ name, program.function key = some ⟨name, [], form⟩ := by
  unfold constantOf at h
  split at h <;> try cases h
  next found =>
  split at h <;> cases h
  · exact ⟨⟨_, fun _ => .number⟩, _, found⟩
  · exact ⟨⟨_, fun _ => .truth⟩, _, found⟩
  · exact ⟨⟨_, fun _ => .text⟩, _, found⟩

/-- A function of a module: its name among the forms, its place and type, and its code. -/
abbrev Entry := String × Signature × func

/-- What is looked up while a module is read: a function of the program by its key, and the module's functions of a name. -/
structure Looked where
  function : String → Option Function
  named : String → List Entry
def looked (program : Program) (entries : List Entry) : Looked := ⟨program.function, fun key => entries.filter (·.1 == key)⟩
/-- The same, found through trees; the numbers are those of the keys. -/
def looked_by (functions entries : List Nat) (program : Program) (all : List Entry) : Looked :=
  let functions := Index.among (functions.zip program.functions) KEY_BITS
  let named := Index.among (entries.zip all) KEY_BITS
  ⟨fun key => (functions.under (·.key) key).head?, named.under (·.1)⟩
theorem looked_by_is {program : Program} {all : List Entry} (functions_right : program.functions.map (key_number ·.key) = functions) (entries_right : all.map (key_number ·.1) = entries) :
    looked_by functions entries program all = looked program all := by
  simp only [looked_by, looked, Index.under_is functions_right, Index.under_is entries_right, Looked.mk.injEq, and_true]
  funext key; exact List.head?_filter

/-- The module's functions that do something with values of these types: one for each name a type has, `list<char>` and `list<text>`. -/
def Looked.helping (look : Looked) (operation : String) (takes : List Ty) : List Signature := ((look.named operation).filter fun (_, signature, _) => signature.takes = takes).map (·.2.1)
theorem helping_is {entries : List Entry} (h : signature ∈ (looked program entries).helping operation takes) : signature.takes = takes ∧ ∃ f, (operation, signature, f) ∈ entries := by
  simp only [Looked.helping, looked, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨⟨name, _, f⟩, ⟨⟨member, same⟩, is⟩, rfl⟩ := h
  cases beq_iff_eq.mp same
  exact ⟨is, f, member⟩

/-- This type where its values are only read. -/
def Ty.viewed : Ty → Ty | .list (.optional item) => if item.refers then .seen item else .list (.optional item) | type => type
/-- What reads a list whose items may be missing reads it whether they may or not: one function that does both. -/
def Looked.reading (look : Looked) (operation : String) : List Ty → List Signature
  | .seen item :: more => (look.helping operation (.list (.optional item) :: more)).filterMap fun one =>
    ([one.gives, one.gives.viewed].find? fun gives => one.gives.fits gives ∧ (look.helping operation (.list item :: more)).any fun two => two.place = one.place ∧ two.gives.fits gives).map (⟨one.place, .seen item :: more, ·⟩)
  | _ => []

abbrev itemRead : String := "list_item"
abbrev memoryHeld : String := "memory_held"
abbrev itemAdded : String := "list_add"
abbrev itemSet : String := "list_set"
abbrev itemsSliced : String := "list_slice"
abbrev itemPopped : String := "list_pop"
/-- What gives a list an array of its own: no operation of the forms, but what those that write to a list call. -/
abbrev listOwned : String := "list_owned"
abbrev tagEqual : String := "tag_equal"
/-- What takes a value out of those of one case around it, called by the patterns that look through these. -/
abbrev caseUnwrapped : String := "case_unwrapped"
/-- The module's own functions, none of the program's. -/
abbrev helperKeys : List String := [itemRead, itemAdded, itemSet, itemsSliced, itemPopped, listOwned, memoryHeld, tagEqual, caseUnwrapped]

/-- What stands in the table for a function used as a value: no function of the forms, but one that hands its parameters on. -/
abbrev handing : String := "handing"
/-- A function that keeps variables is only ever a value. -/
def Places.keeping (places : Places) (key : String) : Bool := match places.closures.lookup key with | some made => made.kept.isSome | none => false

/-- The types this function names. -/
def Places.wanted (places : Places) (key : String) : List Ty := (places.wants.lookup key).getD []

def Looked.unwrapping (look : Looked) (places : Places) (word : String) : List funcidx := (places.cases.lookup word).elim [] fun made =>
  ((look.named caseUnwrapped).filter fun (_, signature, f) => signature.takes.length == 1 && signature.gives.size == 1 && f.locals.isEmpty && all_alike (unwrapped_code places.root made) f.body).map (·.2.1.place)
def Looked.module (look : Looked) (places : Places) : Module where
  toPlaces := places
  slicing item := ((look.helping itemsSliced [.list item, .int, .int]).filter (·.gives = .list item)).map (·.place)
  unwrapping := look.unwrapping places
  functions key := if (look.function key).isSome ∧ places.keeping key = false then (look.named key).map (·.2.1) else []
  helpers operation takes := if operation ∈ helperKeys ∧ operation ≠ listOwned ∧ operation ≠ caseUnwrapped then look.helping operation takes ++ look.reading operation takes else []
  operator key := operatorOf (look.function key)
  constant key := constantOf (look.function key)
  defined := look.function
abbrev moduleOf (program : Program) (places : Places) (entries : List Entry) : Module := (looked program entries).module places

def scratch : List local_ → Bool | [l] => (default_val l.t).isSome | _ => false
theorem scratch_is {locals : List local_} (h : scratch locals = true) : ∃ l empty, locals = [l] ∧ default_val l.t = some empty := by
  unfold scratch at h; split at h
  · exact ⟨_, _, rfl, (Option.isSome_iff_exists.mp h).choose_spec⟩
  · cases h

/-- One local of an int of 32 bits. -/
def one_int : List local_ → Bool | [⟨.numtype (.inn .I32)⟩] => true | _ => false
theorem one_int_is {locals : List local_} (h : one_int locals = true) : locals = [⟨.numtype (.inn .I32)⟩] := by
  unfold one_int at h; split at h
  · rfl
  · cases h

/-- The type of the place's check: the struct every list is one of. -/
def baseOf (code : List instr) : typeidx := (code.findSome? fun | .STRUCT_GET none base _ => some base | _ => none).getD 0
/-- One of the codes that raise this text passes. -/
def Places.refused (places : Places) (t : String) (test : List instr → Bool) : Bool := places.refusals.any fun (said, code) => said == t && test code
theorem refused_is {places : Places} {t : String} {test : List instr → Bool} (h : places.refused t test = true) : ∃ code, (t, code) ∈ places.refusals ∧ test code = true := by
  obtain ⟨⟨said, code⟩, member, fits⟩ := List.any_eq_true.mp h
  obtain ⟨same, passes⟩ := Bool.and_eq_true_iff.mp fits
  exact ⟨code, beq_iff_eq.mp same ▸ member, passes⟩
/-- Whether a slice of a list of these items may be this: a list of them, or, kept by the same struct, one whose items may be missing. -/
def Places.slice_gives (places : Places) (made : Listing) (item gives : Ty) : Bool := match gives with
  | .list wider => (wider = item ∨ item.refers = true ∧ wider = .optional item) && holder places.classes places.lists (.list wider) = some made.place
  | _ => false
theorem slice_gives_is {places : Places} (h : places.slice_gives made item gives = true) :
    ∃ wider, gives = .list wider ∧ (wider = item ∨ item.refers = true ∧ wider = .optional item) ∧ holder places.classes places.lists (.list wider) = some made.place := by
  unfold Places.slice_gives at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨_, rfl, h.1, h.2⟩
  · cases h
/-- A function that does an operation has the code that does it. -/
def Looked.helps (look : Looked) (places : Places) (operation : String) (signature : Signature) (f : func) : Bool := match signature.takes with
  | .list item :: more => match places.lists.lookup item with
    | some made => item != .nothing && item != .never &&
      if operation = listOwned then more == [] && signature.gives == .nothing && scratch f.locals && all_alike (owned_code made) f.body
      else if operation = itemRead then more == [.int] && signature.gives == item && f.locals.isEmpty && places.refused noSuchItem fun refusal => all_alike (item_code made (baseOf f.body) refusal) f.body
      else if operation = itemsSliced then more == [.int, .int] && places.slice_gives made item signature.gives && f.locals.isEmpty && places.refused noSuchItem fun refusal => all_alike (slice_code made (baseOf f.body) refusal) f.body
      else if operation = itemPopped then more == [] && signature.gives == item && f.locals.isEmpty && places.refused noItemLeft fun refusal => all_alike (pop_code made refusal) f.body
      else (look.helping listOwned [.list item]).any fun owned => if operation = itemAdded then more == [item] && signature.gives == .nothing && scratch f.locals && all_alike (add_code made owned.place) f.body
        else operation == itemSet && more == [.int, item] && signature.gives == .nothing && f.locals.isEmpty && places.refused noSuchItem fun refusal => all_alike (set_code made (baseOf f.body) owned.place refusal) f.body
    | none => false
  | [.enum one, .enum other] => operation == tagEqual && signature.gives == .truth && f.locals.isEmpty && match tags_read (baseOf f.body) f.body with
    | some blocks => places.cases.all fun (_, made) => !(made.enum == one || made.enum == other) || made.parts.isEmpty && blocks.all fun (tag, _) => tag != made.tag
    | none => false
  | [.int] => operation == memoryHeld && signature.gives == .nothing && one_int f.locals && all_alike held_code f.body
  | [.enum _] => operation == caseUnwrapped
  | _ => false

/-- The locals an inner function puts what it keeps in. -/
def places_kept : List instr → List localidx
  | .LOCAL_GET 0 :: .STRUCT_GET none _ _ :: .LOCAL_SET place :: rest => place :: places_kept rest
  | _ => []

/-- A function used as a value: where it keeps some variables, it takes these out of the struct it is given first and then does what its forms say; and what stands
    in the table for it hands its parameters on to it. -/
def Looked.closure_right (look : Looked) (places : Places) (key : String) (made : Closure) : Bool :=
  (match made.kept with
    | none => (look.function key).isSome
    | some inner => made.owns.all fun mine => match mine.takes, (look.named key).find? (·.2.1 = mine), look.function key with
      | .inner word :: taken, some (_, own, f), some body =>
        let kept := (places_kept f.body).take made.captured.length
        decide (own = mine ∧ word = key ∧ (∀ type ∈ taken, type ≠ .nothing) ∧ taken.length + 1 < 2 ^ 32 ∧ body.parameters.length = taken.length ∧ kept.length = made.captured.length ∧ kept.length < 2 ^ 32 ∧ kept.Nodup ∧
          ∀ place ∈ kept, taken.length < place.toNat ∧ place.toNat < own.takes.length + f.locals.length) &&
        match after_code (retrieved inner 0 kept) f.body with
        | some code => match reads (look.module places) (places.wanted key) (own.takes.length + f.locals.length) own.gives 1000 true [] (kept_slots made.captured kept ++ entered 1 body.parameters taken) [body.body] code with
          | some ([type], _, []) => decide (own.gives.or_never type.plain)
          | _ => false
        | none => false
      | _, _, _ => false) &&
  made.slots.all fun (slot, word) => match places.kinds.lookup word, places.table[slot]? with
    | some kind, some x => match (look.named handing).find? fun (_, signature, _) => signature.place = x with
      | some (_, signature, f) => decide (f.typeidx_ = kind.place ∧ signature.takes.length = kind.takes.length + 1 ∧ signature.gives = kind.gives ∧ (∀ type ∈ kind.takes, type ≠ .nothing) ∧ kind.takes.length + 1 < 2 ^ 32 ∧ f.locals = []) &&
        match made.kept with
        | none => (look.named key).any fun (_, own, _) => decide (own.takes = kind.takes ∧ own.gives = kind.gives) && all_alike (passed 1 kind.takes.length ++ [.CALL own.place]) f.body
        | some inner => made.owns.any fun own => decide (own.takes = .inner key :: kind.takes ∧ own.gives = kind.gives) &&
          all_alike (.LOCAL_GET 0 :: .REF_CAST ⟨.REF (some .NULL) (.typeuse (._IDX inner)), rfl⟩ :: (passed 1 kind.takes.length ++ [.CALL own.place])) f.body
      | none => false
    | _, _ => false

/-- A function's code read as this form, to its end. -/
def Looked.reads_as (look : Looked) (places : Places) (key : String) (signature : Signature) (f : func) (parameters : List String) (form : Form) : Bool :=
  match reads (look.module places) (places.wanted key) (signature.takes.length + f.locals.length) signature.gives 1000 true [] (entered 0 parameters signature.takes) [form] f.body with
  | some ([type], _, []) => decide (signature.gives.or_never type.plain)
  | _ => false
theorem reads_as_is {look : Looked} (h : look.reads_as places key signature f parameters form = true) :
    ∃ type after, signature.gives.or_never type ∧ Compiled (look.module places) (signature.takes.length + f.locals.length) signature.gives true [] (entered 0 parameters signature.takes) [form] [type] f.body after := by
  unfold Looked.reads_as at h
  split at h <;> try cases h
  next one after read =>
  obtain ⟨used, same, compiled⟩ := reads_compiled _ read
  rw [List.append_nil] at same; subst same
  exact ⟨one.plain, after, of_decide_eq_true h, .widened _ Ty.fits_plain compiled⟩

/-- One function's forms and its code read together to their ends, or its code as a call of another that has its forms: with its parameters handed on, or what it gives kept. -/
def Looked.entry_right (look : Looked) (places : Places) : Entry → Bool
  | (key, signature, f) => if key = handing ∨ places.keeping key = true then true else match look.function key with
    | none => look.helps places key signature f
    | some body => body.parameters.length == signature.takes.length && signature.takes.length < 2 ^ 32 && signature.takes.all (· != .nothing) &&
      (look.reads_as places key signature f body.parameters body.body || look.reads_as places key signature f body.parameters (.give body.body) || decide body.parameters.Nodup && look.reads_as places key signature f body.parameters (.call key (body.parameters.map .name)))

abbrev Entry.right (program : Program) (places : Places) (entries : List Entry) : Entry → Bool := (looked program entries).entry_right places
abbrev Closure.right (program : Program) (places : Places) (entries : List Entry) (key : String) (made : Closure) : Bool := (looked program entries).closure_right places key made

/-- No two words of a table have one tag. -/
def apart (tag : α → u32) (table : List (String × α)) : Bool := decide (table.map (tag ·.2)).Nodup
theorem apart_tags {tag : α → u32} {cases : List (String × α)} (h : apart tag cases = true) (one : cases.lookup a = some made) (other : cases.lookup b = some made') (same : tag made = tag made') : a = b := by
  replace h : (cases.map (tag ·.2)).Nodup := by simpa [apart] using h
  induction cases with
  | nil => cases one
  | cons first cases ih =>
    obtain ⟨word, shape⟩ := first
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rw [List.lookup_cons] at one other
    split at one <;> split at other
    · simp_all
    · cases one; exact absurd same.symm (h.1 _ (lookup_mem other))
    · cases other; exact absurd same (h.1 _ (lookup_mem one))
    · exact ih one other h.2

/-- Each function's code is what its forms compile to. The kernel computes it on a real module. -/
def compiles (program : Program) (places : Places) (entries : List Entry) : Bool :=
  helperKeys.all (fun key => (program.function key).isNone && !places.keeping key) && (program.function handing).isNone && apart (·.tag) places.cases && entries.all (Entry.right program places entries) &&
    places.closures.all fun (key, made) => made.right program places entries key

/-- Every so many-th of a list, from this one on: what is left to pass over is counted down, for a place counted up would stay a sum as long as the list to the kernel. -/
def every_so_many (count : Nat) : Nat → List α → List α
  | _, [] => []
  | 0, one :: rest => one :: every_so_many count (count - 1) rest
  | left + 1, _ :: rest => every_so_many count left rest
/-- What holds of each of these parts of a list holds of it all. -/
theorem all_in_parts {test : α → Bool} {all : List α} (some_ : 0 < count) (parts : ∀ part, part < count → (every_so_many count part all).all test = true) : all.all test = true := by
  have among : ∀ one ∈ all, ∃ part, part < count ∧ one ∈ every_so_many count part all := by
    clear parts
    induction all with
    | nil => exact fun _ is => nomatch is
    | cons first rest before =>
      intro one is
      cases is with
      | head => exact ⟨0, some_, .head _⟩
      | tail _ later =>
        obtain ⟨part, below, is⟩ := before one later
        if last : part + 1 < count then exact ⟨part + 1, last, is⟩
        else exact ⟨0, some_, .tail _ (show count - 1 = part by omega ▸ is)⟩
  rw [List.all_eq_true]
  intro one is
  obtain ⟨part, below, is⟩ := among one is
  exact List.all_eq_true.mp (parts part below) one is
/-- These of the functions, and of those used as values, are compiled so. -/
def Looked.compiled_part (look : Looked) (places : Places) (entries : List Entry) (count part : Nat) : Bool :=
  (every_so_many count part entries).all (look.entry_right places) && (every_so_many count part places.closures).all fun (key, made) => look.closure_right places key made
/-- All that a module is asked but its functions' code. -/
def Looked.compiled_apart (look : Looked) (places : Places) : Bool :=
  helperKeys.all (fun key => (look.function key).isNone && !places.keeping key) && (look.function handing).isNone && apart (·.tag) places.cases
theorem compiles_in_parts {program : Program} {places : Places} {entries : List Entry} (count : Nat) (some_ : 0 < count) {look : Looked} (is : look = looked program entries) (rest : look.compiled_apart places = true)
    (parts : ∀ part, part < count → look.compiled_part places entries count part = true) : compiles program places entries = true := by
  subst is
  have both := fun part below => Bool.and_eq_true_iff.mp (parts part below)
  simp only [compiles, Looked.compiled_apart, Bool.and_eq_true] at rest ⊢
  exact ⟨⟨rest, all_in_parts some_ fun part below => (both part below).1⟩, all_in_parts some_ fun part below => (both part below).2⟩
theorem one_part_more {holds : Nat → Prop} {count : Nat} (before : ∀ part, part < count → holds part) (last : holds count) : ∀ part, part < count + 1 → holds part := fun part below =>
  if same : part = count then same ▸ last else before part (by omega)
/-- How many parts a module's functions are read in: the kernel keeps what it has worked out until a theorem's end, so one theorem about them all takes too much room. -/
def READ_IN_PARTS : Nat := 32
/-- How many of them one Lean module reads: what Lean keeps of them adds up there too. -/
def PARTS_AT_ONCE : Nat := 4
open Lean in
/-- The names a side's checks go by: what is looked up in it, that this is so, and each part. -/
def of_side (side : Ident) (part : Name) : Ident := mkIdentFrom side (side.getId ++ part)
open Lean in
def of_checks (name : Ident) (part : String) : Ident := mkIdentFrom name (name.getId.appendAfter part)
open Lean in
def exported_for (name : Ident) : Ident := mkIdentFrom name `exported
/-- The functions of a side, found by the numbers of their keys. -/
syntax "compiled_looked " ident " : " ident : command
/-- These many parts of a side's functions, from this one of such stretches on. -/
syntax "compiled_parts " ident " : " ident " at " num : command
/-- `theorem name : compiles exported side.places side.entries`, from the parts read before. -/
syntax "compiled_by_parts " ident " : " ident : command
open Lean in
macro_rules
  | `(compiled_looked $name : $side) => do
  let (look, entries, program) := (of_checks name "_look", of_side side `entries, exported_for name)
  return mkNullNode #[← `(noncomputable def $look : Looked := looked_by $(mkIdentFrom side (side.getId.getPrefix ++ `numbers)) $(of_side side `numbers) $program $entries),
    ← `(theorem $(of_checks name "_looks") : $look = looked $program $entries := looked_by_is (by decide +kernel) (by decide +kernel))]
  | `(compiled_parts $name : $side at $stretch) => do
  let parts := (Array.range PARTS_AT_ONCE).map (stretch.getNat * PARTS_AT_ONCE + ·)
  return mkNullNode (← parts.mapM fun part =>
    `(theorem $(of_checks name s!"_{part}") : ($(of_checks name "_look")).compiled_part $(of_side side `places) $(of_side side `entries) READ_IN_PARTS $(quote part) = true := by decide +kernel))
  | `(compiled_by_parts $name : $side) => do
  let every ← (Array.range READ_IN_PARTS).foldlM (init := ← `(fun _ below => absurd below (Nat.not_lt_zero _))) fun before part => `(one_part_more $before $(of_checks name s!"_{part}"))
  `(theorem $name : compiles $(exported_for name) $(of_side side `places) $(of_side side `entries) = true := compiles_in_parts READ_IN_PARTS (by decide) $(of_checks name "_looks") (by decide +kernel) $every)

/-- The functions stand in a store as the module declares them. -/
def Installed (functions : Array funcinst) (m : moduleinst) (entries : List Entry) : Prop :=
  ∀ key signature f, (key, signature, f) ∈ entries → ∃ address callee takes gives, m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧
    callee.CODE = .wasm f ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length ∧
    m.TYPES[f.typeidx_.toNat]? = some callee.TYPE

theorem found_in {entries : List (String × α)} (h : (entries.filter (·.1 == key)).head? = some (called, entry)) : (key, entry) ∈ entries := by
  obtain ⟨member, same⟩ := List.mem_filter.mp (List.mem_of_mem_head? h)
  cases beq_iff_eq.mp same
  exact member

theorem undefined_helpers (check : compiles program places entries = true) : ∀ key ∈ helperKeys, program.function key = none ∧ places.keeping key = false := fun key member => by
  simp only [compiles, Bool.and_eq_true] at check
  simpa using List.all_eq_true.mp check.1.1.1.1 key member
/-- What an entry that is no function of the program is checked for. -/
theorem helps_known (check : compiles program places entries = true) (installed : Installed functions m entries) (member : (key, signature, f) ∈ entries) (one : key ∈ helperKeys) :
    (looked program entries).helps places key signature f = true ∧ ∃ address callee takes gives, m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧
      callee.CODE = .wasm f ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length := by
  obtain ⟨undefined, unkept⟩ := undefined_helpers check _ one
  simp only [compiles, Bool.and_eq_true] at check
  have right := List.all_eq_true.mp check.1.2 _ member
  have apart : key ≠ handing := by rintro rfl; revert one; decide
  simp only [Looked.entry_right, looked, undefined, unkept, apart, or_self, Bool.false_eq_true, ite_false] at right
  obtain ⟨address, callee, takes, gives, a, b, c, d, e, f, g, _⟩ := installed _ _ _ member
  exact ⟨right, address, callee, takes, gives, a, b, c, d, e, f, g⟩

theorem owns_known {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries) (serves : heap.Serves m places room)
    (known : heap.lists.lookup item = some made) (owned : signature ∈ (looked program entries).helping listOwned [.list item]) : heap.Owns m signature.place item := by
  obtain ⟨takes_is, f, member⟩ := helping_is owned
  obtain ⟨right, address, callee, takes, gives, at_address, found, code, home, type, size, count⟩ := helps_known check installed member (by simp)
  simp only [Looked.helps, takes_is, serves.lists, known, ite_true, Bool.and_eq_true, beq_iff_eq] at right
  obtain ⟨_, ⟨⟨_, gives_is⟩, locals⟩, same⟩ := right
  obtain ⟨l, empty, locals, blank⟩ := scratch_is locals
  rw [takes_is] at count
  rw [gives_is] at size
  match takes, gives, count, size with
  | [one], [], _, _ => exact owned_owns known serves.listed at_address found type (by rw [code, all_alike_is same, ← locals]) blank home

/-- No two of the module's cases have one tag. -/
theorem tagged_is {heap : Heap functions} (check : compiles program places entries = true) (serves : heap.Serves m places room) : heap.Tagged := fun _ _ _ _ one other same => by
  rw [← serves.cases] at one other
  simp only [compiles, Bool.and_eq_true] at check
  exact apart_tags check.1.1.2 one other same

theorem unwraps_known {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries) (serves : heap.Serves m places room) (word : String) (x : funcidx)
    (known : x ∈ (looked program entries).unwrapping places word) : heap.Unwraps m word x := by
  unfold Looked.unwrapping at known
  cases made_is : places.cases.lookup word with
  | none => simp [made_is] at known
  | some made =>
  rw [made_is] at known
  obtain ⟨⟨_, signature, f⟩, found, rfl⟩ := List.mem_map.mp known
  obtain ⟨found, right⟩ := List.mem_filter.mp found
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
  obtain ⟨⟨⟨one, other⟩, no_locals⟩, same⟩ := right
  obtain ⟨address, callee, takes, gives, at_address, found, code, home, type, size, count, _⟩ := installed _ _ _ (List.mem_filter.mp found).1
  exact unwrapped_unwraps (tagged_is check serves) serves.typed (serves.cases ▸ made_is) at_address found type ⟨count.trans one, size.trans other⟩ (by rw [code, all_alike_is same, ← no_locals]) home

theorem helps_operates {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries) (serves : heap.Serves m places room)
    (member : (operation, signature, f) ∈ entries) (one : operation = itemRead ∨ operation = itemsSliced ∨ operation = itemPopped ∨ operation = itemAdded ∨ operation = itemSet ∨ operation = memoryHeld ∨ operation = tagEqual) : heap.Operates m signature.place operation signature.takes signature.gives := by
  obtain ⟨right, address, callee, takes, gives, at_address, found, code, home, type, size, count⟩ := helps_known check installed member (by rcases one with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  obtain ⟨place, takes_are, given⟩ := signature
  unfold Looked.helps at right
  split at right <;> try cases right
  rotate_left
  · next one other is =>
    simp only at is size count at_address
    subst is
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
    obtain ⟨⟨⟨rfl, rfl⟩, no_locals⟩, right⟩ := right
    split at right <;> try cases right
    next blocks read =>
    refine tags_operates (tagged_is check serves) at_address found type ⟨count, size⟩ (by rw [code, ← tags_read_is read, ← no_locals]) home fun word made known either => ?_
    have := List.all_eq_true.mp right _ (lookup_mem (serves.cases ▸ known))
    rcases either with rfl | rfl <;> simpa using this
  · next is =>
    simp only at is size count at_address
    subst is
    simp only [Bool.and_eq_true, beq_iff_eq] at right
    obtain ⟨⟨⟨rfl, rfl⟩, locals⟩, same⟩ := right
    have locals := one_int_is locals
    exact held_operates serves.memory at_address found type ⟨count, size⟩ (by rw [code, all_alike_is same, ← locals]) home
  · simp only [beq_iff_eq] at right
    subst right
    simp [tagEqual, caseUnwrapped, memoryHeld, itemRead, itemsSliced, itemPopped, itemAdded, itemSet] at one
  next item more is =>
  simp only at is size count at_address
  subst is
  split at right <;> try cases right
  next made known =>
  simp only [Bool.and_eq_true, bne_iff_ne] at right
  obtain ⟨⟨some_item, real⟩, right⟩ := right
  rw [serves.lists] at known
  rcases one with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right 2
  iterate 2
    · simp [tagEqual, memoryHeld, listOwned, itemRead, itemsSliced, itemPopped, itemAdded, itemSet] at right
  · simp only [show (itemRead = listOwned) = False from eq_false (by decide), ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
    obtain ⟨⟨⟨rfl, rfl⟩, no_locals⟩, right⟩ := right
    obtain ⟨refusal, refuses, right⟩ := refused_is right
    exact item_operates (refusal := refusal) known at_address found type ⟨count, by rw [size]; cases given <;> simp_all [Ty.size]⟩ (by rw [code, all_alike_is right, ← no_locals]) home (serves.refuses _ _ refuses)
  · simp only [show (itemsSliced = listOwned) = False from eq_false (by decide), show (itemsSliced = itemRead) = False from eq_false (by decide), ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
    obtain ⟨⟨⟨rfl, given_as⟩, no_locals⟩, right⟩ := right
    obtain ⟨wider, rfl, wide, held_as⟩ := slice_gives_is given_as
    obtain ⟨refusal, refuses, right⟩ := refused_is right
    exact slice_operates (refusal := refusal) known wide (by rw [Heap.holder, ← serves.classes, ← serves.lists]; exact held_as) serves.listed at_address found type ⟨count, size⟩ (by rw [code, all_alike_is right, ← no_locals]) home (serves.refuses _ _ refuses)
  · simp only [show (itemPopped = listOwned) = False from eq_false (by decide), show (itemPopped = itemRead) = False from eq_false (by decide), show (itemPopped = itemsSliced) = False from eq_false (by decide), ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
    obtain ⟨⟨⟨rfl, rfl⟩, no_locals⟩, right⟩ := right
    obtain ⟨refusal, refuses, right⟩ := refused_is right
    exact pop_operates (refusal := refusal) known serves.listed at_address found type ⟨count, by rw [size]; cases given <;> simp_all [Ty.size]⟩ (by rw [code, all_alike_is right, ← no_locals]) home (serves.refuses _ _ refuses)
  all_goals
    simp only [show (itemAdded = itemPopped) = False from eq_false (by decide), show (itemSet = itemPopped) = False from eq_false (by decide), show (itemAdded = itemsSliced) = False from eq_false (by decide), show (itemSet = itemsSliced) = False from eq_false (by decide), show (itemAdded = listOwned) = False from eq_false (by decide), show (itemAdded = itemRead) = False from eq_false (by decide), show (itemSet = listOwned) = False from eq_false (by decide), show (itemSet = itemRead) = False from eq_false (by decide), show (itemSet = itemAdded) = False from eq_false (by decide), ite_false, ite_true] at right
    replace right := List.any_eq_true.mp right
    obtain ⟨owned, owner, right⟩ := right
    have owns := owns_known check installed serves known owner
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
  · obtain ⟨⟨⟨rfl, rfl⟩, locals⟩, right⟩ := right
    obtain ⟨l, empty, locals, blank⟩ := scratch_is locals
    exact add_operates known serves.listed some_item at_address found type ⟨count, size⟩ (by rw [code, all_alike_is right, ← locals]) blank home owns
  · obtain ⟨⟨⟨⟨_, rfl⟩, rfl⟩, no_locals⟩, right⟩ := right
    obtain ⟨refusal, refuses, right⟩ := refused_is right
    exact set_operates (refusal := refusal) known serves.listed some_item at_address found type ⟨count, size⟩ (by rw [code, all_alike_is right, ← no_locals]) home (serves.refuses _ _ refuses) owns

theorem closure_right (check : compiles program places entries = true) (known : places.closures.lookup key = some made) : made.right program places entries key = true := by
  simp only [compiles, Bool.and_eq_true] at check
  exact List.all_eq_true.mp check.2 _ (lookup_mem known)
theorem compiles_carries {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries)
    (serves : heap.Serves m places room) (machine : room ≠ .endless := by nofun) : Carries (program.within room) functions m heap (moduleOf program places entries) where
  machine := machine
  serves := serves
  tagged := tagged_is check serves
  unwraps := unwraps_known check installed serves
  slices item x known := by
    obtain ⟨signature, found, rfl⟩ := List.mem_map.mp known
    obtain ⟨found, gives⟩ := List.mem_filter.mp found
    obtain ⟨takes, f, member⟩ := helping_is found
    have := helps_operates check installed serves member (by simp)
    rwa [takes, of_decide_eq_true gives] at this
  operator _ _ _ known _ _ _ ends := operatorOf_is (program := program.within room) known ends
  constant _ _ known := constantOf_is (program := program.within room) known
  defined _ _ known := known
  helpers operation takes signature known := by
    simp only [moduleOf, Looked.module, looked] at known
    split at known
    rotate_left
    · cases known
    next one =>
    have helps {takes : List Ty} {signature : Signature} (known : signature ∈ (looked program entries).helping operation takes) : heap.Operates m signature.place operation takes signature.gives := by
      obtain ⟨rfl, f, member⟩ := helping_is known
      exact helps_operates check installed serves member (by simp only [List.mem_cons, List.not_mem_nil, or_false] at one; obtain ⟨one, other⟩ := one; rcases one with one | one | one | one | one | one | one | one <;> simp_all)
    rcases List.mem_append.mp known with known | known
    · exact helps known
    unfold Looked.reading at known
    split at known
    rotate_left
    · cases known
    obtain ⟨one, member, is⟩ := List.mem_filterMap.mp known
    obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp is
    have both := List.find?_some found
    simp only [decide_eq_true_eq] at both
    obtain ⟨two, other, same⟩ := List.any_eq_true.mp both.2
    simp only [decide_eq_true_eq] at same
    exact (helps member).seen both.1 (same.1 ▸ helps other) same.2
  function key signature known := by
    simp only [moduleOf, Looked.module, looked] at known
    change signature ∈ if (program.function key).isSome ∧ places.keeping key = false then (entries.filter (·.1 == key)).map (·.2.1) else [] at known
    split at known <;> try cases known
    next defined' =>
    simp only [List.mem_map, List.mem_filter, beq_iff_eq] at known
    obtain ⟨⟨key, signature, f⟩, ⟨member, rfl⟩, rfl⟩ := known
    simp only [compiles, Bool.and_eq_true] at check
    have right := List.all_eq_true.mp check.1.2 _ member
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count, _⟩ := installed _ _ _ member
    simp only [Looked.entry_right, looked] at right
    split at right
    · next other =>
      rcases other with rfl | kept
      · exact absurd defined'.1 (by simp [check.1.1.1.2])
      · rw [defined'.2] at kept; cases kept
    split at right
    · next none => rw [none] at defined'; simp at defined'
    next body defined =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at right
    obtain ⟨⟨⟨parameters, few⟩, some_values⟩, right⟩ := right
    obtain ⟨form, is, right⟩ : ∃ form, (form = body.body ∨ form = .give body.body ∨ body.parameters.Nodup ∧ form = .call key (body.parameters.map .name)) ∧ (looked program entries).reads_as places key signature f body.parameters form = true :=
      (Bool.or_eq_true_iff.mp right).elim (fun right => (Bool.or_eq_true_iff.mp right).elim (fun right => ⟨_, .inl rfl, right⟩) fun right => ⟨_, .inr (.inl rfl), right⟩) fun right => ⟨_, .inr (.inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp right).1, rfl⟩), (Bool.and_eq_true_iff.mp right).2⟩
    obtain ⟨type', after, fits, compiled⟩ := reads_as_is right
    exact ⟨address, callee, body, f.typeidx_, f.locals, f.body, takes, given, at_address, found, code, home, type, size, count, some_values, defined, parameters, few, form, type', after, is, fits, by rw [count]; exact compiled⟩
  keeping key made inner known kept mine is_mine := by
    rw [show (moduleOf program places entries).closures = places.closures from rfl] at known
    have right := closure_right check known
    simp only [Looked.closure_right, looked, kept, Bool.and_eq_true] at right
    replace right := List.all_eq_true.mp right.1 _ is_mine
    split at right <;> try cases right
    next word taken _ own f body takes is_own defined =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at right
    obtain ⟨⟨same, rfl, some_values, few, parameters, sizes, small, apart, inside⟩, right⟩ := right
    split at right <;> try cases right
    next left =>
    split at right <;> try cases right
    next read =>
    simp only [decide_eq_true_eq] at right
    obtain ⟨used, is, compiled⟩ := reads_compiled _ read
    rw [List.append_nil] at is; subst is
    obtain ⟨address, callee, takes', given, at_address, found, code, home, type, size, count, _⟩ := installed _ _ _ (List.mem_filter.mp (List.mem_of_find?_eq_some is_own)).1
    subst same
    have length : own.takes.length = taken.length + 1 := by rw [takes]; rfl
    exact ⟨taken, address, callee, body, f.typeidx_, f.locals, _, takes', given, _, takes, some_values, few, at_address, found, home, type, by omega, size, by rw [code, ← after_code_is left], defined, parameters, sizes, small, apart,
      by rw [count]; exact inside, _, _, right, by rw [count]; exact .widened _ Ty.fits_plain compiled⟩
  applied key made slot word known placed := by
    rw [show (moduleOf program places entries).closures = places.closures from rfl] at known
    have right := closure_right check known
    simp only [Looked.closure_right, looked, Bool.and_eq_true] at right
    obtain ⟨own_right, right⟩ := right
    have right := List.all_eq_true.mp right _ placed
    split at right <;> try cases right
    next kind x is_kind in_table =>
    split at right <;> try cases right
    next name signature f adapter =>
    have is := List.find?_some adapter
    obtain ⟨member, same⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some adapter)
    simp only [decide_eq_true_eq] at is
    cases beq_iff_eq.mp same
    subst is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at right
    obtain ⟨⟨typed, takes_count, gives_is, some_values, few, no_locals⟩, right⟩ := right
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count, type_known⟩ := installed _ _ _ member
    obtain ⟨type', is_type, valid⟩ := serves.kinds _ _ is_kind
    rw [typed] at type_known
    cases type_known.symm.trans is_type
    refine ⟨kind, _, address, callee, f.typeidx_, takes, given, is_kind, in_table, at_address, found, home, type_known, valid, type, by omega, by rw [size, gives_is], some_values, few, ?_⟩
    cases kept : made.kept with
    | none =>
      simp only [kept] at right own_right
      obtain ⟨⟨_, own, _⟩, own_member, agrees⟩ := List.any_eq_true.mp right
      obtain ⟨own_in, own_named⟩ := List.mem_filter.mp own_member
      cases beq_iff_eq.mp own_named
      simp only [Bool.and_eq_true, decide_eq_true_eq] at agrees
      refine ⟨own, ?_, agrees.1.1, agrees.1.2, by rw [code, all_alike_is agrees.2, ← no_locals]⟩
      simp only [moduleOf, Looked.module, looked, own_right, Places.keeping, known, kept, Option.isSome_none, and_self, ite_true, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨(_, own, _), ⟨own_in, rfl⟩, rfl⟩
    | some inner =>
      simp only [kept] at right
      obtain ⟨own, among, agrees⟩ := List.any_eq_true.mp right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at agrees
      exact ⟨own, among, agrees.1.1, agrees.1.2, by rw [code, all_alike_is agrees.2, ← no_locals]⟩

rests_on compiles_carries
end Language.Wasm
