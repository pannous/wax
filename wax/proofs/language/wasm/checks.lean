/- Reads the forms and the code of one function together and says which code stands for which form; what it accepts is
   `Compiled`, so a run of the kernel on a real function is the proof that it was compiled right. -/
import sound
import helpers
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Form Pattern Program limitOf)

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
/-- The type of a choice between two arms: one that never ends takes the other's. -/
def Ty.joined (yes no : Ty) : Ty := if yes = .never then no else yes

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

/-- Code that never goes on ends in an `unreachable`. -/
def past_end : Read → Read
  | ([.never], after, .UNREACHABLE :: rest) => ([.never], after, rest)
  | read => read

/-- What the choices of a match's arms leave; a match of one arm has none. -/
def choice_of (m : Places) (of : Ty) (place : localidx) (patterns : List Pattern) (code : List instr) : Option (Option valtype) := match patterns with
  | pattern :: _ :: _ => match (tested m pattern of [.LOCAL_GET place]).bind (after_code · code) with
    | some (.IF (._RESULT result) _ _ :: _) => some result
    | _ => none
  | _ => some none

/-- A match's arms read with their code, each result by `self`: their types and the code left. -/
def reads_arms (m : Places) (size : Nat) (self : List Label → Slots → List Form → List instr → Option Read) (subject : localidx) (of : Ty) (result : Option valtype) (slots : Slots) :
    List String → List Label → List Pattern → List Form → List instr → Option (List Ty × List instr)
  | taken, labels, [pattern], [form], code => match opened m.cases size subject pattern of [.LOCAL_GET subject] slots code with
    | some (inside, code) => match self labels inside [form] code with
      | some ([type], _, rest) => if covers m.cases taken pattern of = true then some ([type], rest) else none
      | _ => none
    | none => none
  | taken, labels, pattern :: patterns, form :: forms, code => match tested m pattern of [.LOCAL_GET subject] with
    | some test => match after_code test code with
      | some (.IF (._RESULT made) code others :: rest) => match opened m.cases size subject pattern of [.LOCAL_GET subject] slots code with
        | some (inside, code) => match self (.arm :: labels) inside [form] code, reads_arms m size self subject of result slots (takes_all m.cases pattern ++ taken) (.arm :: labels) patterns forms others with
          | some ([type], _, []), some (types, []) => if made = result then some (type :: types, rest) else none
          | _, _ => none
        | none => none
      | _ => none
    | none => none
  | _, _, _, _, _ => none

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
/-- Read as ints of any size. -/
def plain (read : Read) : Read := (read.1.map Ty.plain, read.2)

/-- One form read with its code, the forms in it by `self`, by `own` where the size of an int counts; none where the code is another. -/
def reads_one (m : Module) (size : Nat) (gives : Ty) (own self : Bool → List Label → Slots → List Form → List instr → Option Read)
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
    | [.text t], .GLOBAL_GET x :: rest => if m.texts.lookup t = some x then some ([.text], slots, rest) else none
    | [.case word forms], .GLOBAL_GET x :: rest => match m.cases.lookup word, forms.mapM literal with
      | some made, some parts => if m.built.lookup (word, parts) = some x then some ([.enum made.enum], slots, rest) else none
      | _, _ => none
    | [.case word forms], .CONST (.I32 tag) :: code => match m.cases.lookup word, self false labels slots forms code with
      | some made, some (types, after, .STRUCT_NEW place :: rest) =>
        if tag = made.tag ∧ types = made.parts ∧ place = made.place ∧ ∀ type ∈ made.parts, type ≠ .nothing then some ([.enum made.enum], after, rest) else none
      | _, _ => none
    | [.record word fields forms], .CONST (.I32 tag) :: code => match m.classes.lookup word, self false labels slots forms code with
      | some made, some (types, after, .STRUCT_NEW place :: rest) =>
        if fields = made.fields ∧ made.fields.Nodup ∧ made.fields.length = made.parts.length ∧ tag = made.tag ∧ types = made.parts ∧ place = made.place ∧ ∀ type ∈ made.parts, type ≠ .nothing then
          some ([.record word], after, rest) else none
      | _, _ => none
    | [.get subject field], code => match self false labels slots [subject] code with
      | some ([.record word], after, .STRUCT_GET none place at_ :: rest) => match m.classes.lookup word with
        | some made => match made.fields.idxOf? field with
          | some i => match made.fields[i]?, made.parts[i]? with
            | some name, some type => if name = field ∧ place = made.place ∧ at_ = UInt32.ofNat (i + 1) then some ([type], after, rest) else none
            | _, _ => none
          | none => none
        | none => none
      | _ => none
    | [.put subject field value], code => match self false labels slots [subject, value] code with
      | some ([.record word, given], after, .STRUCT_SET place at_ :: rest) => match m.classes.lookup word with
        | some made => match made.fields.idxOf? field with
          | some i => match made.fields[i]?, made.parts[i]? with
            | some name, some type => if name = field ∧ made.fields.Nodup ∧ type = given ∧ type ≠ .nothing ∧ place = made.place ∧ at_ = UInt32.ofNat (i + 1) then some ([.nothing], after, rest) else none
            | _, _ => none
          | none => none
        | none => none
      | _ => none
    | [.truth yes], .CONST (.I32 word) :: rest => if word = boolToU32 yes then some ([.truth], slots, rest) else none
    | [.nothing], code => some ([.nothing], slots, code)
    | [.name key], .LOCAL_GET x :: rest => match slots.lookup key with
      | some (place, type) => if x = place then some ([type], slots, rest) else none
      | none => none
    | [.set key value], code => match own false labels slots [value] code with
      | some ([one], after, .LOCAL_TEE place :: rest) =>
        let type := m.sized key one
        if type ≠ .nothing ∧ after.free place key ∧ place.toNat < size ∧ (after.lookup key = none ∨ after.lookup key = some (place, type)) then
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
        match self last (.arm :: labels) between [yes] one, self last (.arm :: labels) between [no] other with
        | some ([yes_type], _, []), some ([no_type], _, []) =>
          let type := yes_type.joined no_type
          if type.or_never yes_type ∧ type.or_never no_type ∧ (type = .never ∨ result.toList.length = type.size) then some ([type], between, rest) else none
        | _, _ => none
      | _ => none
    | [.fits subject patterns results], code => match self false labels slots [subject] code with
      | some ([of], between, .LOCAL_SET place :: code) =>
        if of ≠ .nothing ∧ between.unused place ∧ place.toNat < size then
          match choice_of m.toPlaces of place patterns code with
          | some result => match reads_arms m.toPlaces size (self last) place of result between [] labels patterns results code with
            | some (types, rest) =>
              let type := types.foldr Ty.joined .never
              if (∀ one ∈ types, type.or_never one) ∧ (type = .never ∨ patterns.length = 1 ∨ result.toList.length = type.size) then some ([type], between, rest) else none
            | none => none
          | none => none
        else none
      | _ => none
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
    | [.give value], code => match self true labels slots [value] code with
      | some ([.never], after, rest) => some ([.never], after, rest)
      | some ([type], after, .RETURN :: rest) => if gives = type then some ([.never], after, rest) else none
      | _ => none
    | [.prim "i64.eq" forms], code => match self false labels slots forms code with
      | some ([.int, .int], after, .RELOP (.inn .I64) (.int .EQ) :: rest) => some ([.truth], after, rest)
      | _ => none
    | [.prim "i64.ne" forms], code => match self false labels slots forms code with
      | some ([.int, .int], after, .RELOP (.inn .I64) (.int .NE) :: rest) => some ([.truth], after, rest)
      | _ => none
    | [.prim "raise_text" forms], code => match self false labels slots forms code with
      | some ([.text], after, .CALL place :: rest) => if m.raise = some place then some ([.never], after, rest) else none
      | _ => none
    | [.prim "text.equal" forms], code => match self false labels slots forms code with
      | some ([.text, .text], after, .CALL place :: rest) => if m.equal = some place then some ([.truth], after, rest) else none
      | _ => none
    | [.prim "list_count" [subject]], code => match self false labels slots [subject] code with
      | some ([.list _], after, .STRUCT_GET none _ 0 :: .CVTOP (.inn .I64) (.inn .I32) (.EXTEND .U) :: rest) => some ([.small 32], after, rest)
      | _ => none
    | [.listed forms], .CONST (.I32 n) :: code => match self false labels slots forms code with
      | some (types, after, .ARRAY_NEW_FIXED x n' :: .CONST (.I32 0) :: .CONST (.I32 0) :: .STRUCT_NEW place :: rest) => match m.lists.find? (·.2.place = place) with
        | some (item, _) => match m.lists.lookup item with
          | some made => if item ≠ .nothing ∧ n.toNat = forms.length ∧ types = List.replicate forms.length item ∧ x = made.items ∧ n' = n ∧ place = made.place then some ([.list item], after, rest) else none
          | none => none
        | none => none
      | _ => none
    | [.prim operation forms], code => match own false labels slots forms code, rowOf operation with
      | some (types, after, .CALL place :: rest), none => match m.helpers operation (types.map Ty.plain) with
        | some signature => if place = signature.place then some ([signature.gives], after, rest) else none
        | none => none
      | some (types, after, .LOCAL_SET r :: .LOCAL_SET l :: a :: b :: c :: .LOCAL_SET o :: rest), some row =>
        if types.map Ty.plain = [.int, .int] ∧ after.unused l ∧ after.unused r ∧ after.unused o ∧ (l.toNat < size ∧ r.toNat < size ∧ o.toNat < size) ∧ (l ≠ r ∧ l ≠ o ∧ r ≠ o) then
          match after_row row l r o (m.slow row) (.LOCAL_SET r :: .LOCAL_SET l :: a :: b :: c :: .LOCAL_SET o :: rest) with
          | some rest => some ([row.ty], after, rest)
          | none => none
        else none
      | some ([.small one, .small other], after, machine :: rest), some row => match row.bare one other with
        | some type => (after_code [row.machine] (machine :: rest)).map fun rest => ([type], after, rest)
        | none => none
      | _, _ => none
    | [.call key forms], code => match m.constant key, forms, m.operator key with
      | some form, [], _ => match own false labels slots [form] code with
        | some ([type], after, rest) => if after = slots then some ([type], slots, rest) else none
        | _ => none
      | _, forms, some (operation, count) => match own false labels slots [.prim operation forms] code with
        | some ([type], after, rest) => if count = forms.length then some ([type], after, rest) else none
        | _ => none
      | _, forms, _ => match self false labels slots forms code, m.functions key with
        | some (types, after, .CALL place :: rest), some signature =>
          if types = signature.takes ∧ place = signature.place then some ([signature.gives], after, rest) else none
        | some (types, after, .RETURN_CALL place :: rest), some signature =>
          if last = true ∧ types = signature.takes ∧ place = signature.place ∧ signature.gives = gives then some ([.never], after, rest) else none
        | _, _ => none
    | _, _ => none

/-- The constant this code computes once and keeps, its number that of these forms. -/
def keeping (m : Module) (fuel : Nat) (forms : List Form) (code : List instr) : Option (Keep × Form × List instr × List instr) := match forms, code with
  | [form], .GLOBAL_GET filled :: .IF (._RESULT (some (.numtype (.inn .I64)))) [.GLOBAL_GET held] inside :: rest => match m.kept.find? (·.filled = filled) with
    | some keep => if keep.held = held ∧ keep.filled = filled ∧ numbered m fuel form = some keep.value then some (keep, form, inside, rest) else none
    | none => none
  | _, _ => none
theorem keeping_is (h : keeping m fuel forms code = some (keep, form, inside, rest)) : forms = [form] ∧ keep ∈ m.kept ∧ numbered m fuel form = some keep.value ∧
    code = [.GLOBAL_GET keep.filled, .IF (._RESULT (some (.numtype (.inn .I64)))) [.GLOBAL_GET keep.held] inside] ++ rest := by
  unfold keeping at h
  split at h <;> try cases h
  split at h <;> try cases h
  next found =>
  split at h <;> cases h
  next is => obtain ⟨rfl, rfl, number⟩ := is; exact ⟨rfl, List.mem_of_find?_eq_some found, number, rfl⟩

def reads (m : Module) (size : Nat) (gives : Ty) : Nat → Bool → List Label → Slots → List Form → List instr → Option Read
  | 0, _, _, _, _, _ => none
  | fuel + 1, last, labels, slots, forms, code => match keeping m fuel forms code with
    | some (keep, form, inside, rest) => match (reads m size gives fuel false (.arm :: labels) slots [form] inside).map plain with
      | some ([.int], _, [.GLOBAL_SET held, .CONST (.I32 1), .GLOBAL_SET filled, .GLOBAL_GET again]) => if held = keep.held ∧ filled = keep.filled ∧ again = keep.held then some ([.int], slots, rest) else none
      | _ => none
    | none => (reads_one m size gives (reads m size gives fuel) (fun last labels slots forms code => (reads m size gives fuel last labels slots forms code).map plain) last labels slots forms code).map past_end

/-- What this reads is compiled. -/
def Reads (m : Module) (size : Nat) (gives : Ty) (self : Bool → List Label → Slots → List Form → List instr → Option Read) : Prop :=
  ∀ {last labels slots forms code types after rest}, self last labels slots forms code = some (types, after, rest) →
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots forms types used after

theorem Reads.plain (h : Reads m size gives own) : Reads m size gives fun last labels slots forms code => (own last labels slots forms code).map Wasm.plain := by
  intro _ _ _ _ _ _ _ _ read
  simp only [Option.map_eq_some_iff] at read
  obtain ⟨⟨types, after, rest⟩, read, is⟩ := read
  cases is
  obtain ⟨used, same, compiled⟩ := h read
  exact ⟨used, same, .fitted _ Ty.fits_plain compiled⟩

theorem sized (type : Ty) : ∃ result : Option valtype, result.toList.length = type.size := by
  cases type <;> first | exact ⟨none, rfl⟩ | exact ⟨some (.numtype (.inn .I32)), rfl⟩

/-- The one arm of a match is chosen without a choice, so it says nothing of what one leaves. -/
theorem Arms.lone {result : Option valtype} (h : Arms m size subject of result slots taken labels patterns arms code) (one : patterns.length = 1) (other : Option valtype) :
    Arms m size subject of other slots taken labels patterns arms code := by
  cases h with
  | last opens all same => exact .last opens all same
  | arm _ _ _ more => cases more <;> simp at one

theorem reads_arms_compiled {result : Option valtype} {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) :
    ∀ {patterns forms taken labels code types rest}, reads_arms m.toPlaces size (self last) subject of result slots taken labels patterns forms code = some (types, rest) →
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
      next inner =>
      split at h <;> cases h
      next all =>
      obtain ⟨used, rfl, compiled⟩ := ih inner
      obtain ⟨binds, rfl, again⟩ := opened_splits _ opens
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
      obtain ⟨used, same, compiled⟩ := ih inner
      obtain ⟨arms, used', same', rfl, rfl, stand, all⟩ := more others
      rw [List.append_nil] at same same'; subst same same'
      exact ⟨⟨_, _, _, _, _, _⟩ :: arms, _, by rw [after_code_is head, List.append_assoc]; rfl, rfl, rfl, .arm test opens rfl stand, by simpa using ⟨compiled, all⟩⟩
    · cases h

set_option maxHeartbeats 1000000 in
theorem reads_one_compiled (own_ih : Reads m size gives own) (ih : Reads m size gives self) : Reads m size gives (reads_one m size gives own self) := by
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
    · split at h <;> cases h
      next is => exact ⟨[_], rfl, .text is⟩
    · split at h <;> try cases h
      next known parts =>
      split at h <;> cases h
      next is => exact ⟨[_], rfl, .built known parts is⟩
    · split at h <;> try cases h
      next known inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, rfl, rfl, some_values⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨_ :: (first ++ [_]), by simp, .made known some_values first_is⟩
    · split at h <;> try cases h
      next known inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, apart, sizes, rfl, rfl, rfl, some_values⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨_ :: (first ++ [_]), by simp, .record known apart sizes some_values first_is⟩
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
      obtain ⟨rfl, apart, rfl, some_value, rfl, rfl⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .put first_is known apart field_is type_is some_value⟩
    · split at h <;> cases h
      next is => subst is; exact ⟨[_], rfl, .truth⟩
    · cases h; exact ⟨[], rfl, .nothing⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => subst is; exact ⟨[_], rfl, .name known⟩
    · split at h <;> try cases h
      next inner =>
      dsimp only at h
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := own_ih inner
      exact ⟨first ++ [_], by simp, .set (.fitted _ Module.sized_fits first_is) is.1 is.2.1 is.2.2.1 is.2.2.2⟩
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
      obtain ⟨one, same, one_is⟩ := ih yes
      obtain ⟨other, same', other_is⟩ := ih no
      rw [List.append_nil] at same same'; subst same same'
      exact ⟨first ++ [_], by simp, .choose first_is one_is other_is is.1 is.2.1 is.2.2⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      next is =>
      split at h <;> try cases h
      split at h <;> try cases h
      next read =>
      dsimp only at h
      generalize List.foldr _ _ _ = type at h
      split at h <;> cases h
      next fits =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      obtain ⟨arms, used, rfl, rfl, rfl, stand, all⟩ := reads_arms_compiled ih read
      have types : ∀ arm ∈ arms, type.or_never arm.type := fun arm member => fits.1 _ (List.mem_map_of_mem member)
      refine ⟨_, (List.append_assoc first (_ :: used) _).symm, ?_⟩
      rcases fits.2 with never | one | same
      · exact .fits first_is is.1 is.2.1 is.2.2 stand all types (.inl never)
      · obtain ⟨other, same⟩ := sized type
        exact .fits first_is is.1 is.2.1 is.2.2 (stand.lone one other) all types (.inr same)
      · exact .fits first_is is.1 is.2.1 is.2.2 stand all types (.inr same)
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
      exact ⟨one ++ count_code _ _ (other ++ (dropped _ ++ [.BR 0])), by simp [count_code], .count (.fitted _ Module.sized_fits one_is) some_number limit_takes place_takes other_is alone⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => exact ⟨[_], rfl, .leave known is.1 is.2⟩
    · split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is => exact ⟨[_], rfl, .again known is.1 is.2⟩
    · split at h <;> try cases h
      · next inner =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first, rfl, .handed first_is⟩
      · next inner =>
        split at h <;> cases h
        next is =>
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .give first_is (.inl is.symm)⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .equal false first_is⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .equal true first_is⟩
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
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_, _], by rw [List.append_assoc]; rfl, .counted first_is⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> try cases h
      split at h <;> try cases h
      next known =>
      split at h <;> cases h
      next is =>
      obtain ⟨some_item, size, rfl, rfl, rfl, rfl⟩ := is
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨_ :: (first ++ [_, _, _, _]), by simp, .listed known some_item size first_is⟩
    · split at h <;> try cases h
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at h <;> cases h
        next is =>
        subst is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first ++ [_], by simp, .helped (.fitted _ Ty.fits_plain first_is) known⟩
      · next inner known =>
        split at h <;> try cases h
        next is =>
        split at h <;> cases h
        next left =>
        obtain ⟨types, l_unused, r_unused, o_unused, sizes, apart⟩ := is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        rw [after_row_is left]
        exact ⟨first ++ row_code _ _ _ _ _, by simp, .row (types ▸ .fitted _ Ty.fits_plain first_is) known l_unused r_unused o_unused sizes apart⟩
      next inner known =>
      split at h <;> try cases h
      next none_fails =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, head, is⟩ := h
      cases is
      obtain ⟨first, rfl, first_is⟩ := own_ih inner
      rw [after_code_is head]
      exact ⟨first ++ [_], by simp, .bare first_is known none_fails⟩
    · split at h
      · next known =>
        split at h <;> try cases h
        next inner =>
        split at h <;> cases h
        next same =>
        subst same
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first, rfl, .constant known first_is⟩
      · next known _ =>
        split at h <;> try cases h
        next inner =>
        split at h <;> cases h
        next same =>
        subst same
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first, rfl, .word known first_is⟩
      split at h <;> try cases h
      · next inner known =>
        split at h <;> cases h
        next is =>
        obtain ⟨rfl, rfl⟩ := is
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .call first_is known⟩
      · next inner known =>
        split at h <;> cases h
        next is =>
        obtain ⟨rfl, rfl, rfl, same⟩ := is
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first ++ [_], by simp, .hand first_is known same⟩
    · cases h

theorem reads_compiled : ∀ fuel, Reads m size gives (reads m size gives fuel) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro last labels slots forms code types after rest h
    unfold reads at h
    split at h
    · next keeps =>
      obtain ⟨rfl, member, number, rfl⟩ := keeping_is keeps
      split at h <;> try cases h
      next read =>
      split at h <;> cases h
      next is =>
      obtain ⟨rfl, rfl, rfl⟩ := is
      obtain ⟨used, rfl, compiled⟩ := ih.plain read
      exact ⟨_, rfl, .kept member number compiled⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨read, one, is⟩ := h
    unfold past_end at is
    split at is
    · cases is
      obtain ⟨used, rfl, compiled⟩ := reads_one_compiled ih ih.plain one
      exact ⟨used ++ [.UNREACHABLE], by simp, .dead compiled⟩
    · subst is; exact reads_one_compiled ih ih.plain one

/-! ### A module's functions at once -/

/-- A function that is one operation on its parameters in turn, and their number. -/
def operatorOf (program : Program) (key : String) : Option (String × Nat) := match program.function key with
  | some ⟨_, parameters, .prim operation forms⟩ =>
    if parameters.Nodup ∧ forms.length = parameters.length ∧ (parameters.zip forms).all (fun (name, form) => named form == some name) then some (operation, parameters.length) else none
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
theorem operatorOf_is (h : operatorOf program key = some operation) : ∃ name parameters, parameters.Nodup ∧ parameters.length = operation.2 ∧
    program.function key = some ⟨name, parameters, .prim operation.1 (parameters.map .name)⟩ := by
  unfold operatorOf at h
  split at h <;> try cases h
  next found =>
  split at h <;> cases h
  next is => exact ⟨_, _, is.1, rfl, by rw [found, all_named is.2.1 is.2.2]⟩

/-- A function of no parameters that is one literal. -/
def constantOf (program : Program) (key : String) : Option Form := match program.function key with
  | some ⟨_, [], form⟩ => match form with
    | .number _ | .truth _ | .text _ => some form
    | _ => none
  | _ => none
theorem constantOf_is (h : constantOf program key = some form) :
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

/-- The module's function that does something with values of these types. -/
def helping (entries : List Entry) (operation : String) (takes : List Ty) : Option Signature := (entries.find? fun (name, signature, _) => name = operation ∧ signature.takes = takes).map (·.2.1)
theorem helping_is {entries : List Entry} (h : helping entries operation takes = some signature) : signature.takes = takes ∧ ∃ f, (operation, signature, f) ∈ entries := by
  simp only [helping, Option.map_eq_some_iff] at h
  obtain ⟨⟨name, _, f⟩, found, rfl⟩ := h
  have is := List.find?_some found
  simp only [decide_eq_true_eq] at is
  obtain ⟨rfl, rfl⟩ := is
  exact ⟨rfl, f, List.mem_of_find?_eq_some found⟩

abbrev itemRead : String := "list_item"
abbrev itemAdded : String := "list_add"
abbrev itemSet : String := "list_set"
/-- What gives a list an array of its own: no operation of the forms, but what those that write to a list call. -/
abbrev listOwned : String := "list_owned"

def moduleOf (program : Program) (places : Places) (entries : List Entry) : Module where
  toPlaces := places
  functions key := if (program.function key).isSome then (entries.lookup key).map (·.1) else none
  helpers operation takes := if operation ∈ [itemRead, itemAdded, itemSet] then helping entries operation takes else none
  operator := operatorOf program
  constant := constantOf program

def scratch : List local_ → Bool | [l] => (default_val l.t).isSome | _ => false
theorem scratch_is {locals : List local_} (h : scratch locals = true) : ∃ l empty, locals = [l] ∧ default_val l.t = some empty := by
  unfold scratch at h; split at h
  · exact ⟨_, _, rfl, (Option.isSome_iff_exists.mp h).choose_spec⟩
  · cases h

/-- The type of the place's check: the struct every list is one of. -/
def baseOf : List instr → typeidx | _ :: _ :: .STRUCT_GET none base _ :: _ => base | _ => 0
/-- A function that does an operation on lists has the code that does it. -/
def helps (places : Places) (entries : List Entry) (operation : String) (signature : Signature) (f : func) : Bool := match signature.takes with
  | .list item :: more => match places.lists.lookup item with
    | some made => item != .nothing && item != .never &&
      if operation = listOwned then more == [] && signature.gives == .nothing && scratch f.locals && all_alike (owned_code made) f.body
      else if operation = itemRead then more == [.int] && signature.gives == item && f.locals.isEmpty && match places.refusal with
        | some refusal => all_alike (item_code made (baseOf f.body) refusal) f.body
        | none => false
      else match helping entries listOwned [.list item] with
      | none => false
      | some owned => if operation = itemAdded then more == [item] && signature.gives == .nothing && scratch f.locals && all_alike (add_code made owned.place) f.body
        else operation == itemSet && more == [.int, item] && signature.gives == .nothing && f.locals.isEmpty && match places.refusal with
          | some refusal => all_alike (set_code made (baseOf f.body) owned.place refusal) f.body
          | none => false
    | none => false
  | _ => false

/-- One function's forms and its code read together to their ends. -/
def Entry.right (program : Program) (places : Places) (entries : List Entry) : Entry → Bool
  | (key, signature, f) => match program.function key with
    | none => helps places entries key signature f
    | some body => body.parameters.length == signature.takes.length && signature.takes.length < 2 ^ 32 && signature.takes.all (· != .nothing) &&
      match reads (moduleOf program places entries) (signature.takes.length + f.locals.length) signature.gives 1000 true [] (entered 0 body.parameters signature.takes) [body.body] f.body with
      | some ([type], _, []) => decide (signature.gives.or_never type.plain)
      | _ => false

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
  [itemRead, itemAdded, itemSet, listOwned].all (fun key => (program.function key).isNone) && apart (·.tag) places.cases && entries.all (Entry.right program places entries)

/-- The functions stand in a store as the module declares them. -/
def Installed (functions : Array funcinst) (m : moduleinst) (entries : List Entry) : Prop :=
  ∀ key signature f, (key, signature, f) ∈ entries → ∃ address callee takes gives, m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧
    callee.CODE = .wasm f ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length

theorem found_in {entries : List (String × α)} (h : entries.lookup key = some entry) : (key, entry) ∈ entries := by
  induction entries with
  | nil => cases h
  | cons first entries ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem undefined_helpers (check : compiles program places entries = true) : ∀ key ∈ [itemRead, itemAdded, itemSet, listOwned], program.function key = none := fun key member => by
  simp only [compiles, Bool.and_eq_true] at check
  simpa using List.all_eq_true.mp check.1.1 key member
/-- What an entry that is no function of the program is checked for. -/
theorem helps_known (check : compiles program places entries = true) (installed : Installed functions m entries) (member : (key, signature, f) ∈ entries) (undefined : program.function key = none) :
    helps places entries key signature f = true ∧ ∃ address callee takes gives, m.FUNCS[signature.place.toNat]? = some address ∧ functions[address]? = some callee ∧
      callee.CODE = .wasm f ∧ callee.MODULE = m ∧ expanddt callee.TYPE = some (.FUNC takes gives) ∧ gives.length = signature.gives.size ∧ takes.length = signature.takes.length := by
  simp only [compiles, Bool.and_eq_true] at check
  have right := List.all_eq_true.mp check.2 _ member
  simp only [Entry.right, undefined] at right
  exact ⟨right, installed _ _ _ member⟩

theorem owns_known {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries) (serves : heap.Serves m places) (undefined : program.function listOwned = none)
    (known : heap.lists.lookup item = some made) (owned : helping entries listOwned [.list item] = some signature) : heap.Owns m signature.place item := by
  obtain ⟨takes_is, f, member⟩ := helping_is owned
  obtain ⟨right, address, callee, takes, gives, at_address, found, code, home, type, size, count⟩ := helps_known check installed member undefined
  simp only [helps, takes_is, serves.lists, known, ite_true, Bool.and_eq_true, beq_iff_eq] at right
  obtain ⟨_, ⟨⟨_, gives_is⟩, locals⟩, same⟩ := right
  obtain ⟨l, empty, locals, blank⟩ := scratch_is locals
  rw [takes_is] at count
  rw [gives_is] at size
  match takes, gives, count, size with
  | [one], [], _, _ => exact owned_owns known serves.listed at_address found type (by rw [code, all_alike_is same, ← locals]) blank home

theorem helps_operates {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries) (serves : heap.Serves m places)
    (undefined : ∀ key ∈ [itemRead, itemAdded, itemSet, listOwned], program.function key = none)
    (member : (operation, signature, f) ∈ entries) (one : operation = itemRead ∨ operation = itemAdded ∨ operation = itemSet) : heap.Operates m signature.place operation signature.takes signature.gives := by
  obtain ⟨right, address, callee, takes, gives, at_address, found, code, home, type, size, count⟩ := helps_known check installed member (undefined _ (by rcases one with rfl | rfl | rfl <;> simp))
  obtain ⟨place, takes_are, given⟩ := signature
  unfold helps at right
  split at right <;> try cases right
  next item more is =>
  simp only at is size count at_address
  subst is
  split at right <;> try cases right
  next made known =>
  simp only [Bool.and_eq_true, bne_iff_ne] at right
  obtain ⟨⟨some_item, real⟩, right⟩ := right
  rw [serves.lists] at known
  rcases one with rfl | rfl | rfl
  · simp only [show (itemRead = listOwned) = False from eq_false (by decide), ite_false, ite_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
    obtain ⟨⟨⟨rfl, rfl⟩, no_locals⟩, right⟩ := right
    split at right <;> try cases right
    next refusal refuses =>
    exact item_operates (refusal := refusal) known at_address found type ⟨count, by rw [size]; cases given <;> simp_all [Ty.size]⟩ (by rw [code, all_alike_is right, ← no_locals]) home (serves.refuses _ refuses)
  all_goals
    simp only [show (itemAdded = listOwned) = False from eq_false (by decide), show (itemAdded = itemRead) = False from eq_false (by decide), show (itemSet = listOwned) = False from eq_false (by decide), show (itemSet = itemRead) = False from eq_false (by decide), show (itemSet = itemAdded) = False from eq_false (by decide), ite_false, ite_true] at right
    split at right <;> try cases right
    rename_i owned owner
    have owns := owns_known check installed serves (undefined _ (by simp)) known owner
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at right
  · obtain ⟨⟨⟨rfl, rfl⟩, locals⟩, right⟩ := right
    obtain ⟨l, empty, locals, blank⟩ := scratch_is locals
    exact add_operates known serves.listed some_item at_address found type ⟨count, size⟩ (by rw [code, all_alike_is right, ← locals]) blank home owns
  · obtain ⟨⟨⟨⟨_, rfl⟩, rfl⟩, no_locals⟩, right⟩ := right
    split at right <;> try cases right
    next refusal refuses =>
    exact set_operates (refusal := refusal) known serves.listed some_item at_address found type ⟨count, size⟩ (by rw [code, all_alike_is right, ← no_locals]) home (serves.refuses _ refuses) owns

theorem compiles_carries {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries)
    (serves : heap.Serves m places) : Carries program.within functions m heap (moduleOf program places entries) where
  machine := rfl
  serves := serves
  tagged _ _ _ _ one other same := by
    rw [← serves.cases] at one other
    simp only [compiles, Bool.and_eq_true] at check
    exact apart_tags check.1.2 one other same
  operator _ _ known := operatorOf_is (program := program) known
  constant _ _ known := constantOf_is (program := program.within) known
  helpers operation takes signature known := by
    simp only [moduleOf] at known
    split at known <;> try cases known
    next one =>
    obtain ⟨rfl, f, member⟩ := helping_is known
    exact helps_operates check installed serves (undefined_helpers check) member (by simp only [List.mem_cons, List.not_mem_nil, or_false] at one; exact one)
  function key signature known := by
    simp only [moduleOf] at known
    split at known <;> try cases known
    next defined' =>
    simp only [Option.map_eq_some_iff] at known
    obtain ⟨⟨_, f⟩, found, rfl⟩ := known
    have member := found_in found
    simp only [compiles, Bool.and_eq_true] at check
    have right := List.all_eq_true.mp check.2 _ member
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count⟩ := installed _ _ _ member
    simp only [Entry.right] at right
    split at right
    · next none => rw [none] at defined'; cases defined'
    next body defined =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at right
    obtain ⟨⟨⟨parameters, few⟩, some_values⟩, right⟩ := right
    split at right <;> try simp at right
    next one after read =>
    obtain ⟨used, same, compiled⟩ := reads_compiled _ read
    rw [List.append_nil] at same; subst same
    exact ⟨address, callee, body, f.typeidx_, f.locals, f.body, takes, given, at_address, found, code, home, type, size, count, some_values, defined, parameters, few, one.plain, after, right, by rw [count]; exact .fitted _ Ty.fits_plain compiled⟩

rests_on compiles_carries
end Language.Wasm
