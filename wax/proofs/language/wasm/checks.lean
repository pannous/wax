/- Reads the forms and the code of one function together and says which code stands for which form; what it accepts is
   `Compiled`, so a run of the kernel on a real function is the proof that it was compiled right. -/
import sound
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

/-- One form read with its code, the forms in it by `self`; none where the code is another. -/
def reads_one (m : Module) (size : Nat) (gives : Ty) (self : Bool → List Label → Slots → List Form → List instr → Option Read)
    (last : Bool) (labels : List Label) (slots : Slots) (forms : List Form) (code : List instr) : Option Read :=
    match forms, code with
    | [], code => some ([], slots, code)
    | form :: next :: forms, code =>
      match self false labels slots [form] code with
      | some ([type], between, code) => match self false labels between (next :: forms) code with
        | some (types, after, code) => some (type :: types, after, code)
        | none => none
      | _ => none
    | [.number n], .CONST (.I64 word) :: rest => if word.toBitVec.toInt = n ∧ Small n then some ([.int], slots, rest) else none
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
    | [.set key value], code => match self false labels slots [value] code with
      | some ([type], after, .LOCAL_TEE place :: rest) =>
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
    | [.count key limit body], code => match self false labels slots [limit] code with
      | some ([.int], between, .LOCAL_SET limit_place :: .CONST (.I64 zero) :: .LOCAL_TEE place :: .DROP :: .BLOCK (._RESULT none) [.LOOP (._RESULT none) inside] :: rest) =>
        let known := counting between key limit_place place
        if zero = 0 ∧ between.takes (limitOf key) limit_place size .int ∧ Slots.takes ((limitOf key, limit_place, .int) :: between) key place size .int ∧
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
    | [.prim "raise_text" forms], code => match self false labels slots forms code with
      | some ([.text], after, .CALL place :: rest) => if m.raise = some place then some ([.never], after, rest) else none
      | _ => none
    | [.prim "text.equal" forms], code => match self false labels slots forms code with
      | some ([.text, .text], after, .CALL place :: rest) => if m.equal = some place then some ([.truth], after, rest) else none
      | _ => none
    | [.prim operation forms], code => match self false labels slots forms code, rowOf operation with
      | some ([.int, .int], after, .LOCAL_SET r :: .LOCAL_SET l :: a :: b :: c :: .LOCAL_SET o :: rest), some row =>
        if after.unused l ∧ after.unused r ∧ after.unused o ∧ (l.toNat < size ∧ r.toNat < size ∧ o.toNat < size) ∧ (l ≠ r ∧ l ≠ o ∧ r ≠ o) then
          match after_row row l r o (m.slow row) (.LOCAL_SET r :: .LOCAL_SET l :: a :: b :: c :: .LOCAL_SET o :: rest) with
          | some rest => some ([row.ty], after, rest)
          | none => none
        else none
      | _, _ => none
    | [.call key forms], code => match m.constant key, forms, m.operator key with
      | some form, [], _ => match self false labels slots [form] code with
        | some ([type], after, rest) => if after = slots then some ([type], slots, rest) else none
        | _ => none
      | _, forms, some (operation, count) => match self false labels slots [.prim operation forms] code with
        | some ([type], after, rest) => if count = forms.length then some ([type], after, rest) else none
        | _ => none
      | _, forms, _ => match self false labels slots forms code, m.functions key with
        | some (types, after, .CALL place :: rest), some signature =>
          if types = signature.takes ∧ place = signature.place then some ([signature.gives], after, rest) else none
        | some (types, after, .RETURN_CALL place :: rest), some signature =>
          if last = true ∧ types = signature.takes ∧ place = signature.place ∧ signature.gives = gives then some ([.never], after, rest) else none
        | _, _ => none
    | _, _ => none

def reads (m : Module) (size : Nat) (gives : Ty) : Nat → Bool → List Label → Slots → List Form → List instr → Option Read
  | 0, _, _, _, _, _ => none
  | fuel + 1, last, labels, slots, forms, code => (reads_one m size gives (reads m size gives fuel) last labels slots forms code).map past_end

/-- What this reads is compiled. -/
def Reads (m : Module) (size : Nat) (gives : Ty) (self : Bool → List Label → Slots → List Form → List instr → Option Read) : Prop :=
  ∀ {last labels slots forms code types after rest}, self last labels slots forms code = some (types, after, rest) →
    ∃ used, code = used ++ rest ∧ Compiled m size gives last labels slots forms types used after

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

theorem reads_one_compiled (ih : Reads m size gives self) : Reads m size gives (reads_one m size gives self) := by
    intro last labels slots forms code types after rest h
    unfold reads_one at h
    split at h
    · cases h; exact ⟨[], rfl, .nil⟩
    · split at h <;> try cases h
      next one =>
      split at h <;> cases h
      next two =>
      obtain ⟨first, rfl, first_is⟩ := ih one
      obtain ⟨next, rfl, next_is⟩ := ih two
      exact ⟨_, (List.append_assoc ..).symm, .cons first_is next_is⟩
    · split at h <;> cases h
      next is => exact ⟨[_], rfl, .number is.1 is.2⟩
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
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .set first_is is.1 is.2.1 is.2.2.1 is.2.2.2⟩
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
      obtain ⟨rfl, limit_takes, place_takes, alone⟩ := is
      obtain ⟨-, -, -, _, _, round⟩ := reads_round_is read
      obtain ⟨one, rfl, one_is⟩ := ih inner
      obtain ⟨other, same, other_is⟩ := ih round
      rw [after_code_is head, same]
      exact ⟨one ++ count_code _ _ (other ++ (dropped _ ++ [.BR 0])), by simp [count_code], .count one_is limit_takes place_takes other_is alone⟩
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
      exact ⟨first ++ [_], by simp, .equal first_is⟩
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
      next inner known =>
      split at h <;> try cases h
      next is =>
      split at h <;> cases h
      next left =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      rw [after_row_is left]
      exact ⟨first ++ row_code _ _ _ _ _, by simp, .row first_is known is.1 is.2.1 is.2.2.1 is.2.2.2.1 is.2.2.2.2⟩
    · split at h
      · next known =>
        split at h <;> try cases h
        next inner =>
        split at h <;> cases h
        next same =>
        subst same
        obtain ⟨first, rfl, first_is⟩ := ih inner
        exact ⟨first, rfl, .constant known first_is⟩
      · next known _ =>
        split at h <;> try cases h
        next inner =>
        split at h <;> cases h
        next same =>
        subst same
        obtain ⟨first, rfl, first_is⟩ := ih inner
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
    simp only [reads, Option.map_eq_some_iff] at h
    obtain ⟨read, one, is⟩ := h
    unfold past_end at is
    split at is
    · cases is
      obtain ⟨used, rfl, compiled⟩ := reads_one_compiled ih one
      exact ⟨used ++ [.UNREACHABLE], by simp, .dead compiled⟩
    · subst is; exact reads_one_compiled ih one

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

def moduleOf (program : Program) (places : Places) (entries : List Entry) : Module where
  toPlaces := places
  functions key := (entries.lookup key).map (·.1)
  operator := operatorOf program
  constant := constantOf program

/-- One function's forms and its code read together to their ends. -/
def Entry.right (program : Program) (m : Module) : Entry → Bool
  | (key, signature, f) => match program.function key with
    | none => false
    | some body => body.parameters.length == signature.takes.length && signature.takes.length < 2 ^ 32 && signature.takes.all (· != .nothing) &&
      match reads m (signature.takes.length + f.locals.length) signature.gives 1000 true [] (entered 0 body.parameters signature.takes) [body.body] f.body with
      | some ([type], _, []) => decide (signature.gives.or_never type)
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
  apart (·.tag) places.cases && (apart (·.tag) places.classes && entries.all (Entry.right program (moduleOf program places entries)))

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

theorem compiles_carries {heap : Heap functions} (check : compiles program places entries = true) (installed : Installed functions m entries)
    (serves : heap.Serves m places) : Carries program functions m heap (moduleOf program places entries) where
  serves := serves
  tagged _ _ _ _ one other same := by
    rw [← serves.cases] at one other
    exact apart_tags (Bool.and_eq_true .. ▸ check : _ ∧ _).1 one other same
  named _ _ _ _ one other same := by
    simp only [compiles, Bool.and_eq_true] at check
    rw [← serves.classes] at one other
    exact apart_tags check.2.1 one other same
  operator _ _ known := operatorOf_is known
  constant _ _ known := constantOf_is known
  function key signature known := by
    simp only [moduleOf, Option.map_eq_some_iff] at known
    obtain ⟨⟨_, f⟩, found, rfl⟩ := known
    have member := found_in found
    simp only [compiles, Bool.and_eq_true] at check
    have right := List.all_eq_true.mp check.2.2 _ member
    obtain ⟨address, callee, takes, given, at_address, found, code, home, type, size, count⟩ := installed _ _ _ member
    simp only [Entry.right] at right
    split at right
    · simp at right
    next body defined =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at right
    obtain ⟨⟨⟨parameters, few⟩, some_values⟩, right⟩ := right
    split at right <;> try simp at right
    next one after read =>
    obtain ⟨used, same, compiled⟩ := reads_compiled _ read
    rw [List.append_nil] at same; subst same
    exact ⟨address, callee, body, f.typeidx_, f.locals, f.body, takes, given, at_address, found, code, home, type, size, count, some_values, defined, parameters, few, one, after, right, by rw [count]; exact compiled⟩

rests_on compiles_carries
end Language.Wasm
