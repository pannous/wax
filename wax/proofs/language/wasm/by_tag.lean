/- A function that asks for a case's tag, one tag after the other, and gives a text for each: the name of the case. -/
import sieves
namespace Language.Wasm
open _root_.Wasm Language.Words
open Language.Forms (Value State Form Pattern)
variable [Hosted] {functions : Array funcinst} {heap : Heap functions}
set_option linter.unusedSectionVars false

/-- What is done for one case, whose tag this is. -/
def tag_block (place : localidx) (root : typeidx) (block : u32 × List instr) : List instr :=
  [.LOCAL_GET place, .STRUCT_GET none root 0, .CONST (.I32 block.1), .RELOP (.inn .I32) (.int .EQ), .IF (._RESULT none) block.2 []]

/-- The code read as such blocks up to one that is none: each tag it asks for and what it does then. -/
def tag_blocks (place : localidx) (root : typeidx) : List instr → List (u32 × List instr) × List instr
  | .LOCAL_GET subject :: .STRUCT_GET none base 0 :: .CONST (.I32 tag) :: .RELOP (.inn .I32) (.int .EQ) :: .IF (._RESULT none) code [] :: rest =>
    if subject = place ∧ base = root then let (blocks, left) := tag_blocks place root rest; ((tag, code) :: blocks, left)
    else ([], .LOCAL_GET subject :: .STRUCT_GET none base 0 :: .CONST (.I32 tag) :: .RELOP (.inn .I32) (.int .EQ) :: .IF (._RESULT none) code [] :: rest)
  | code => ([], code)
theorem tag_blocks_is (place : localidx) (root : typeidx) (code : List instr) : code = (tag_blocks place root code).1.flatMap (tag_block place root) ++ (tag_blocks place root code).2 := by
  fun_induction tag_blocks place root code with
  | case1 _ _ _ _ _ is _ _ same ih => obtain ⟨rfl, rfl⟩ := is; rw [same] at ih; rw [List.flatMap_cons, List.append_assoc, ← ih]; rfl
  | case2 => rfl
  | case3 => rfl

/-- Blocks are passed over by a case whose tag is none of theirs. -/
theorem blocks_passed {s : store} {m : moduleinst} {locals : Locals} {place : localidx} {stack : List val} (at_ : locals[place.toNat]? = some (some (.ref (.REF_STRUCT_ADDR address)))) (there : s.STRUCTS[address]? = some ⟨type, fields⟩) {own : u32} (first : fields[0]? = some (.val (number (.I32 own)))) :
    ∀ {blocks : List (u32 × List instr)}, (∀ block ∈ blocks, block.1 ≠ own) → Within d (s, ⟨locals, m⟩) (pushed stack) (blocks.flatMap (tag_block place root) ++ rest) after outcome → Within d (s, ⟨locals, m⟩) (pushed stack) rest after outcome
  | [], _, h => h
  | block :: blocks, other, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    have unlike : ¬ own = block.1 := (other block (List.mem_cons_self ..)).symm
    have h := looks_ends (locals' := locals) (stack' := number (.I32 0) :: stack) (code := (tag_block place root block).take 4) (rest := .IF (._RESULT none) block.2 [] :: _) (by
      looking [tag_block, at_, there, first, unlike, boolToU32]) h
    obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
    obtain ⟨rfl, rfl⟩ := ends_done (by simpa using body)
    cases leaves
    exact blocks_passed at_ there first (fun block member => other block (List.mem_cons_of_mem _ member)) (by simpa using h)

/-- Patterns of any parts hold nothing. -/
theorem any_held : ∀ {patterns : List Pattern} {parts : List Value}, patterns.all (· matches .any) = true → parts.length = patterns.length → Pattern.allHeld patterns parts = some []
  | [], [], _, _ => rfl
  | pattern :: patterns, part :: parts, all, size => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    have rest := any_held all.2 (Nat.succ.inj size)
    cases pattern <;> simp at all
    simp [Pattern.allHeld, Pattern.held, rest]

/-- The text a match of cases alone gives this case, whatever its parts are. -/
def told_of (word : String) (parts : Nat) : List Pattern → List Form → Option String
  | .case asked wanted :: patterns, .text t :: results => if asked = word then (if wanted.all (· matches .any) && wanted.length == parts then some t else none) else told_of word parts patterns results
  | _, _ => none
theorem told_picked {word : String} {parts : List Value} : ∀ {patterns : List Pattern} {results : List Form}, told_of word parts.length patterns results = some t → Language.Forms.chosen patterns results (.case word parts) = some ([], .text t)
  | patterns, results, is => by
    unfold told_of at is
    split at is <;> try cases is
    split at is
    · next same =>
      split at is <;> cases is
      next any =>
      simp only [Bool.and_eq_true, beq_iff_eq] at any
      simp [Language.Forms.chosen, Pattern.held, same, any_held any.1 any.2.symm]
    · next other => simp [Language.Forms.chosen, Pattern.held, Ne.symm other, told_picked is]

/-- For every case of the enum the first block with its tag gives the text that the match gives it. -/
def Tells (m : Sieving) (enum : String) (blocks : List (u32 × List instr)) (patterns : List Pattern) (results : List Form) : Prop :=
  ∀ word made, m.cases.lookup word = some made → made.enum = enum → ∃ t block called code, told_of word made.parts.length patterns results = some t ∧ blocks.find? (·.1 == made.tag) = some block ∧
    letters { m with called } t = some code ∧ block.2 = code ++ [.RETURN]

theorem tells_ends {places : Sieving} {m : moduleinst} {s : Memory} {locals : Locals} {place : localidx} {stack : List val} (serves : heap.Serves m places.toPlaces room) (tells : Tells places enum blocks patterns results) (ready : heap.ready s)
    (at_ : locals[place.toNat]? = some (some v)) (stands : Stands heap s (.enum enum) value [v]) (h : Within d (s, ⟨locals, m⟩) (pushed stack) (blocks.flatMap (tag_block place root) ++ rest) after outcome) :
    ∃ (s' : Memory) (t : String) (w : val), heap.Quiet s s' ∧ Language.Forms.chosen patterns results value = some ([], .text t) ∧ heap.text s' w t ∧ after = (s'.tostore, ⟨locals, m⟩) ∧ outcome = .returned (pushed (w :: stack)) := by
  obtain ⟨word, made, type, address, parts, vs, rfl, rfl, known, is_enum, _, there, count, _, _⟩ := stands.of_case
  obtain ⟨t, block, called, code, told, found, is, body_is⟩ := tells word made (serves.cases ▸ known) is_enum
  obtain ⟨tag, before_, after_, rfl, others⟩ := List.find?_eq_some_iff_append.mp found
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
  have h := blocks_passed (own := made.tag) at_ there (by simp) (fun block member => by simpa using others block member) h
  have tag : made.tag = block.1 := (beq_iff_eq.mp tag).symm
  have h := looks_ends (locals' := locals) (stack' := number (.I32 1) :: stack) (code := (tag_block place root block).take 4) (rest := .IF (._RESULT none) block.2 [] :: _) (by
    looking [tag_block, at_, there, tag, boolToU32]) h
  obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
  obtain ⟨s', w, quiet, text, body⟩ := letters_end (m := { places with called }) (stack := []) (instance_ := m) serves is ready (by simpa [body_is] using body)
  obtain ⟨rfl, rfl⟩ := ends_returned body
  cases leaves
  obtain ⟨rfl, rfl⟩ := ends_returned (rest := _) (one_more (stack := stack) (by simpa using h))
  exact ⟨s', t, w, quiet, told_picked (count ▸ told), text, rfl, rfl⟩
rests_on tells_ends
end Language.Wasm
