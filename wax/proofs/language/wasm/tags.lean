/- The function that tells whether two cases of an enum are one, where no case of theirs has parts: it does what the forms' operation says. -/
import helpers
namespace Language.Wasm
open _root_.Wasm Language.Words Language.Host
open Language.Forms (Value State)
variable [Hosted] {functions : Array funcinst} {heap : Heap functions}
set_option linter.unusedSectionVars false

/-- What compares the parts of one case, whose tag this is. -/
def parts_block (root : typeidx) (block : u32 × List instr) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none root 0, .CONST (.I32 block.1), .RELOP (.inn .I32) (.int .EQ), .IF (._RESULT none) block.2 []]
/-- The function's code: it says no where the tags differ, and else compares the parts by the case. -/
def tags_code (root : typeidx) (blocks : List (u32 × List instr)) : List instr :=
  [.LOCAL_GET 0, .STRUCT_GET none root 0, .LOCAL_GET 1, .STRUCT_GET none root 0, .RELOP (.inn .I32) (.int .EQ), .TESTOP (.inn .I32) .EQZ, .IF (._RESULT none) [.CONST (.I32 0), .RETURN] []] ++
    (blocks.flatMap (parts_block root) ++ [.CONST (.I32 1)])

/-- The code read as such: each tag it asks for and what it does then. -/
def blocks_read (root : typeidx) : List instr → Option (List (u32 × List instr))
  | [.CONST (.I32 yes)] => if yes = 1 then some [] else none
  | .LOCAL_GET subject :: .STRUCT_GET none base field :: .CONST (.I32 tag) :: .RELOP (.inn .I32) (.int .EQ) :: .IF (._RESULT none) code [] :: rest =>
    if subject = 0 ∧ base = root ∧ field = 0 then (blocks_read root rest).map ((tag, code) :: ·) else none
  | _ => none
def tags_read (root : typeidx) (code : List instr) : Option (List (u32 × List instr)) := (after_code (tags_code root [] |>.take 7) code).bind (blocks_read root)
theorem blocks_read_is {root : typeidx} {code : List instr} {blocks : List (u32 × List instr)} (h : blocks_read root code = some blocks) : code = blocks.flatMap (parts_block root) ++ [.CONST (.I32 1)] := by
  fun_induction blocks_read root code generalizing blocks <;> try cases h
  · subst_vars; rfl
  · next is ih =>
    obtain ⟨rfl, rfl, rfl⟩ := is
    obtain ⟨more, read, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ih read]; rfl
theorem tags_read_is {root : typeidx} {code : List instr} {blocks : List (u32 × List instr)} (h : tags_read root code = some blocks) : code = tags_code root blocks := by
  obtain ⟨rest, after, read⟩ := Option.bind_eq_some_iff.mp h
  rw [after_code_is after, blocks_read_is read]; rfl

/-- The comparisons of parts are passed over by a case whose tag is none of theirs. -/
theorem blocks_passed {s : store} {m : moduleinst} {locals : Locals} (at_ : locals[0]? = some (some (.ref (.REF_STRUCT_ADDR address)))) (there : s.STRUCTS[address]? = some ⟨type, fields⟩) {own : u32} (first : fields[0]? = some (.val (number (.I32 own)))) :
    ∀ {blocks : List (u32 × List instr)}, (∀ block ∈ blocks, block.1 ≠ own) → Within d (s, ⟨locals, m⟩) (pushed []) (blocks.flatMap (parts_block root) ++ rest) after outcome → Within d (s, ⟨locals, m⟩) (pushed []) rest after outcome
  | [], _, h => h
  | block :: blocks, other, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    have unlike : ¬ own = block.1 := (other block (List.mem_cons_self ..)).symm
    have h := looks_ends (locals' := locals) (stack' := [number (.I32 0)]) (code := (parts_block root block).take 4) (rest := .IF (._RESULT none) block.2 [] :: _) (by
      looking [parts_block, at_, there, first, unlike, boolToU32]) h
    obtain ⟨between, inside, given, body, leaves, h⟩ := choice_ends h
    obtain ⟨rfl, rfl⟩ := ends_done (by simpa using body)
    cases leaves
    exact blocks_passed at_ there first (fun block member => other block (List.mem_cons_of_mem _ member)) (by simpa using h)

/-- The function whose code this is does the operation on the cases of two enums that have no parts. -/
theorem tags_operates {m : moduleinst} {callee : funcinst} (tagged : heap.Tagged) (at_address : m.FUNCS[x.toNat]? = some address) (found : functions[address]? = some callee)
    (typed : expanddt callee.TYPE = some (.FUNC takes gives)) (sizes : takes.length = 2 ∧ gives.length = 1) (code : callee.CODE = .wasm ⟨place, [], tags_code root blocks⟩) (home : callee.MODULE = m)
    (plain : ∀ word made, heap.cases.lookup word = some made → made.enum = one ∨ made.enum = other → made.parts = [] ∧ ∀ block ∈ blocks, block.1 ≠ made.tag) :
    heap.Operates m x "tag_equal" [.enum one, .enum other] .truth := by
  subst home
  refine ⟨address, at_address, fun {d s own under values vs type rest after outcome state} ready objects stands h => .inr ?_⟩
  cases stands with | cons first more =>
  cases more with | cons second none =>
  cases none
  obtain ⟨v, rfl⟩ := first.single (by nofun)
  obtain ⟨w, rfl⟩ := second.single (by nofun)
  obtain ⟨a, made, kind, at_a, parts, vs, rfl, rfl, known, enum, type_is, there, parts_count, -, -⟩ := first.of_case
  obtain ⟨b, made', kind', at_b, parts', vs', rfl, rfl, known', enum', type_is', there', parts_count', -, -⟩ := second.of_case
  obtain ⟨none, apart⟩ := plain _ _ known (.inl enum)
  obtain ⟨none', -⟩ := plain _ _ known' (.inr enum')
  rw [none] at parts_count; rw [none'] at parts_count'
  cases List.length_eq_zero_iff.mp parts_count
  cases List.length_eq_zero_iff.mp parts_count'
  have does : state.operate "tag_equal" [.case a [], .case b []] = (state, .value (.truth (a = b))) := rfl
  have same : (made.tag == made'.tag) = decide (a = b) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨tagged _ _ _ _ known known', fun e => by subst e; cases known.symm.trans known'; rfl⟩
  obtain ⟨lower, between, inside, less, body, fallen, gone, _⟩ := reference_ends (arguments := [.ref (.REF_STRUCT_ADDR at_a), .ref (.REF_STRUCT_ADDR at_b)]) (by rw [heap.functions_kept ready]; exact found) typed code sizes.1.symm (by simpa [pushed] using h)
  let locals : Locals := #[some (.ref (.REF_STRUCT_ADDR at_a)), some (.ref (.REF_STRUCT_ADDR at_b))]
  have body : Within lower (s, ⟨locals, callee.MODULE⟩) (pushed []) ((tags_code root blocks).take 6 ++ (tags_code root blocks).drop 6) between inside := by
    simpa [locals, tags_code] using body
  have body := looks_ends (locals' := locals) (stack' := [number (.I32 (boolToU32 (!decide (a = b))))]) (by
    rw [← same]; looking [tags_code, locals, there, there', boolToU32]
    split <;> rfl) body
  obtain ⟨mid, ending, given, chosen, leaves, body⟩ := choice_ends body
  refine ⟨s, .same ready, by rw [does]; exact objects, .inl ⟨.truth (a = b), [number (.I32 (boolToU32 (a = b)))], by rw [does], .truth, ?_⟩⟩
  by_cases equal : a = b
  · simp only [equal, decide_true, Bool.not_true] at chosen
    obtain ⟨rfl, rfl⟩ := ends_done (by simpa [boolToU32] using chosen)
    cases leaves
    have body := blocks_passed (locals := locals) rfl there (by simp) (fun block member => apart block member) (by simpa using body)
    have body := straight_ends (stack' := [number (.I32 1)]) (locals' := locals) (code := [.CONST (.I32 1)]) (rest := []) rfl body
    obtain ⟨rfl, rfl⟩ := ends_done body
    have := (gone [number (.I32 1)] sizes.2.symm (.inl rfl)).higher (Nat.le_of_lt less)
    simpa [equal, boolToU32] using this
  · simp only [equal, decide_false, Bool.not_false] at chosen
    have chosen := straight_ends (stack := []) (stack' := [number (.I32 0)]) (locals' := locals) (code := [.CONST (.I32 0)]) (rest := [.RETURN]) rfl (by simpa [boolToU32] using chosen)
    obtain ⟨rfl, rfl⟩ := ends_returned chosen
    cases leaves
    obtain ⟨rfl, rfl⟩ := ends_returned (rest := _) (one_more (stack := []) (by simpa using body))
    have := (gone [number (.I32 0)] sizes.2.symm (.inr ⟨[], rfl⟩)).higher (Nat.le_of_lt less)
    simpa [equal, boolToU32] using this
rests_on tags_operates
end Language.Wasm
