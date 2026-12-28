exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("compiled",[
("/-- The names a counted loop's rounds know: its limit and its place. -/","""/-- A match that gives a case's place among its enum's cases: each pattern asks for a case alone, whose tag is as far after the first one's as its result says. -/
def numbers_from (cases : List (String × Shape)) (enum : String) (first : u32) : Nat → List Pattern → List Form → Bool
  | _, [], [] => true
  | n, .case word parts :: patterns, .number k :: results => k == n && parts.all (· matches .any) && (match cases.lookup word with
    | some made => made.enum == enum && made.tag.toNat == first.toNat + n && made.parts.length == parts.length
    | none => false) && numbers_from cases enum first (n + 1) patterns results
  | _, _, _ => false
/-- And no case of the enum is left out. -/
def numbers_all (cases : List (String × Shape)) (enum : String) (first : u32) (patterns : List Pattern) (results : List Form) : Bool :=
  numbers_from cases enum first 0 patterns results && decide (first.toNat + patterns.length < 2 ^ 32) &&
    cases.all fun (word, made) => made.enum != enum || patterns.any fun | .case asked _ => asked == word | _ => false
/-- The number of the case on the stack, from its tag. -/
def number_code (base : typeidx) (first : u32) : List instr := [.STRUCT_GET none base 0, .CONST (.I32 first), .BINOP (.inn .I32) (.int .SUB), widen]

/-- The names a counted loop's rounds know: its limit and its place. -/"""),
("  | loop : Compiled m size gives false (.arm","""  | numbering : Compiled m size gives false labels slots [subject] [.enum enum] one between → numbers_all m.cases enum first patterns results = true →
      Compiled m size gives last labels slots [.fits subject patterns results] [.small 32] (one ++ number_code base first) between
  | loop : Compiled m size gives false (.arm"""),
("  | narrowed _ ih |","  | numbering _ _ ih | narrowed _ ih |"),
])
edit("sound",[
("  | narrowed _ ih =>\n","""  | numbering _ all ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .fits fun {_ s1 locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨v, rfl⟩ := value.single nofun
    obtain ⟨word, made, type, address, parts, vs, rfl, rfl, known, is_enum, _, there, count, _, _⟩ := value.of_case
    obtain ⟨n, few, picked, tag⟩ := numbers_picked all (carries.serves.cases ▸ known) is_enum count
    have h := looks_ends (code := number_code _ _) (locals' := locals1) (stack' := int64 (UInt32.ofNat n).toUInt64 :: stack) (by
      have less : made.tag - _ = UInt32.ofNat n := tag
      have there0 : (.val (number (.I32 made.tag)) :: vs.map .val).toArray[(0 : u32).toNat]? = some (.val (number (.I32 made.tag))) := rfl
      simp [number_code, looks, straight, there, below32, less, widens, kind32, wide_word]) h
    have stands := widened later1.1 (UInt32.ofNat n)
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt few] at stands
    exact .inl ⟨_, _, _, _, [_], .cons (.fits give1.ends picked .number) .nil, .cons stands .nil, later1, good1, h⟩
  | narrowed _ ih =>
"""),
])
edit("compiled",[
("  | nil => exact absurd rfl h\n  | cons => simp [Language.Forms.last]\n","""  | nil => exact absurd rfl h
  | cons => simp [Language.Forms.last]

/-- Patterns of any parts hold nothing. -/
theorem any_held : ∀ {patterns : List Pattern} {parts : List Value}, patterns.all (· matches .any) = true → parts.length = patterns.length → Pattern.allHeld patterns parts = some []
  | [], [], _, _ => rfl
  | pattern :: patterns, part :: parts, all, size => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    have rest := any_held all.2 (Nat.succ.inj size)
    cases pattern <;> simp at all
    simp [Pattern.allHeld, Pattern.held, rest]
theorem numbers_from_picked {cases : List (String × Shape)} {enum word : String} {first : u32} {made : Shape} {parts : List Value} (known : cases.lookup word = some made) (count : parts.length = made.parts.length) :
    ∀ {patterns : List Pattern} {results : List Form} {n : Nat}, numbers_from cases enum first n patterns results = true → (patterns.any fun | .case asked _ => asked == word | _ => false) = true →
      ∃ k, k < n + patterns.length ∧ Language.Forms.chosen patterns results (.case word parts) = some ([], .number (k : Nat)) ∧ made.tag.toNat = first.toNat + k
  | [], _, _, _, there => by cases there
  | pattern :: patterns, results, n, all, there => by
    unfold numbers_from at all
    split at all <;> try cases all
    · next same _ => cases same
    next asked wanted patterns' k results' same =>
    cases same
    simp only [Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨⟨⟨rfl, any⟩, tagged⟩, more⟩ := all
    by_cases is : asked = word
    · subst is
      rw [known] at tagged
      simp only [Bool.and_eq_true, beq_iff_eq] at tagged
      refine ⟨n, by simp, ?_, tagged.1.2⟩
      simp [Language.Forms.chosen, Pattern.held, any_held any (count.trans tagged.2)]
    · obtain ⟨k, few, picked, tag⟩ := numbers_from_picked known count more (by simpa [is] using there)
      refine ⟨k, by simp only [List.length_cons]; omega, ?_, tag⟩
      simp [Language.Forms.chosen, Pattern.held, Ne.symm is, picked]
theorem numbers_picked {cases : List (String × Shape)} {enum word : String} {first : u32} {made : Shape} {parts : List Value} {patterns : List Pattern} {results : List Form} (all : numbers_all cases enum first patterns results = true)
    (known : cases.lookup word = some made) (is_enum : made.enum = enum) (count : parts.length = made.parts.length) :
    ∃ k : Nat, k < 2 ^ 32 ∧ Language.Forms.chosen patterns results (.case word parts) = some ([], .number k) ∧ made.tag - first = UInt32.ofNat k := by
  simp only [numbers_all, Bool.and_eq_true, decide_eq_true_eq] at all
  obtain ⟨⟨from_, few⟩, every⟩ := all
  have there := List.all_eq_true.mp every _ (lookup_mem known)
  simp only [is_enum, bne_self_eq_false, Bool.false_or] at there
  obtain ⟨k, less, picked, tag⟩ := numbers_from_picked known count from_ there
  refine ⟨k, by omega, picked, UInt32.toNat_inj.mp ?_⟩
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega
"""),
])
edit("checks",[
("          | none => none\n        else none\n      | _ => none\n    | [.loop condition body]","""          | none => none
        else none
      | some ([.enum enum], between, .STRUCT_GET none _ 0 :: .CONST (.I32 first) :: rest) =>
        if numbers_all m.cases enum first patterns results = true then (after_code [.BINOP (.inn .I32) (.int .SUB), widen] rest).map fun rest => ([.small 32], between, rest) else none
      | _ => none
    | [.loop condition body]"""),
("      · exact .fits first_is is.1 is.2.1 is.2.2 stand all types (.inr same)\n","""      · exact .fits first_is is.1 is.2.1 is.2.2 stand all types (.inr same)
      next inner =>
      split at h <;> try cases h
      next all =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, tail, same⟩ := h
      cases same
      obtain ⟨first, rfl, first_is⟩ := ih inner
      rw [after_code_is tail]
      exact ⟨first ++ number_code _ _, by simp [number_code], .numbering first_is all⟩
"""),
])
