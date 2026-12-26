exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("compiled",[("  | helped _ _ ih | counted _ ih |","  | narrowed _ ih | crossed _ _ ih | helped _ _ ih | counted _ ih |")])
edit("sound",[("  | helped _ known ih =>\n","""  | narrowed _ ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then (fun stop => stop) fun {_ _ locals1 _ _} give1 stand1 later1 good1 h => ?_
    cases stand1 with | cons value none =>
    cases none
    obtain ⟨word, rfl, is⟩ := value.is_word
    exact .inl ⟨_, _, _, _, [_], give1, .cons (.narrow is) .nil, later1, good1, looks_ends (code := [narrow]) (locals' := locals1) (stack' := number (.I32 word.toUInt32) :: stack) (by simp [looks, narrows, kind64, narrow_word]) h⟩
  | crossed _ known ih =>
    intro pins d state s locals stack rest final outcome low ready good h
    rw [List.append_assoc] at h
    refine (ih low ready good h).then .prim fun {state1 s1 locals1 values _} give1 stand1 later1 good1 h => ?_
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    rcases crosses (state := state1) carries.serves.toFinds later1.1 good1.objects.outside known stand1 h with much | ⟨world', s2, calm, outside, ⟨value, vs2, is, stands, h⟩ | ⟨⟨why, is⟩, rfl, rfl⟩⟩
    · rw [said_on_machine carries.machine fits] at much; cases much
    · refine .inl ⟨_, s2, locals1, _, vs2, .cons (.prim (outcome := .value value) give1 (same.trans is) (by simp)) .nil, stands.all, later1.trans calm.later, ⟨good1.size_is, good1.objects.calm calm outside, ?_⟩, h⟩
      intro name place type known
      obtain ⟨value, v, read, more⟩ := good1.holds_later calm.later name place type known
      exact ⟨value, v, read, more⟩
    · exact .inr (.inl ⟨_, s2, locals1, _, (Language.Forms.Ends.prim (outcome := .stopped why) give1 (same.trans is) (by simp)).stops (by simp), later1.trans calm.later, rfl, .falls .stopped (good1.objects.calm calm outside)⟩)
  | helped _ known ih =>
""")])
edit("checks",[("/-- One form read with its code, the forms in it by `self`,","""/-- Ints read with their code, of each the lower half. -/
def reads_narrow (self : Slots → List Form → List instr → Option Read) : Slots → List Form → List instr → Option (Slots × List instr)
  | slots, [], code => some (slots, code)
  | slots, form :: forms, code => match self slots [form] code with
    | some ([type], between, .CVTOP (.inn .I32) (.inn .I64) .WRAP :: rest) => if type.plain = .int then reads_narrow self between forms rest else none
    | _ => none

/-- One form read with its code, the forms in it by `self`,"""),
("    | [.prim operation forms], code => match own false labels slots forms code, rowOf operation with\n","""    | [.prim operation forms], code => match m.crossing operation forms.length with
      | some (type, crossing) => match reads_narrow (own false labels) slots forms code with
        | some (after, rest) => (after_code crossing rest).map fun rest => ([type], after, rest)
        | none => none
      | none => match own false labels slots forms code, rowOf operation with
"""),
("theorem reads_one_compiled (own_ih","""theorem reads_narrow_is {self : Bool → List Label → Slots → List Form → List instr → Option Read} (ih : Reads m size gives self) : ∀ {forms slots code after rest}, reads_narrow (self false labels) slots forms code = some (after, rest) →
    ∃ used, code = used ++ rest ∧ Compiled m size gives false labels slots forms (List.replicate forms.length .narrow) used after
  | [], _, _, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | form :: forms, _, _, _, _, h => by
    unfold reads_narrow at h
    split at h <;> try cases h
    next read =>
    split at h <;> try cases h
    next plain =>
    obtain ⟨first, rfl, first_is⟩ := ih read
    have first_is := first_is.fitted Ty.plain Ty.fits_plain
    rw [List.map_cons, plain] at first_is
    obtain ⟨used, rfl, compiled⟩ := reads_narrow_is ih h
    cases forms with
    | nil => cases h; exact ⟨first ++ [narrow], by simp, .narrowed first_is⟩
    | cons next forms => exact ⟨(first ++ [narrow]) ++ used, by simp, .cons (.narrowed first_is) compiled⟩
theorem reads_one_compiled (own_ih"""),
("""    · split at h <;> try cases h
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at h <;> cases h
        next is =>
        subst is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first ++ [_], by simp, .helped""","""    · split at h
      · next known =>
        split at h <;> try cases h
        next inner =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨rest, tail, same⟩ := h
        cases same
        obtain ⟨first, rfl, first_is⟩ := reads_narrow_is own_ih inner
        rw [after_code_is tail]
        exact ⟨first ++ _, by simp, .crossed first_is known⟩
      split at h <;> try cases h
      · next inner _ =>
        split at h <;> try cases h
        next known =>
        split at h <;> cases h
        next is =>
        subst is
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first ++ [_], by simp, .helped"""),
])
