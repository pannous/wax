from edit import edits
edits("wasm/sound.lean",
("Stands.absent.all, .refl ready, good","Stands.absent.all, .same ready, good"),
("(Language.Forms.Ends.prim give1 (same.trans rfl) (by simp)).stops (by simp), later1, rfl, .falls .stopped good1.objects⟩)\n    | boxed","(Language.Forms.Ends.prim (outcome := .stopped \"a value that is missing\") give1 (same.trans rfl) (by simp)).stops (by simp), later1, rfl, .falls .stopped good1.objects⟩)\n    | boxed"),
)
edits("wasm/checks.lean",
("""    | [.nothing], code => some ([.nothing], slots, code)
""","""    | [.nothing], .REF_NULL null :: rest => match m.boxes.find? (fun (_, box) => null = .typeuse (._IDX box)) with
      | some (item, _) => match m.boxes.lookup item with
        | some _ => some ([.optional item], slots, rest)
        | none => none
      | none => some ([.nothing], slots, .REF_NULL null :: rest)
    | [.nothing], code => some ([.nothing], slots, code)
    | [.prim "box" [form]], code => match self false labels slots [form] code with
      | some ([item], after, .STRUCT_NEW box :: rest) => if m.boxes.lookup item = some box ∧ (item = .int ∨ item = .truth) then some ([.optional item], after, rest) else none
      | _ => none
    | [.prim "ref.is_null" [form]], code => match self false labels slots [form] code with
      | some ([.optional _], after, .REF_IS_NULL :: rest) => some ([.truth], after, rest)
      | _ => none
    | [.prim "optional_value" [form]], code => match own false labels slots [form] code with
      | some ([.optional item], after, .REF_AS_NON_NULL :: .STRUCT_GET none box 0 :: rest) => if m.boxes.lookup item = some box then some ([item], after, rest) else none
      | some ([.optional _], _, _) => none
      | some ([type], after, rest) => if type ≠ .nothing then some ([type], after, rest) else none
      | _ => none
"""),
("""    · split at h <;> cases h
      next is => exact ⟨[_], rfl, .text is⟩
""","""    · split at h <;> cases h
      next is => exact ⟨[_], rfl, .text is⟩
"""),
)
