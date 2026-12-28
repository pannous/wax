from edit import edits
edits("wasm/checks.lean",
("""    · cases h; exact ⟨[], rfl, .nothing⟩
""","""    · split at h
      · split at h <;> cases h
        next known => exact ⟨[_], rfl, .absent known⟩
      · cases h; exact ⟨[], rfl, .nothing⟩
    · cases h; exact ⟨[], rfl, .nothing⟩
    · split at h <;> try cases h
      next inner =>
      split at h <;> cases h
      next is =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .boxed first_is is.1 is.2⟩
    · split at h <;> cases h
      next inner =>
      obtain ⟨first, rfl, first_is⟩ := ih inner
      exact ⟨first ++ [_], by simp, .missing first_is⟩
    · split at h <;> try cases h
      · next inner =>
        split at h <;> cases h
        next known =>
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first ++ [_, _], by simp, .opened first_is known⟩
      · next always inner =>
        split at h <;> cases h
        next some_value =>
        obtain ⟨first, rfl, first_is⟩ := own_ih inner
        exact ⟨first, rfl, .there first_is some_value fun item same => always item _ _ (same ▸ inner)⟩
"""))
edits("wasm/decoded.lean",
('''  | name => if name.startsWith "(" then some (.function name) else''','''  | name => if name.startsWith "(" then some (.function name) else if name.endsWith "?" then (typeNamed cases classes (name.dropEnd 1).toString).map .optional else'''),
("/-- What a module puts into its table. -/","""/-- The struct that holds one value of a type where it may be missing. -/
def boxesOf (m : module_) : List (Ty × typeidx) := [(Ty.int, numtype.inn .I64), (.truth, .inn .I32)].filterMap fun (item, held) =>
  let boxes := (m.types.flatMap fun ⟨.REC members⟩ => members).zipIdx.filterMap fun
    | (.SUB _ _ (.STRUCT [.mk _ (.valtype one)]), place) => if one = .numtype held then some (UInt32.ofNat place) else none | _ => none
  ((boxes.find? fun box => m.funcs.any fun f => (seek (fun | .REF_AS_NON_NULL :: .STRUCT_GET none x 0 :: _ | .REF_NULL (.typeuse (._IDX x)) :: _ => if x = box then some () else none | _ => none) f.body).isSome)).map (item, ·)
/-- What a module puts into its table. -/"""),
("tabledOf m, [], ((rootOf","tabledOf m, [], boxesOf m, ((rootOf"),
("toExpr places.kinds, toExpr places.root]","toExpr places.kinds, toExpr places.boxes, toExpr places.root]"),
)
