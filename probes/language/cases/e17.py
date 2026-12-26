from edit import edits
edits("wasm/checks.lean",
("      · next head none_kept =>\n","      · next null _ _ head none_kept =>\n"),
("exact ⟨table_place _ _ ++ [_, _], (List.append_assoc ..).symm, .plain","exact ⟨table_place _ _ ++ [.REF_NULL null, _], (List.append_assoc ..).symm, .plain"),
)
