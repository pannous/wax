from edit import edits
edits("wasm/checks.lean",
("exact ⟨table_place _ _ ++ [_, _], by simp, .plain","exact ⟨table_place _ _ ++ [_, _], (List.append_assoc ..).symm, .plain"),
("by rw [code, ← all_alike_is right.2, ← no_locals]","by rw [code, all_alike_is right.2, ← no_locals]"),
("by rw [code, ← all_alike_is same, ← no_locals]","by rw [code, all_alike_is same, ← no_locals]"),
)
