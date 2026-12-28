from edit import edits
edits("wasm/decoded.lean",
("""if inner.isNone then some [] else do
        let own ← f.body.findSome? fun | .CALL own => some own | _ => none
        return [(key, ⟨own, .function kind :: takes, gives⟩, ← body own)]""","""match inner with
        | none => some []
        | some _ => ((f.body.findSome? fun | .CALL own => some own | _ => none).bind fun own => (body own).map fun g => [(key, ⟨own, .function kind :: takes, gives⟩, g)])"""),
)
