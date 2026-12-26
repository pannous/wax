from edit import edits
p="wasm/decoded.lean"
edits(p,
("      let more ← if inner","      let more : List Entry ← if inner"),
("(chosen.flatMap (·.2.2)).eraseDups)","chosen.flatMap (·.2.2))"),
("""filterMap fun (_, slot, x, f) => do
      let inner""","""filterMap fun (_, slot, x, f) => (do
      let inner"""),
("(kind, ⟨takes, gives, f.typeidx_⟩), handed :: more)) : Option _).getD []","(kind, ⟨takes, gives, f.typeidx_⟩), handed :: more) : Option ((String × Closure) × (String × Kind) × List Entry))) : Option (List ((String × Closure) × (String × Kind) × List Entry))).getD []"),
)
