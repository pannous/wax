from edit import edits
edits("wasm/patterns.lean",
("""  cases stands with | boxed _ _ _ plain inner => rcases plain with rfl | rfl <;> cases inner
  | case known' _ _ count =>
  cases known.symm.trans known'
  simp only [Pattern.held, ite_true]
  exact all_any_hold""","""  cases stands with
  | boxed _ _ _ plain inner => rcases plain with rfl | rfl <;> cases inner
  | case known' _ _ count =>
    cases known.symm.trans known'
    simp only [Pattern.held, ite_true]
    exact all_any_hold"""))
