from pathlib import Path
def sub(name, pairs):
    p = Path(name); t = p.read_text()
    for a, b in pairs:
        assert t.count(a) == 1, (name, t.count(a), a[:80]); t = t.replace(a, b)
    p.write_text(t)
sub("staying.lean", [("theorem Stays.rest (h", "theorem Stays.last (h"), ("List.mem_append, if_true, Bool.false_eq_true, if_false]", "List.mem_append, ite_true, Bool.false_eq_true, ite_false]")])
sub("uncovering.lean", [("import positive\n", "import positive\nimport staying\n"),
 ("Each objects (Binding objects) entered l ∧ Held objects rest y\ntheorem opened_made", "Each objects (Binding objects) entered l ∧ Held objects rest y ∧\n  ∀ some_, Closed (typedBy types') some_ → Inside some_ term → Stays some_ entered rest\ntheorem opened_made"),
 ("binds, hrest⟩\n    have onto", "binds, hrest, stays⟩\n    have onto"),
 ("hrest.seen last.sees⟩\n", "hrest.seen last.sees, fun some_ closed inside => ?_⟩\n"),
 ("  | _ =>\n    first\n", """    · have inner := parts (Inside.within inside (closed.sooner (since2.then all).extends) computes.2.2).1
      exact ⟨inner.1, (stays (or_this some_ id) ((closed.adds inner.1 (all.extends known)).sooner last.extends) inner.2.read)⟩
  | _ =>
    first
"""),
 ("rfl, by simp⟩, ht.seen since2.sees⟩", "rfl, by simp⟩, ht.seen since2.sees, fun some_ closed inside => (Inside.within inside (closed.sooner since2.extends) computes.2.2).1⟩")])
sub("field_hypotheses.lean", [("    ∀ index ∈ one.indices, Fit world types1 0 index\n", "    (∀ index ∈ one.indices, Fit world types1 0 index) ∧ ∀ some_, Closed (typedBy types1) some_ → Inside some_ field.2 → Stays some_ one.binders rest\n"),
 ("rest_fits, binds, hrest⟩", "rest_fits, binds, hrest, stays⟩"),
 ("parts.2 value (List.mem_of_mem_drop among)⟩,\n", "parts.2 value (List.mem_of_mem_drop among), stays⟩,\n")])
