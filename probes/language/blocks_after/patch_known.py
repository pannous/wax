from pathlib import Path
K=Path(__file__).parent/"knot"
def edit(f,*pairs):
    t=(K/f).read_text()
    for a,b,n in pairs:
        assert t.count(a)==n,(f,a[:70],t.count(a)); t=t.replace(a,b)
    (K/f).write_text(t)
edit("spanning.lean",("block.parameters + facts.fields ≤ case.spans\n","block.parameters + facts.fields ≤ case.spans - block.types.length\n",1))
edit("recursor_told.lean",
 ("  given : ∃ types1 indices major, EntersIndices","  /-- what they all bind was known before -/\n  before : Knows_all types m.shared\n  given : ∃ types1 indices major, EntersIndices",1),
 ("    { given := ⟨types1, indices, major, enters, ((since2","    { before := recurring.shared, given := ⟨types1, indices, major, enters, ((since2",1))
edit("recursors_told.lean",
 ("  obtain ⟨⟨types1, indices, major, enters, grown, new, known, count, turns, made, levels, turned, head⟩, fits, shared,","  obtain ⟨before, ⟨types1, indices, major, enters, grown, new, known, count, turns, made, levels, turned, head⟩, fits, shared,",1),
 ("  exact ⟨⟨types1, indices, major, enters, fun is => later","  exact ⟨before, ⟨types1, indices, major, enters, fun is => later",1),
 )
edit("recursors_all.lean",
 ("def MadeRecursors (world : World) (m : Making)","def MadeRecursors (world : World) (base : List Term) (m : Making)",1),
 ("∃ types out results, value = .object out ∧ objects[out]? = some (.list results) ∧\n","∃ types out results, Later (typedBy base) (typedBy types) ∧ value = .object out ∧ objects[out]? = some (.list results) ∧\n",1),
 ("theorem MadeRecursors.seen {","theorem MadeRecursors.seen {base : List Term} {",1),
 ("MadeRecursors world m written counts","MadeRecursors world base m written counts",3),
 ("obtain ⟨types, out, results, rfl, there, long, long', each⟩ := h\n  exact ⟨types, out, results, rfl,","obtain ⟨types, out, results, later, rfl, there, long, long', each⟩ := h\n  exact ⟨types, out, results, later, rfl,",1),
 ("theorem recursors_end (whole : world.Whole) (depth : Nat) {","theorem recursors_end (whole : world.Whole) (depth : Nat) {base : List Term} (later : Later (typedBy base) (typedBy types)) {",1),
 ("told raw5 ⟨types, out, results, rfl,","told raw5 ⟨types, out, results, later, rfl,",1),
 ("(goes : ∀ types' objects' out results, Sees","(goes : ∀ types' objects' out results, Later (typedBy types) (typedBy types') → Sees",1),
 ("exact goes types4 objects4 out results (Sees","exact goes types4 objects4 out results (fun is => since4.extends (since3.extends is)) (Sees",1),
 ("fun types4 objects4 out results sees4","fun types4 objects4 out results later4 sees4",1),
 ("(recursors_end whole depth (own := own)","(recursors_end whole depth later4 (own := own)",1),
 ("MadeRecursors world (m.filled made)","MadeRecursors world types (m.filled made)",1),
)
