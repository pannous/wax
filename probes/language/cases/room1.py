import re
def edit(path, pairs):
    text = open(path).read()
    for old, new in pairs:
        n = text.count(old)
        if n != 1: print(path, n, old[:90])
        text = text.replace(old, new)
    open(path, "w").write(text)
edit("wasm/forms.lean", [
("""/-- How much room a program has: no end of it; a machine's, whose memory ends, so where an int or a list grows too large nothing is said of the
    run; or a machine's words alone, so nothing is said either where an operation on ints needs more than one instruction. -/
inductive Room where
  | endless | machine | words
""", """/-- How much room a program has: no end of it; a machine's, whose memory ends, so where an int or a list grows too large nothing is said of the
    run, nor where an operation gives an int past a word that is not among those it keeps; or a machine's words alone, so nothing is said either
    where an operation on ints needs more than one instruction. -/
inductive Room where
  | endless | machine (kept : List Int) | words
"""),
("""/-- Whether nothing is said of this operation in the room the program has. -/
""", """/-- Whether a machine that keeps these ints past a word has a place for what an operation gives. -/
def keeps (kept : List Int) : Outcome → Bool
  | .value (.int n) => inWord n || kept.contains n
  | _ => true
/-- Whether nothing is said of this operation in the room the program has. -/
"""),
("  | .machine => state.outgrown name values\n", "  | .machine kept => state.outgrown name values || !(inside name values || keeps kept (state.operate name values).2)\n"),
("(program : Program) (room : Room := .machine) : Program", "(program : Program) (room : Room) : Program"),
])
t = open("wasm/forms.lean").read()
i = t.index("theorem counted_asks"); j = t.index("theorem Ends.loop_done", i)
part = t[i:j]
part = part.replace("program.room = .words →", "program.room ≠ .endless →")
part = part.replace("""    · rfl
    · rfl
    · next is => obtain ⟨one, two⟩ := inside_ is;""", """    · rfl
    · next is => simp [is, inside, keeps, State.outgrown, row]
    · next is => obtain ⟨one, two⟩ := inside_ (by simp [is]);""")
part = part.replace("""    · simp [State.outgrown, row, fits]
    · next is => obtain ⟨one, two⟩ := inside_ is;""", """    · next is => obtain ⟨one, two⟩ := inside_ (by simp [is]); simp [inside, one, two, State.outgrown, row, fits, show inWord 1 = true from rfl]
    · next is => obtain ⟨one, two⟩ := inside_ (by simp [is]);""")
t = t[:i] + part + t[j:]
open("wasm/forms.lean", "w").write(t)
edit("wasm/named.lean", [("    | .machine => state.outgrown name values\n", "    | .machine kept => state.outgrown name values || !(inside name values || keeps kept (state.operate name values).2)\n")])
