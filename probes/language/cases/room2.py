exec(open("room1.py").read().split("edit(\"wasm/forms.lean\"")[0])
edit("wasm/rows.lean", [
("/-- The row's result as a property of its value in a store. -/\n", """/-- The row's result, where it is an int, is small or one of these. -/
def kept (row : Row) (ints : List Int) (a b : Int) : Prop := ∀ n, row.gives a b = .int n → Language.Forms.inWord n = true ∨ n ∈ ints
/-- The row's result as a property of its value in a store. -/
"""),
("""/-- The slow word of each row does the row's operation. -/
def Heap.Slow (heap : Heap functions) (m : moduleinst) (row : Row) (slow : funcidx) : Prop := heap.Computes m slow row.asked (row.right heap)""",
"""/-- The slow word of a row does the row's operation, where its result is small or one of these ints. -/
def Heap.Slow (heap : Heap functions) (ints : List Int) (m : moduleinst) (row : Row) (slow : funcidx) : Prop :=
  heap.Computes m slow (fun a b => row.asked a b ∧ row.kept ints a b) (row.right heap)"""),
("[.int a, .int b] = true ∨ heap.Slow m row slow) (asked", "[.int a, .int b] = true ∨ ∃ ints, heap.Slow ints m row slow ∧ row.kept ints a b) (asked"),
("  obtain ⟨s', value, later, right, h⟩ := guarded (fun past => slow_right.resolve_left fun is => past (passes is)) asked ready",
 """  have slow_right : test ≠ 0 → heap.Computes m slow (fun x y => x = a ∧ y = b) (row.right heap) := fun past => by
    obtain ⟨ints, ⟨address, there, does⟩, kept⟩ := slow_right.resolve_left fun is => past (passes is)
    exact ⟨address, there, fun is => by obtain ⟨rfl, rfl⟩ := is; exact does ⟨asked, kept⟩⟩
  obtain ⟨s', value, later, right, h⟩ := guarded slow_right ⟨rfl, rfl⟩ ready"""),
])
edit("wasm/patterns.lean", [
("(places : Places) (room : Language.Forms.Room := .machine) : Prop where\n  slow : room ≠ .words → ∀ row, heap.Slow m row (places.slow row)",
 "(places : Places) (room : Language.Forms.Room) : Prop where\n  slow : ∀ ints, room = .machine ints → ∀ row, heap.Slow ints m row (places.slow row)"),
])
edit("wasm/sound.lean", [
("[.int a, .int b] = true ∨ heap.Slow m row (signatures.slow row) := by\n", "[.int a, .int b] = true ∨ ∃ ints, heap.Slow ints m row (signatures.slow row) ∧ row.kept ints a b := by\n"),
("""(h : Language.Forms.Runs program.within before key""", """(h : Language.Forms.Runs (program.within room) before key"""),
("(carries : Carries program.within functions m heap signatures)", "(carries : Carries (program.within room) functions m heap signatures)"),
("Language.Forms.Runs program.within before key values after (.stuck Language.Forms.unsaid)", "Language.Forms.Runs (program.within room) before key values after (.stuck Language.Forms.unsaid)"),
])
