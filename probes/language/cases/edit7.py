exec(open("../edit5.py").read().split('edit("calls"')[0])
S="(fun _ is => is.as rfl rfl)"
edit("slices",[("(stands.later later).later next⟩)\n    (fun {_ span'}","(stands.later later).later next⟩)\n    "+S+" (fun {_ span'}")])
edit("sound",[("later there rfl rfl rfl rfl","later there rfl rfl rfl rfl "+S),("v).later later⟩) nofun","v).later later⟩) "+S+" nofun")])
edit("calls",[("""/-- The same where no object is made or written, and nothing that is shared. -/
structure Heap.Quiet""","""/-- The same where no object is made or written, and nothing that is shared. -/
structure Heap.Calm"""),
("""  still : ∀ world,""","""/-- And nothing of what is shared with the host. -/
structure Heap.Quiet (before after : Memory) : Prop extends heap.Calm before after where
  still : ∀ world,"""),
("""  ⟨first.later.trans next.later, next.objects""","""  ⟨⟨first.later.trans next.later, next.objects"""),
("(first.globals entry member address there), fun world","(first.globals entry member address there)⟩, fun world"),
("⟨.same ready, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun","⟨⟨.same ready, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun"),
(":= ⟨⟨apart.1, apart.2.1, apart.2.2,",":= ⟨⟨⟨apart.1, apart.2.1, apart.2.2,"),
("fun _ _ _ _ => rfl, fun _ is => is.as rfl rfl⟩\n  exact","fun _ _ _ _ => rfl⟩, fun _ is => is.as rfl rfl⟩\n  exact"),
("""
/-- What the words and the texts of the running program stand for.""","""theorem letters_number (word : u32) : Language.Host.number (Language.Host.letters word) = word.toNat := by
  have := word.toNat_lt
  simp only [Language.Host.letters, Language.Host.number, List.range, List.range.loop, List.map, List.foldr, UInt8.toNat_ofNat']
  omega
theorem noted_one {one two : Language.Host.Event} (same : noted one = noted two) : one = two := by
  have words {a b : u32} (h : Language.Host.letters a = Language.Host.letters b) : a = b := UInt32.toNat_inj.mp (by rw [← letters_number a, h, letters_number])
  cases one <;> cases two <;> simp only [noted, datainst.mk.injEq, ByteArray.mk.injEq, Array.mk.injEq, List.cons_append, List.cons.injEq] at same <;> try exact absurd same.1 (by decide)
  · obtain ⟨a, b⟩ := List.append_inj same.2 (by simp [Language.Host.letters])
    rw [words a, b]
  · rw [words same.2]
/-- So the store shares one thing with the host. -/
theorem Outside.one (h : Outside place start s world) (h' : Outside place start s world') : world' = world := by
  obtain ⟨⟨kept, _, a, b, _⟩, c, d⟩ := h
  obtain ⟨⟨kept', _, a', b', _⟩, c', d'⟩ := h'
  cases a.symm.trans a'
  have seen := c.symm.trans c'
  simp only [Array.append_right_inj, Array.mk.injEq] at seen
  have seen := (List.map_inj_right fun _ _ => noted_one).mp seen
  cases world; cases world'; simp_all

/-- What the words and the texts of the running program stand for.""")])
edit("standing",[("theorem Held.quiet {objects : List Language.Forms.Object} (h : Held heap objects globals world s) (quiet : heap.Quiet s s') : Held heap objects globals world s' where","theorem Held.calm {objects : List Language.Forms.Object} (h : Held heap objects globals world s) (quiet : heap.Calm s s') (outside : heap.outside s' world') : Held heap objects globals world' s' where"),
("  outside := quiet.still _ h.outside\n","""  outside := outside
theorem Held.quiet {objects : List Language.Forms.Object} (h : Held heap objects globals world s) (quiet : heap.Quiet s s') : Held heap objects globals world s' := h.calm quiet.toCalm (quiet.still _ h.outside)
""")])
D="⟨#[], Array.append_empty.symm⟩"
T="(fun _ is => ⟨_, is.as rfl rfl⟩)"
edit("layout",[("""  base : u32
  boxes : List (Ty × typeidx)
""","""  base : u32
  boxes : List (Ty × typeidx)
  memory : memaddr
  start : Array datainst
"""),
("structure Spares (mine : layout.Side) (s s' : Memory) : Prop where\n  tables : s'.TABLES = s.TABLES\n  data : s'.DATAS = s.DATAS","structure Spares (mine : layout.Side) (s s' : Memory) : Prop where\n  tables : s'.TABLES = s.TABLES\n  data : ∃ more, s'.DATAS = s.DATAS ++ more"),
("  data : s.DATAS = first.DATAS","  data : ∃ more, s.DATAS = first.DATAS ++ more"),
("What stays from the module's start on, whichever half runs: the tables, the data,","What stays from the module's start on, whichever half runs: the tables, the data segments,"),
("  data := two.data.trans one.data\n","  data := let ⟨a, x⟩ := one.data; let ⟨b, y⟩ := two.data; ⟨a ++ b, by rw [y, x, Array.append_assoc]⟩\n"),
("  data := spares.data.trans h.data\n","  data := let ⟨a, x⟩ := h.data; let ⟨b, y⟩ := spares.data; ⟨a ++ b, by rw [y, x, Array.append_assoc]⟩\n"),
("⟨rfl, rfl, rfl, List.prefix","⟨rfl, "+D+", rfl, List.prefix"),
("spared {s s' : Memory} : ready s → layout.InOrder mine other functions first s' → layout.Spares mine s s' →","spared {s s' : Memory} : ready s → layout.InOrder mine other functions first s' → layout.Spares mine s s' → (∀ world, layout.outside s world → ∃ world', layout.outside s' world') →"),
("""variable {layout : Layout} {mine other : layout.Side}""","""/-- What the program shares with the host. -/
def outside (s : Memory) (world : Language.Host.World) : Prop := Outside layout.memory layout.start s world

variable {layout : Layout} {mine other : layout.Side}"""),
("""  boxes := layout.boxes
""","""  boxes := layout.boxes
  memory := layout.memory
  start := layout.start
"""),
("""ready.1.written size
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares""","""ready.1.written size
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares """+T),
("""ready.1.own step
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares
    exact ⟨⟨order, ready.2.1.own ready.1 step numbers', still⟩, numbers', spares.texts⟩
""","""ready.1.own step
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares fun _ is => ⟨_, is.as step.inside.1 step.inside.2⟩
    exact ⟨⟨order, ready.2.1.own ready.1 step numbers', still⟩, numbers', spares.texts⟩
  beyond ready _ after more := by
    obtain ⟨order, spares⟩ := ready.1.beyond (memories := _) more
    obtain ⟨still, numbers'⟩ := numbers.spared ready.2.2 order spares fun _ _ => ⟨_, after⟩
    exact ⟨⟨order, ready.2.1.later (fun _ _ => rfl) numbers' spares.texts, still⟩, numbers', spares.texts⟩
"""),
("/-- A text more is one of nobody's. -/","""/-- What the program does with its memory and its host is neither half's. -/
theorem InOrder.beyond (h : layout.InOrder mine other functions first s) (more : ∃ more, segments = s.DATAS ++ more) :
    layout.InOrder mine other functions first { s with MEMS := memories, DATAS := segments } ∧ layout.Spares mine s { s with MEMS := memories, DATAS := segments } := by
  have spares : layout.Spares mine s { s with MEMS := memories, DATAS := segments } := ⟨rfl, more, rfl, List.prefix_refl _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h _ => h, fun _ _ h => h⟩
  exact ⟨⟨h.functions, h.since.step spares, h.there, h.placed, h.apart, h.arrays, h.arrays_apart⟩, spares⟩
theorem _root_.Language.Wasm.Own.inside {s s' : Memory} (own : Own frozen holder types constants shared holds text s s') : s'.MEMS = s.MEMS ∧ s'.DATAS = s.DATAS := by cases own <;> exact ⟨rfl, rfl⟩

/-- A text more is one of nobody's. -/"""),
("⟨segment, a, by rw [ready.1.since.data]; exact b⟩","⟨segment, a, by obtain ⟨more, is⟩ := ready.1.since.data; rw [is]; exact grown b⟩"),
("Held (layout.heap two) objects globals world s where\n","Held (layout.heap two) objects globals world s where\n  outside := h.outside\n"),
("theorem quiet_turned","theorem calm_turned"),("(layout.heap numbers).Quiet s.turned","(layout.heap numbers).Calm s.turned"),("what a heap calls quiet to the other","what a heap calls calm to the other"),
])
