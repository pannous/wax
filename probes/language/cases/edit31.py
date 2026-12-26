exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("decoded",[
("literals.map fun (t, _, data) => (t, data), (names.lookup \"raise_text\")","literals.map fun (t, _, data) => (t, data), (m.imports.filter fun i => match i.externtype_ with | .FUNC _ => true | _ => false).zipIdx.map fun (i, place) => (i.name_, UInt32.ofNat place), (names.lookup \"raise_text\")"),
("toExpr places.literals, toExpr places.raise","toExpr places.literals, toExpr places.outward, toExpr places.raise"),
])
edit("layout",[
("""    m.FUNCS[x.toNat]? = some address ∧ table.REFS[(layout.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
/-- It is there from then on. -/""","""    m.FUNCS[x.toNat]? = some address ∧ table.REFS[(layout.base + UInt32.ofNat place).toNat]? = some (.REF_FUNC_ADDR address)
  memory : m.MEMS[0]? = some layout.memory
  outward : Outward functions m places
/-- It is there from then on. -/"""),
("/-- What the module's start puts at its places, in globals neither half writes. -/","""/-- The host's functions stand where the module takes them from. -/
def Outward (functions : Array funcinst) (m : moduleinst) (places : Places) : Prop := ∀ name x, places.outward.lookup name = some x →
  ∃ address callee, m.FUNCS[x.toNat]? = some address ∧ Hosted.function address = some name ∧ functions[address]? = some callee ∧ callee.CODE = .host ()
/-- What the module's start puts at its places, in globals neither half writes. -/"""),
("    ⟨at_table, table, address, a, by rw [ready.1.since.tables]; exact b, c, d⟩\n","    ⟨at_table, table, address, a, by rw [ready.1.since.tables]; exact b, c, d⟩\n  memory := starts.memory\n  outward := starts.outward\n"),
])
edit("started",[
("(no_base : layout.base = 0) (began :","(no_base : layout.base = 0) (at_memory : m.MEMS[0]? = some layout.memory) (outward : Outward functions m places) (began :"),
("    exact ⟨at_table, table, address, at_module, there, at_address, by rw [no_base]; exact is⟩\n","    exact ⟨at_table, table, address, at_module, there, at_address, by rw [no_base]; exact is⟩\n  · exact at_memory\n  · exact outward\n"),
])
edit("halves",[
("  starts := Layout.started numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_left _ is)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl loaded shapes rfl begins.one","  starts := Layout.started numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_left _ is)) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl loaded shapes rfl (memory_at begins.memory) outward begins.one"),
("  starts := Layout.started numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_right _ is)) begins.same) rfl loaded shapes rfl begins.two","  starts := Layout.started numbers (Layout.named _ numbers (fun _ is => begins.inside (List.mem_append_right _ is)) begins.same) rfl loaded shapes rfl (memory_at begins.memory) outward begins.two"),
("theorem half (numbers : begins.layout.Numbers begins.mine begins.other functions s.fresh)","theorem half (outward : Layout.Outward functions m program) (numbers : begins.layout.Numbers begins.mine begins.other functions s.fresh)"),
("theorem other_half (numbers : begins.layout.Numbers begins.other begins.mine functions s.fresh.turned)","theorem other_half (outward : Layout.Outward functions m runtime) (numbers : begins.layout.Numbers begins.other begins.mine functions s.fresh.turned)"),
("/-- A store before its program has made anything. -/","""theorem memory_at {s : store} {m : moduleinst} (there : memory_there s m = true) : m.MEMS[0]? = some ((m.MEMS[0]?).getD 0) := by
  unfold memory_there at there
  split at there <;> try cases there
  next kept is =>
  obtain ⟨address, at_, _⟩ := Option.bind_eq_some_iff.mp is
  rw [at_]; rfl

/-- A store before its program has made anything. -/"""),
])

edit("beginning",[
("theorem leaves_some :","""/-- The host's two functions, at the addresses the module is given them from. -/
structure Served (one other : funcinst) : Prop where
  writes : one.CODE = .host ()
  exits : other.CODE = .host ()
  first : Hosted.function 0 = some "fd_write"
  second : Hosted.function 1 = some "proc_exit"
theorem leaves_some :"""),
("/-- The two halves of the loaded module, whichever way","""theorem outward_at (served : Served one other) {places : Places} (is : places.outward = [("fd_write", 0), ("proc_exit", 1)]) : Layout.Outward (left one other).1.FUNCS (left one other).2 places := by
  intro name x known
  have there := lookup_mem known
  rw [is] at there
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at there
  rcases there with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, one, by computed, served.first, by computed, served.writes⟩
  · exact ⟨1, other, by computed, served.second, by computed, served.exits⟩
/-- The two halves of the loaded module, whichever way"""),
("(begins one other).half numbers","(begins one other).half (outward_at one other served rfl) numbers"),
("(begins one other).other_half numbers","(begins one other).other_half (outward_at one other served rfl) numbers"),
("theorem program_half (numbers","theorem program_half (served : Served one other) (numbers"),
("theorem runtime_half (numbers","theorem runtime_half (served : Served one other) (numbers"),
("theorem loaded_serves {kept","theorem loaded_serves (served : Served one other) {kept"),
("theorem statements_begin {kept","theorem statements_begin (served : Served one other) {kept"),
("(runtime_half one other _) (program_half one other _)","(runtime_half one other served _) (program_half one other served _)"),
("rfl (runtime_half one other) (x","rfl (runtime_half one other served) (x"),
])
