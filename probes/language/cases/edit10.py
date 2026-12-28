exec(open("../edit5.py").read().split('edit("calls"')[0])
p=Path("forms_apart.lean"); t=p.read_text()
i=t.rindex("        · next is => exact one is\n        · exact ih _ _"); t=t[:i]+t[i:].replace("exact one is","have same := one is; exact same",1); p.write_text(t)
for n in ("helpers","slices"):
    p=Path(n+".lean"); t=p.read_text(); t=t.replace("[State.operate, outside,","[State.operate, Language.Forms.outside,"); p.write_text(t)
edit("helpers",[("{own under objects globals} {place : Nat}","{own under objects globals world} {place : Nat}"),("fun {d s own under objects globals place","fun {d s own under objects globals world place")])
edit("slices",[("held.relisted ready later rfl rfl there","held.relisted ready later rfl rfl (fun _ is => is.as rfl rfl) there")])
edit("texts",[("  exact ⟨{\n    later :=","  exact ⟨{\n    still := fun _ is => is.as rfl rfl\n    later :=")])
edit("layout",[("(own : Own frozen holder types constants shared holds text s s')","(own : Own nobody holder types constants shared holds text s s')")])
edit("loaded",[("(places : Places) (base : u32)\n    (separate","(places : Places) (base : u32) (start : Array datainst)\n    (separate"),
 ("  boxes := places.boxes\n  frozen","  boxes := places.boxes\n  memory := (m.MEMS[0]?).getD 0\n  start := start\n  frozen")])
edit("runtime",[
 ("(spared : ∀ {s s'}, ready s → layout.Spares mine s s' → ready s')","(spared : ∀ {s s'}, ready s → layout.Spares mine s s' → ready s')"),
 ("  spared still _ spares := ⟨spared","  spared still _ spares _ := ⟨spared"),
 ("  spared {s s'} counts order spares := by","  spared {s s'} counts order spares shared := by"),
 ("    refine ⟨⟨state, ready', held.quiet (quiet_turned apart spares ready' fun _ _ holds => holds), spares.ints ▸ numbering,",
  "    obtain ⟨world, now⟩ := shared _ (held.outside.as rfl rfl)\n    refine ⟨⟨{ state with world }, ready', held.calm (calm_turned apart spares ready' fun _ _ holds => holds) (now.as rfl rfl), spares.ints ▸ numbering.grown (List.prefix_refl _) rfl,"),
 ("theorem runtime_returned {gives : Ty} {inner : State} {body : Form} {good : List Int → Value → Prop} (ready :","theorem runtime_returned {gives : Ty} {inner : State} {body : Form} {good : List Int → Value → Prop} (sees : layout.outside s inner.world) (ready :"),
 ("(two := runtime) rfl held').quiet quiet, numbering'","(two := runtime) rfl held').quiet quiet, numbering'"),
 ("⟨⟨ready'', fun _ _ h => h, fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => h⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩","⟨⟨⟨ready'', fun _ _ h => h, fun _ _ h => h, fun _ _ h _ => h, fun _ _ h => h⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ is => is.as rfl rfl⟩"),
 ("    refine ⟨t'.turned, vs, _, ⟨⟨⟨order'","    have seen : last.world = inner.world := ends_apart rfl ends\n    refine ⟨t'.turned, vs, _, ⟨⟨⟨⟨order'"),
 ("globals' address (.inr ⟨entry, member, there⟩)⟩, right,","globals' address (.inr ⟨entry, member, there⟩)⟩, fun world is => by\n        have same := Outside.one sees (is.as rfl rfl)\n        have now := held'.outside\n        rw [seen, ← same] at now\n        exact now.as rfl rfl⟩, right,"),
 ("  exact runtime_returned ready ⟨last","  exact runtime_returned (held.outside.as rfl rfl) ready ⟨last"),
])
p=Path("runtime.lean"); t=p.read_text(); t=t.replace("import carried\n","import carried\nimport forms_apart\n"); p.write_text(t)
edit("halves",[
 ("/-- A store before its program has made anything. -/","""/-- The module's memory is there, a whole number of pages. -/
def memory_there (s : store) (m : moduleinst) : Bool := match (m.MEMS[0]?).bind (s.MEMS[·]?) with
  | some kept => decide (kept.TYPE.at_ = .I32) && decide (kept.BYTES.size % Language.Host.page = 0) && decide (kept.BYTES.size / Language.Host.page ≤ 65536)
  | none => false
/-- What a program shares with its host when it begins: the module's memory, and nothing seen yet. -/
def first_world (s : store) (m : moduleinst) : Language.Host.World where
  memory := (((m.MEMS[0]?).bind (s.MEMS[·]?)).map (·.BYTES.data.toList)).getD []
  seen := []
  answers n := Hosted.answers (s.DATAS.size + n)
theorem first_outside {s : store} {m : moduleinst} (there : memory_there s m = true) : Outside ((m.MEMS[0]?).getD 0) s.DATAS s (first_world s m) := by
  unfold memory_there at there
  split at there <;> try cases there
  next kept is =>
  obtain ⟨address, at_, found⟩ := Option.bind_eq_some_iff.mp is
  simp only [Bool.and_eq_true, decide_eq_true_eq] at there
  refine ⟨⟨kept, kept.BYTES.size / Language.Host.page, by rw [at_]; exact found, by simp [first_world, is], there.1.1, ?_, there.2⟩, by simp [first_world], rfl⟩
  have := Nat.div_add_mod kept.BYTES.size Language.Host.page
  rw [there.1.2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm

/-- A store before its program has made anything. -/"""),
 ("  one : Began s m program\n","  memory : memory_there s m = true\n  one : Began s m program\n"),
 ("Layout.of m program 0 (sep","Layout.of m program 0 s.DATAS (sep"),
 ("since := ⟨rfl, rfl, rfl,","since := ⟨rfl, ⟨#[], Array.append_empty.symm⟩, rfl,"),
 ("(nothing : now.placed = []) :","(nothing : now.placed = []) (outside : layout.outside now world) :"),
 ("[] [] world now where\n","[] [] world now where\n  outside := outside\n"),
 ("[] [] world now.turned := by","[] [] state.world now.turned := by"),
 ("begins.one.held _ same spares.others⟩","begins.one.held _ same spares.others (held.outside.as rfl rfl)⟩"),
 ("(gave : Give Kernel.inWords {} forms done values)","(gave : Give Kernel.inWords { world := first_world s' m } forms done values)"),
 ("[] [] world s ∧","[] [] done.world s ∧"),
 ("locals.length [] {} s'.fresh","locals.length [] { world := first_world s' m } s'.fresh"),
 ("begins.two.held numbers (fun _ _ => rfl) rfl,","begins.two.held numbers (fun _ _ => rfl) rfl ((first_outside begins.memory).as rfl rfl),"),
])
edit("beginning",[
 ("  known := by computed\n","  known := by computed\n  memory := by computed\n"),
 ("def variables : State where\n","def variables (world : Language.Host.World) : State where\n  world\n"),
 ("Give Kernel.inWords {} firsts variables","Give Kernel.inWords { world } firsts (variables world)"),
 ("Numbering variables []","Numbering (variables world) []"),
 ("[] [] world s ∧","[] [] (first_world (left one other).1 (left one other).2) s ∧"),
])
