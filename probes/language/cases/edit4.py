from pathlib import Path
import re
files="standing patterns records closures spans texts slices helpers compiled sound layout runtime halves beginning terms_loaded equating loaded".split()
for n in files:
    p=Path(n+".lean"); t=p.read_text(); o=t
    t=re.sub(r"(Held (?:heap|\([^\n]*?\)) \w+(?:\.\w+)?\.objects )(\w+(?:\.\w+)?)\.globals (?!\2)",r"\1\2.globals \2.world ",t)
    t=re.sub(r"(Held heap (?:objects|\(objects[^\n]*?\)+)) globals (?!world)",r"\1 globals world ",t)
    t=t.replace("(state.operate operation values).1.objects (state.operate operation values).1.globals s'","(state.operate operation values).1.objects (state.operate operation values).1.globals (state.operate operation values).1.world s'")
    t=t.replace("Held heap objects (Language.Forms.replaced key value globals) s'","Held heap objects (Language.Forms.replaced key value globals) world s'")
    t=re.sub(r"(Held \(layout\.heap (?:one|two)\) objects globals) s",r"\1 world s",t)
    if t!=o: p.write_text(t)
p=Path("calls.lean"); t=p.read_text()
def sub(a,b):
    global t
    assert a in t,a[:50]
    t=t.replace(a,b,1)
sub("""/-- What the words and the texts of the running program stand for.""","""/-- What the program shares with the host, as the store holds it: the program's memory, in pages, and what the host has seen, after the data
    segments that stood there at the start; and the host's answers are to come from there on. -/
structure Outside (place : memaddr) (start : Array datainst) (s : store) (world : Language.Host.World) : Prop where
  held : ∃ kept pages, s.MEMS[place]? = some kept ∧ kept.BYTES.data.toList = world.memory ∧ kept.TYPE.at_ = .I32 ∧ kept.BYTES.size = pages * Language.Host.page ∧ pages ≤ 65536
  seen : s.DATAS = start ++ (world.seen.map noted).toArray
  answers : world.answers = fun n => Hosted.answers (start.size + n)

/-- What the words and the texts of the running program stand for.""")
sub("""  functions_kept : ready s → s.FUNCS = functions
""","""  /-- where the program's memory is, and the data segments of the start -/
  memory : memaddr
  start : Array datainst
  functions_kept : ready s → s.FUNCS = functions
""")
sub("""
variable {functions : Array funcinst} (heap : Heap functions)
""","""  /-- What the program does with its memory and its host neither. -/
  beyond : ready s → Outside memory start s world → Outside memory start { s with MEMS := memories, DATAS := segments } world' → (∃ more, segments = s.DATAS ++ more) →
    ready { s with MEMS := memories, DATAS := segments } ∧ (∀ word n, holds s word n → holds { s with MEMS := memories, DATAS := segments } word n) ∧ ∀ v t, text s v t → text { s with MEMS := memories, DATAS := segments } v t

variable {functions : Array funcinst} (heap : Heap functions)

/-- What is shared with the host is this. -/
def Heap.outside (s : Memory) (world : Language.Host.World) : Prop := Outside heap.memory heap.start s world
""")
sub("""  globals : ∀ entry ∈ heap.shared, ∀ address ∈ entry.2.places, after.GLOBALS[address]? = before.GLOBALS[address]?
""","""  globals : ∀ entry ∈ heap.shared, ∀ address ∈ entry.2.places, after.GLOBALS[address]? = before.GLOBALS[address]?
  still : ∀ world, heap.outside before world → heap.outside after world
""")
sub("""(first.globals entry member address there)⟩""","""(first.globals entry member address there), fun world is => next.still world (first.still world is)⟩""")
sub("""fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A property""","""fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ is => is⟩

/-- A property""")
sub("rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩\n  exact","rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ is => is⟩\n  exact")
p.write_text(t)
p=Path("standing.lean"); t=p.read_text()
sub("(globals : List (String × Value)) (s : Memory) : Prop where\n  size","(globals : List (String × Value)) (world : Language.Host.World) (s : Memory) : Prop where\n  size")
sub("""→ shared.Holds heap s (globals.lookup key)
""","""→ shared.Holds heap s (globals.lookup key)
  outside : heap.outside s world
""")
sub("quiet.later (quiet.globals _ (lookup_mem known))\n","quiet.later (quiet.globals _ (lookup_mem known))\n  outside := quiet.still _ h.outside\n")
p.write_text(t)
p=Path("records.lean"); t=p.read_text()
sub("  globals _ _ _ _ := rfl\n","  globals _ _ _ _ := rfl\n  still _ is := is\n")
sub("(shaped : Shaped heap s' object entry)\n","(shaped : Shaped heap s' object entry) (still : ∀ world, heap.outside s world → heap.outside s' world)\n")
sub("held.shared_later later globals_same⟩","held.shared_later later globals_same, still _ held.outside⟩")
sub("held.shared_later later rfl⟩","held.shared_later later rfl, held.outside⟩")
sub("(items : s'.ARRAYS = s.ARRAYS)\n","(items : s'.ARRAYS = s.ARRAYS) (still : ∀ world, heap.outside s world → heap.outside s' world)\n")
sub("  size := by rw [placed]; exact held.size\n","  size := by rw [placed]; exact held.size\n  outside := still _ held.outside\n")
p.write_text(t)
