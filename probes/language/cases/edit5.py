from pathlib import Path
import re
def edit(n,subs):
    p=Path(n+".lean"); t=p.read_text()
    for a,b in subs:
        assert a in t,(n,a[:70]); t=t.replace(a,b)
    p.write_text(t)
edit("calls",[("""  answers : world.answers = fun n => Hosted.answers (start.size + n)
""","""  answers : world.answers = fun n => Hosted.answers (start.size + n)
/-- That is all of the store it looks at. -/
theorem Outside.as {s s' : store} (h : Outside place start s world) (memories : s'.MEMS = s.MEMS) (segments : s'.DATAS = s.DATAS) : Outside place start s' world :=
  ⟨by rw [memories]; exact h.held, segments.trans h.seen, h.answers⟩
"""),("fun _ _ _ _ => rfl, fun _ is => is⟩\n  exact","fun _ _ _ _ => rfl, fun _ is => is.as rfl rfl⟩\n  exact")])
edit("records",[("  still _ is := is\n","  still _ is := is.as rfl rfl\n"),("held.shared_later later rfl, held.outside⟩","held.shared_later later rfl, held.outside.as rfl rfl⟩")])
edit("sound",[("state'.objects state'.globals s'","state'.objects state'.globals state'.world s'")])
for n in ("halves","beginning","terms_loaded"):
    p=Path(n+".lean"); t=p.read_text(); t=t.replace(" [] [] s"," [] [] world s").replace(" [] [] now"," [] [] world now"); p.write_text(t)
edit("spans",[])
