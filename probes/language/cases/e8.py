import re
from edit import edits
s=open('sound.lean').read()
s=s.replace("Good heap size","Good heap pins size").replace("Good heap (takes","Good heap (fun _ => none) (takes")
for w in ("Rounds","Meets","Leaves"):
    s=s.replace(f"{w} program heap m signatures",f"{w} program heap pins m signatures")
    s=s.replace(f"def {w} (program : Program) (heap : Heap functions) (m",f"def {w} (program : Program) (heap : Heap functions) (pins : Pins) (m")
s=s.replace("Left heap size","Left heap pins size").replace("inductive Left (heap : Heap functions) (size","inductive Left (heap : Heap functions) (pins : Pins) (size")
s=s.replace("intro d state s locals","intro pins d state s locals")
i=s.index("def Does ")
j=s.index("∀ {d state s locals stack rest final outcome}",i)
s=s[:j]+"∀ {pins : Pins} {d state s locals stack rest final outcome}"+s[j+len("∀ {d state s locals stack rest final outcome}"):]
open('sound.lean','w').write(s)
