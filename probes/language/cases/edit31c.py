p="../edit31.py"; s=open(p).read()
s=s.replace("variable (served : Served one other)\ninclude served\ntheorem outward_at {places","theorem outward_at (served : Served one other) {places")
import re
s="\n".join(l for l in s.split("\n") if '"omit served' not in l)
s=s.replace('''("(runtime_half one other _) (program''','''("theorem program_half (numbers","theorem program_half (served : Served one other) (numbers"),
("theorem runtime_half (numbers","theorem runtime_half (served : Served one other) (numbers"),
("theorem loaded_serves {kept","theorem loaded_serves (served : Served one other) {kept"),
("theorem statements_begin {kept","theorem statements_begin (served : Served one other) {kept"),
("(runtime_half one other _) (program''')
open(p,"w").write(s)
