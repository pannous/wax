import re
exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("layout",[("(own : Own nobody owner types constants shared holds text s s') : s'.MEMS","(own : Own nobody owner kinds fixed common stands letters s s') : s'.MEMS")])
p=Path("sound.lean"); t=p.read_text()
t=re.sub(r"(simp[^\n]*[\[ ])outside,",r"\1Language.Forms.outside,",t); p.write_text(t)
