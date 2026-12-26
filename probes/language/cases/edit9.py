from pathlib import Path
p=Path("forms_apart.lean"); t=p.read_text()
t=t.replace("          · exact (ih _ _).trans (all is)","          · have same := all is; exact (ih _ _).trans same")
t=t.replace("split <;> first | exact (ih _ _).trans (one is) | exact one is\n      · next is => exact one is\n      · next is","have same := one is; split <;> first | exact same | exact (ih _ _).trans same\n      · next is => exact one is\n      · next is")
t=t.replace("(next is => first | exact all is | exact one is)","(next is => first | (have same := all is; exact same) | (have same := one is; exact same))")
p.write_text(t)
