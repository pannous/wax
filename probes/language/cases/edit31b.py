p="../edit31.py"; s=open(p).read()
line='("runtime.boxes = program.boxes\\n","runtime.boxes = program.boxes\\n  outward : Layout.Outward s.FUNCS m program ∧ Layout.Outward s.FUNCS m runtime\\n"),\n'
assert line in s; s=s.replace(line,"")
s+='''
edit("beginning",[
("theorem leaves_some :","""/-- The host's two functions, at the addresses the module is given them from. -/
structure Served (one other : funcinst) : Prop where
  writes : one.CODE = .host ()
  exits : other.CODE = .host ()
  first : Hosted.function 0 = some "fd_write"
  second : Hosted.function 1 = some "proc_exit"
theorem leaves_some :"""),
("/-- The two halves of the loaded module, whichever way","""variable (served : Served one other)
include served
theorem outward_at {places : Places} (is : places.outward = [("fd_write", 0), ("proc_exit", 1)]) : Layout.Outward (left one other).1.FUNCS (left one other).2 places := by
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
("(runtime_half one other _) (program_half one other _)","(runtime_half one other served _) (program_half one other served _)"),
("rfl (runtime_half one other) (x","rfl (runtime_half one other served) (x"),
("/-- The heap the program of the loaded","omit served in\\n/-- The heap the program of the loaded"),
("theorem comparison_is :","omit served in\\ntheorem comparison_is :"),
("theorem compares :","omit served in\\ntheorem compares :"),
("theorem opening_is :","omit served in\\ntheorem opening_is :"),
])
'''
open(p,"w").write(s)
