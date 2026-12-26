t=open('forms.lean').read()
i=t.index("/-- An operation neither reads nor writes the variables. -/"); j=t.index("\n\n",i)
print(t[i:j+400][:1500])
t=t[:j]+"""
theorem Program.operate_called (program : Program) (state : State) (name : String) (values : List Value) : called (program.operate state name values).2 = (program.operate state name values).2 := by
  unfold Program.operate; split
  · rfl
  · exact Language.Forms.operate_called ..
theorem Program.operate_beside (program : Program) (state : State) (locals : List (String × Value)) (name : String) (values : List Value) :
    program.operate { state with locals := locals } name values = ({ (program.operate state name values).1 with locals := locals }, (program.operate state name values).2) := by
  have outgrown : { state with locals := locals }.outgrown name values = state.outgrown name values := by
    unfold State.outgrown; split <;> first | rfl | rw [Language.Forms.operate_beside]
  unfold Program.operate; rw [outgrown]; split
  · rfl
  · exact Language.Forms.operate_beside .."""+t[j:]
open('forms.lean','w').write(t)
t=open('compiled.lean').read()
t=t.replace("Language.Forms.operate_called after_forms","program.operate_called after_forms").replace("Language.Forms.operate_beside after_forms","program.operate_beside after_forms")
open('compiled.lean','w').write(t)
