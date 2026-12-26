exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("layout",[("(own : Own nobody holder types constants shared holds text s s') : s'.MEMS","(own : Own nobody owner types constants shared holds text s s') : s'.MEMS")])
edit("sound",[("decide (why = Language.Forms.pastText ∨ why = Language.Forms.pastWord)","decide (why = Language.Forms.pastText ∨ why = Language.Forms.pastWord ∨ why = Language.Forms.pastMemory)")])
edit("compared",[("      rw [← objects] at hp' hq'\n","      rw [← objects] at hp' hq'\n      have seen {name : String} : State.read { locals := now.locals, globals := now.globals, objects := state.objects, world := now.world } name = now.read name := rfl\n"),
 ("round_does [at_, is_a, is_b, ↓(not_below _ _).calls, State.part","round_does [seen, at_, is_a, is_b, ↓(not_below _ _).calls, State.part")])
