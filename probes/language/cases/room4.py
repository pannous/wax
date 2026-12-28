exec(open("room1.py").read().split("edit(\"wasm/forms.lean\"")[0])
t=open("wasm/forms.lean").read()
i = t.index("theorem counted_asks"); j=t.index("theorem counted_up"); k = t.index("theorem Ends.loop_done", i)
a=t[i:j].replace("program.room ≠ .endless →","program.room = .words →").replace("inside_ (by simp [is])","inside_ is")
b=t[j:k]
b=b.replace("(small : (n + 1).natAbs < 2 ^ 64)\n    (inside_ : program.room ≠ .endless → inWord n = true ∧ inWord (n + 1) = true)","(one : inWord n = true) (two : inWord (n + 1) = true)")
b=b.replace("obtain ⟨one, two⟩ := inside_ (by simp [is]); ","").replace("    · next is => simp","    · simp")
b=b.replace("  have fits : ¬","  have small : (n + 1).natAbs < 2 ^ 64 := by simp only [inWord, decide_eq_true_eq] at two; omega\n  have fits : ¬")
t=t[:i]+a+b+t[k:]
open("wasm/forms.lean","w").write(t)
t=open("wasm/sound.lean").read()
t=t.replace("Language.Forms.counted_up at_ (by omega) (fun is => next_words (enough.2 is) from_ below)","Language.Forms.counted_up at_ (in_word_from from_ (by omega)) (in_word_from (by omega) (by omega))")
i=t.index("theorem next_words"); j=t.index("/-- On a machine an operation needs more",i)
t=t[:i]+"theorem in_word_from {i : Int} (low : 0 ≤ i) (less : i < 2 ^ 62) : Language.Forms.inWord i = true := by\n  simp [Language.Forms.inWord]; omega\n"+t[j:]
t=t.replace("""  · exact fits
  · exact (Bool.or_eq_false_iff.mp fits).1
""","""  all_goals exact (Bool.or_eq_false_iff.mp fits).1
""")
open("wasm/sound.lean","w").write(t)
