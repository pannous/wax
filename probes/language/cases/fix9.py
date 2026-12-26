exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
edit('sound.lean',[("rests_on compiled_right\nend","""rests_on compiled_right

/-- What a program does on a machine, where it says something, it does. -/
theorem runs_whole {program : Program} (whole : program.machine = false) (h : Language.Forms.Runs program.within before key values after ending) (said : ending ≠ .stuck Language.Forms.unsaid) :
    Language.Forms.Runs program before key values after ending := by
  obtain ⟨ended, depth, body, last, out, known, fits, gives, is, rfl⟩ := h
  refine ⟨ended, depth, body, last, out, known, fits, ?_, is, rfl⟩
  rw [Language.Forms.run_within program whole _ _ _ (by rw [gives]; rintro rfl; exact said is.symm)]; exact gives

/-- The same for a program and what its forms mean, which knows no room: a finished run answers as they say, unless an operation needed
    more room than a machine is said to have. -/
theorem compiled_whole {result : result} (whole : program.machine = false) (carries : Carries program.within functions m heap signatures) (known : signatures.functions key = some signature)
    (at_address : m.FUNCS[signature.place.toNat]? = some address) {s : Memory} (ready : heap.ready s) {before : State} (objects : Held heap before.objects s) (arguments : StandAll heap s signature.takes values vs)
    (invoked : Invoke_ s address vs.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    (∃ after, Language.Forms.Runs program.within before key values after (.stuck Language.Forms.unsaid)) ∨
    ∃ after ending, Language.Forms.Runs program before key values after ending ∧ ∃ s' : Memory, stop.1.1 = s' ∧ heap.Later s s' ∧ Held heap after.objects s' ∧ Answered heap s' signature.gives ending result := by
  obtain ⟨after, ending, runs, answers⟩ := compiled_right carries known at_address ready objects arguments invoked run short final
  by_cases said : ending = .stuck Language.Forms.unsaid
  · subst said; exact .inl ⟨_, runs⟩
  · exact .inr ⟨after, ending, runs_whole whole runs said, answers said⟩
rests_on compiled_whole
end""")])
