p="wasm/sound.lean"; t=open(p).read()
i=t.index("/-- What a program is said to have room for, a machine is. -/\ntheorem Carries.slow"); j=t.index("theorem said_on_machine",i)
t=t[:i]+t[j:]
new='''/-- Where the machine's own instruction does not do a row, a machine keeps its result. -/
theorem Carries.slow (carries : Carries program functions m heap signatures) (known : rowOf operation = some row) (some_divisor : row.divides = true → b ≠ 0) {state : State}
    (fits : program.outgrown state operation [.int a, .int b] = false) :
    Language.Forms.inside row.name [.int a, .int b] = true ∨ ∃ ints, heap.Slow ints m row (signatures.slow row) ∧ row.kept ints a b := by
  have named : row.name = operation := by simpa using List.find?_some known
  have means := row_operates (a := a) known some_divisor state
  subst named
  unfold Program.outgrown at fits
  split at fits
  · next is => exact absurd is carries.machine
  · next ints is =>
    simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true, means] at fits
    refine fits.2.imp id fun kept => ⟨ints, carries.serves.slow ints is row, fun n gives => ?_⟩
    simpa [gives, Language.Forms.keeps] using kept
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at fits
    exact .inl fits.2
'''
k=t.index("theorem outgrown_is (known")
t=t[:k]+new+t[k:]
t=t.replace("carries.slow known fits","carries.slow known some_divisor fits")
open(p,"w").write(t)
