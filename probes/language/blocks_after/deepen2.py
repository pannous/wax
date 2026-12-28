s = open('typed_sound.lean').read()
i = s.index('theorem step (typed'); j = s.index('  induction types using Types.rec')
s = s[:i] + '''theorem step (typed : Typed G program) {depth : Nat} (now : Hold G program depth) (promise : Keeps G program depth) : Hold G program (depth + 1) := by
  intro variables gives kind form types single world beside lists state inside
  have sees : Sees (G.shown world (opened lists ++ beside) state.objects) state.objects := State.hiding_sees (state := state)
''' + s[j:]
a = '@step _ _ _ _ typed depth fun less small => ih less (Nat.lt_succ_of_le small)'
assert s.count(a) == 1
s = s.replace(a, '@step _ _ _ _ typed depth (ih depth (Nat.lt_succ_self _)).1 (ih depth (Nat.lt_succ_self _)).2')
open('typed_sound.lean', 'w').write(s)
