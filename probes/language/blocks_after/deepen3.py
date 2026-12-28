s = open('typed_sound.lean').read()
def r(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)
r('    match depth, hold with\n    | 0, _ => trivial\n    | depth + 1, hold =>', '    match depth, now with\n    | 0, _ => trivial\n    | depth + 1, now =>')
r('''    have hold : Hold G program depth := match depth, ih with
      | 0, _ => by intro variables gives kind form types single world beside lists state inside; exact trivial
      | depth + 1, ih => @step _ _ _ _ typed depth (ih depth (Nat.lt_succ_self _)).1 (ih depth (Nat.lt_succ_self _)).2
''', '''    have hold : Hold G program depth := by
      cases depth with
      | zero => intro variables gives kind form types single world beside lists state inside; exact trivial
      | succ depth => exact step typed (ih depth (Nat.lt_succ_self _)).1 (ih depth (Nat.lt_succ_self _)).2
''')
open('typed_sound.lean', 'w').write(s)
