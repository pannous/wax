s = open('typed_sound.lean').read()
def r(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)
r('    match depth, now with\n    | 0, _ => trivial\n    | depth + 1, now =>', '    have h := now one single inside\n    match depth, h with\n    | 0, _ => trivial\n    | depth + 1, h =>')
r('        have h := hold (depth + 1) (Nat.le_refl _) one single inside\n', '')
open('typed_sound.lean', 'w').write(s)
