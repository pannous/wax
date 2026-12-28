import re
def sub(f, pairs):
    s = open(f).read()
    for a, b, n in pairs:
        assert s.count(a) == n, (f, a[:70], s.count(a))
        s = s.replace(a, b)
    open(f, 'w').write(s)
sub('enrolled.lean', [
 ("  /-- no certificate vouches for a declaration -/\n", "  /-- the record of the counts and the list of its bound functions are the environment's own -/\n  rolled : ∀ address, fields.lookup \"numbers\" = some (.object address) → ∃ held list items, r.counts = [(address, .record \"Numbers\" held), (list, .list items)] ∧ held.lookup \"shortcuts\" = some (.object list)\n  /-- no certificate vouches for a declaration -/\n", 1),
 ('(simpa [lookup_replaced] using h.strict)', '(simpa [lookup_replaced] using h.strict) | (simpa [lookup_replaced] using h.rolled)', 2),
 ('is.given, is.strict', 'is.given, is.rolled, is.strict', 1)])
for f in ['admitting.lean', 'laid_beside.lean']: sub(f, [('is.given, is.strict', 'is.given, is.rolled, is.strict', 1)])
for f in ['quotients_noted.lean']: sub(f, [('(simpa [lookup_replaced] using is.strict)', '(simpa [lookup_replaced] using is.strict) | (simpa [lookup_replaced] using is.rolled)', 1)])
