p='wax/proofs/soundness.md'; t=open(p).read()
for a,b in [("each slow word of the int rows does its operation wherever the result has less than 2^30 bits, the globals","each slow word of the int rows does its operation wherever the result has less than 2^30 bits (not asked of a run whose int rows all are done by the machine's own instructions, as the library's own big ints are meant to run), the globals"),
 ("which keep each big number once, and the code of the module's start","which keep each big number once and are themselves to run by the machine's own instructions alone, and the code of the module's start")]:
    assert t.count(a)==1,a; t=t.replace(a,b)
open(p,'w').write(t)
