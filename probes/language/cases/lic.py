"""Scratch: licensing_a.lean = the parts of licensing.lean that need only parameters and enrolled."""
t=open("knot/licensing.lean").read()
i=t.index("/-! ### Level parameters named once -/"); j=t.index("/-! ### A good declaration becomes part")
head='''import parameters
import enrolled
import followed
import texting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {r : Roll}
'''
k=t.index("theorem Fact.shown"); l=t.index("/-- What changes nothing that stood")
d=open("knot/declaring.lean").read(); d=d[d.index("variable {world"):d.index("/-",d.index("theorem refused_right"))]; d=d.split("\n",1)[1]
open("knot/licensing_a.lean","w").write(head+d+t[k:l]+t[i:j]+"end Language.Kernel\n")
