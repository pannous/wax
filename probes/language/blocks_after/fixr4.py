p='knot/replacing.lean'
t=open(p).read()
a='    have whole_is (address : Nat) :'
assert t.count(a)==1
t=t.replace(a,'    have there_is (address : Nat) : Gives exported (key% "missing (Term?) -> bool") [.object address] (.truth false) := by word_does []\n'+a)
open(p,'w').write(t)
