exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("equating",[(":= runtime_returned (good :=",":= runtime_returned (s := s) (good :=")])
s=open("halves.lean").read()
a=s.index("/-- The module's memory is there, a whole number of pages. -/"); b=s.index("/-- A store before its program has made anything. -/")
block=s[a:b]; s=s[:a]+s[b:]
m="/-- What the start of a module leaves for the two halves of its program. -/"
assert s.count(m)==1
s=s.replace(m,block+m); open("halves.lean","w").write(s)
