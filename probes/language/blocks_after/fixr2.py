import re
p='knot/replacing.lean'
t=open(p).read()
t=t.replace('  refine (reads depth (by omega) (state :=','  given_function\n  refine (reads depth (by omega) (state :=')
for w in('Replaces.next (reads depth','Bodies.next (bodies depth'):
    t=t.replace('    onward '+w,'    given_function\n    onward '+w)
t=t.replace('/-- What `replaced` comes to:','''/-- A function value is called by its key, with what it holds. -/
macro "given_function" : tactic => `(tactic| refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩)
/-- What `replaced` comes to:''',1)
six='⟨types\', held\', objects\', nesting\', plain\', made, rfl, is⟩'
seven='⟨types\', held\', objects\', nesting\', plain\', key, made, rfl, is⟩'
i=t.index('ending body_read_goes depth')
j=t.index('rintro value _ is; exact is',i)
t=t[:j]+f'rintro value _ {seven}; exact {seven}'+t[j+len('rintro value _ is; exact is'):]
t=t.replace('rintro value _ is; exact is',f'rintro value _ {six}; exact {six}')
a,b=t.split('theorem replaced_goes',1)
b=b.replace('(since.sees.then hide_sees)','(Sees.then since.sees hide_sees)').replace('(now3.since.sees.then hide_sees)','(Sees.then now3.since.sees hide_sees)').replace('(now4.since.sees.then hide_sees)','(Sees.then now4.since.sees hide_sees)')
t=a+'theorem replaced_goes'+b
open(p,'w').write(t)
