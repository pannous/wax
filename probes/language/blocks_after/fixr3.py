p='knot/replacing.lean'
t=open(p).read()
t=t.replace('    trace_state\n','')
i=t.index('theorem body_read_goes'); j=t.index('rests_on body_read_goes')
b=t[i:j]
assert b.count('rintro (_ | _')==1
b=b.replace('rintro (_ | _','rintro (replaced_ | _')
assert b.count('objects3) made _ :=')==1
b=b.replace('objects3) made _ :=','objects3) made replaced_ :=')
t=t[:i]+b+t[j:]
assert t.count('exact ⟨_, _, _, _, _, _, rfl, start, .same _, hx, fits⟩')==2
t=t.replace('exact ⟨_, _, _, _, _, _, rfl, start, .same _, hx, fits⟩','exact ⟨_, _, _, ⟨_, start⟩, _, .same _, hx, fits⟩')
t=t.replace('exact ⟨_, _, _, _, _, _, rfl, now1, .same _,','exact ⟨_, _, _, _, _, _, rfl, now1, .same _,')
t=t.replace('reads (Sees.then since.sees hide_sees)','reads h2')
t=t.replace('reads (Sees.then now3.since.sees hide_sees)','now3.undone.undoing.reads now3.beside')
t=t.replace('reads (Sees.then now4.since.sees hide_sees)','now3.undone.undoing.reads h4')
open(p,'w').write(t)
