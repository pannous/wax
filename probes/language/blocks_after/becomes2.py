import re
MOVED=["beta","zeta","delta","iota","field","lifted","induced","joined","compared","none","next","shortcut","expanded","only"]
def sub(p,f):
    s=open(p).read(); t=f(s); assert s!=t,p; open(p,"w").write(t)
def once(s,a,b):
    assert s.count(a)==1,(s.count(a),a[:80]); return s.replace(a,b)
def rules(s):
    s=once(s,"  /- a part put for an equal one -/\n","")
    i=s.index("  | computed :"); j=s.index("\n",i)+1
    return s[:j]+"  /- a part put for an equal one -/\n"+s[j:]
sub("knot/rules.lean",rules)
def carve(s,head,end):
    """the theorem's text cut into its arms: (statement, {name: arm}, before, after)"""
    a=s.index(head); b=s.index(end,a); body=s[a:b]
    k=re.search(r"(?m)^  \| ",body).start()
    arms=re.split(r"(?m)^(?=  \| )",body[k:])[0:]; arms=[x for x in arms if x]
    return s[:a],body[:k],arms,s[b:]
nm=lambda arm: re.match(r"  \| \.(\w+)",arm)[1]
def split(p,head,end,past,computed,extra):
    def f(s):
        a,st,arms,z=carve(s,head,end)
        bst=st.replace("Equal","Becomes")
        b=[x for x in arms if nm(x) in MOVED or nm(x) in("here","apply","projection")]
        here=[x for x in b if nm(x)=="here"]; rest=[x for x in b if nm(x)!="here"]
        e=[x for x in arms if nm(x) not in MOVED]
        e=[computed if nm(x)=="past" else x for x in e]
        return a+bst+"".join(here)+past+"".join(rest)+extra+st+"".join(e)+z
    sub(p,f)
split("knot/lasting.lean","theorem Equal.later {before","theorem Typed.later {before",
 "  | .past s a b => .past (fun id at_ => (s id at_).later more) (a.later more) (b.later more)\n",
 "  | .computed s a b => .computed (fun id at_ => (s id at_).later more) (a.later more) (b.later more)\n",
 "  | .first a b => .first a b\n  | .successor a b c => .successor a b c\n")
split("knot/growing.lean","theorem Equal.wider (within","theorem Typed.wider (within",
 "  | .past reached is next => .past reached (is.wider within) (next.wider within)\n",
 "  | .computed reached is next => .computed reached (is.wider within) (next.wider within)\n",
 "  | .first known is => .first (within.counting known) is\n  | .successor known is smaller => .successor (within.counting known) is smaller\n")
mid="    have mid := fun id at_ => ((s id at_).stays closed left).1\n    .%s (fun id at_ => ((s id at_).stays closed left).2) (a.alone bare closed left mid) (b.alone bare closed mid right)\n"
split("knot/reaching.lean","theorem Equal.alone (bare","/-- Its variables' types supposed alone",
 "  | .past s a b =>\n"+mid%"past","  | .computed s a b =>\n"+mid%"computed",
 "  | .first a b => .first a b\n  | .successor a b c => .successor a b c\n")
sub("knot/checking.lean",lambda s: once(s,"  equal : Equal world (typedBy types) of result","  becomes : Becomes world (typedBy types) of result").replace("/-- What a term computes to: an equal one,","/-- What a term computes to: what it becomes,"))
def st(s):
    s=once(s,"⟨h.later is.1, h.fits","⟨h.onward is.1, h.fits")
    s=once(s,"⟨.past (fun id at_ => .inl (first.3 id at_)) first.1 last.1,","⟨.past first.3 first.1 last.1,")
    s=once(s,":= .past (fun id at_ => .inl (first.3 id at_)) first.1 is",":= .computed first.3 first.1 is")
    s=once(s,":= .past (fun id at_ => .inr (last.3 id at_)) is (.turned last.1)",":= .turned (.computed last.3 last.1 (.turned is))")
    k=s.index("theorem Since.extends"); 
    return s[:k]+"theorem Since.onward (h : Since world types s objects types' after) {of result : Term} (is : Becomes world (typedBy types) of result) : Becomes world (typedBy types') of result := by\n  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact is.later (typedBy_later _ _)\n"+s[k:]
sub("knot/standing.lean",st)
def fit(s):
    k=s.index("theorem Equal.applied {given"); e=s.index("theorem Term.Steps.frees",k)
    s=s[:k]+s[k:e].replace("Equal","Becomes").replace(".equal",".becomes")+s[e:]
    k=s.index("theorem Term.Reaches.equal"); e=s.index("theorem Term.Reaches.frees",k)
    return s[:k]+s[k:e].replace("Equal","Becomes").replace("(fun id at_ => .inl (.named (first.frees at_))) first.equal","(fun id at_ => .named (first.frees at_)) first.becomes").replace("Reaches.equal","Reaches.becomes")+s[e:]
sub("knot/fitting.lean",fit)
