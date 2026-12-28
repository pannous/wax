import re
def sub(f,*pairs):
    p=f"knot/{f}.lean"; s=open(p).read()
    for a,b in pairs:
        assert a in s,(f,a[:90]); s=s.replace(a,b)
    open(p,"w").write(s)
sub("computing",("(Equal.delta (hyp","(Becomes.delta (hyp"))
sub("folding",("∀ {other}, Equal world (typedBy types2) leading other","∀ {other}, Becomes world (typedBy types2) leading other"),("(beta_steps (Fit.all_closed parts.2)).equal","(beta_steps (Fit.all_closed parts.2)).becomes"))
sub("making",("theorem Equal.argument {hyp","theorem Becomes.argument {hyp"),("(equal : Equal world hypotheses one other) :\n    Equal world","(equal : Becomes world hypotheses one other) :\n    Becomes world"),("(Equal.apply (.here _) equal)","(Becomes.apply (.here _) equal)"),
 ("      Equal world hypotheses ((Term.constant id levels).applied (before ++ [(Term.constant maker","      Becomes world hypotheses ((Term.constant id levels).applied (before ++ [(Term.constant maker"),("refine .past (fun id at_ => .inl (cut","refine .past (fun id at_ => (cut"))
sub("iota",("refine .past (fun id at_ => .inl (cut","refine .past (fun id at_ => (cut"),("(Equal.iota (hyp","(Becomes.iota (hyp"))
sub("projecting",("(fun id at_ => .inl (Term.Within.of_part","(fun id at_ => (Term.Within.of_part"),("(.projection (owner' := owner) computes.1)","(.projection computes.1)"))
sub("texting",("      Equal world hypotheses ((Term.constant id levels).applied [.quoted a","      Becomes world hypotheses ((Term.constant id levels).applied [.quoted a"))
sub("firing",("exact .turned (.none known (by simp [Term.count]))","exact .first known (by simp [Term.count])"),("(.turned (.next known counts5 counts3))","(.successor known counts5 counts3)"))
sub("expanding",("Equal world (typedBy types) sort (.sort level)","Becomes world (typedBy types) sort (.sort level)"),("Equal.expanded","Becomes.expanded"),("last.later equal","last.onward equal"),("(later.later lies)","(later.onward lies)"))
sub("blocks",("Equal world hypotheses sort (.sort level)","Becomes world hypotheses sort (.sort level)"),("Equal world hypotheses rest (.sort level)","Becomes world hypotheses rest (.sort level)"),("Equal world hypotheses field","Becomes world hypotheses field"))
sub("recursing",("Equal world hypotheses term","Becomes world hypotheses term"))
sub("growing",("Equal world hypotheses sort (.sort level)","Becomes world hypotheses sort (.sort level)"))
sub("equating",("last.later computes.1","last.onward computes.1"))
sub("fielding",(").later (applied_is ▸ computes.1)",").onward (applied_is ▸ computes.1)"))
sub("positive",("(since2.later computes.1)","(since2.onward computes.1)"))
sub("cased",("(computes.1 : Equal _ _ _ _)","(computes.1 : Becomes _ _ _ _)"))
