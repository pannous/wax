from pathlib import Path
p=Path("memory.lean"); t=p.read_text()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(t.count(a),a)
    t=t.replace(a,b)
r("    cases (List.append_inj' shape rfl).2\n    cases named.symm.trans host.1","    cases (List.append_inj' shape rfl).2\n    exact absurd (named.symm.trans host.1) (by simp)",2)
r("""    obtain ⟨shape, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    simp only [pushed_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at shape
    obtain ⟨rfl, same_arguments⟩ := List.append_inj' (t₁ := [_, _, _, _]) (t₂ := [_, _, _, _]) shape rfl""","""    obtain ⟨arguments, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    simp only [pushed_cons, List.append_assoc, List.cons_append, List.nil_append] at arguments
    obtain ⟨rfl, same_arguments⟩ := List.append_inj' (t₁ := [_, _, _, _]) (t₂ := [_, _, _, _]) arguments rfl""")
r("""    obtain ⟨shape, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    cases (List.append_inj' shape rfl).2
    exact ⟨_, ⟨""","""    obtain ⟨arguments, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    cases (List.append_inj' arguments rfl).2
    exact ⟨#[noted (.ended status)], ⟨""")
p.write_text(t)
