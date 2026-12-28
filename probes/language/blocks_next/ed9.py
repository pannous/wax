p='knot/making_all.lean'; t=open(p).read()
i=t.index("h7.fewer (by simp [filling, closing]) (by"); j=t.index("  have to_end")
t=t[:i]+"h7.closes\n"+t[j:]
k=t.index("/-- What the recursors of a block share before")
t=t[:k]+'''/-- The list of the cases that stand changes no more. -/
theorem Beside.closes {C R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {standing values slots : List Value} {keys : List Int} {objects : List Object} (h : Beside world types s (filling C R T p fields standing keys values slots) objects) : Beside world types s (closing R T p fields keys values slots) objects := by
  have apart := h.stands.checking.apart
  rw [Site.with_owned, List.nodup_append] at apart
  exact h.fewer (fun one among => by simp only [closing, List.mem_cons] at among; simp only [filling, List.cons_append, List.nil_append, List.mem_cons]; exact .inr among) (List.nodup_cons.mp apart.2.1).2
rests_on Beside.closes
'''+t[k:]
open(p,'w').write(t)
