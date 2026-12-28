p='knot/making_all.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("  have to4 :","""  have given_long : ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free).length = plain.types.length := by simp; omega
  replace writes4 : Writes ((s.by []).seen objects4) (plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)) b := writes4
  have to4 :""")
r("(Fit.all_closed given_fits) (by simp; omega) fun","(Fit.all_closed given_fits) (by simp; omega) fun")
r("  refine statement_next (containers_filled (block := plain.stood ((block.families.map fun family => .constant family.id levels) ++ news.map .free))","""  have stood_fits : ∀ type ∈ (plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free)).types, ∀ case ∈ type.cases, Fit world types6 0 case := by
    intro type among case inside
    obtain ⟨written, among, rfl⟩ := List.mem_map.mp among
    obtain ⟨other, inside, rfl⟩ := List.mem_map.mp inside
    exact Fit.placed given_fits6 (by rw [given_long]; exact ((cases_fit written among other inside).anywhere types6).under plain.types.length)
  refine statement_next (containers_filled (block := plain.stood ((block.families.map fun family => Term.constant family.id levels) ++ news.map Term.free))""")
r("(fun type among case inside => by\n      sorry)","stood_fits")
open(p,'w').write(t)
