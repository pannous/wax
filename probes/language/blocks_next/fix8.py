p='knot/enlarged.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
sub("/-- The λ of `added_for`","theorem CopiesCase.seen {levels : List Level} {args : List Term} {case : Case} {objects others : List Object} {value : Value} (sees : Sees objects others) (h : CopiesCase world nesting levels args case objects value) : CopiesCase world nesting levels args case others value :=\n  let ⟨made, declares, writes⟩ := h; ⟨made, declares, writes.seen sees⟩\n/-- The λ of `added_for`")
i=t.index("    trace_state\n    stop")
t=t[:i]+'''    have sees6 : Sees _ _ := all6.sees
    rw [as5] at sees6
    have undoing6 := undoing5.seen (Sees.then since5.sees sees6)
    have among_family := owns.among
    have long : ∀ case ∈ family.cases, ∀ made, world.declared case.id = some made → levels.length = made.levels.length := fun case is made declares => by
      obtain ⟨owner, other, declares', declares'', same⟩ := whole.families _ _ _ _ blocked among_family.1 among_family.2 is
      cases declares.symm.trans declares''
      exact (head_fits _ declares').trans same.symm
    onward places_copied (depth := depth) (Itemwise family.cases (CopiesCase world nesting levels args)) (Itemwise.lasts CopiesCase.seen) (by exact h6) (by exact places_there) (by intro place item at_; simp at at_) (fun less low => by
      rintro out results item types7 now at_ h7 globals_ world_ grown sees7 told
      have few : results.length < family.cases.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp [ints] at this; omega
      have case_is := List.getElem?_eq_getElem few
      generalize family.cases[results.length] = case at case_is
      obtain rfl : Value.int (results.length + 1) = item := by
        simp only [ints, List.getElem?_map, List.getElem?_range (count ▸ few), Option.map_some, Option.some.injEq] at at_
        rw [← at_, Int.add_comm]
      have all7 : Later (typedBy types) (typedBy types7) := by obtain ⟨_, rfl⟩ := grown; exact fun is => typedBy_later _ _ (all6.extends (since5.extends (since3.extends (all1.extends is))))
      rw [as5] at sees7
      have from0 : Sees _ _ := Sees.then sees5 (Sees.then sees6 sees7)
      refine (case_copied_goes whole less (place := results.length) (case := case) h7 (undoing6.moved (fun _ _ _ is => List.mem_cons_of_mem _ is) sees7) (fun one among => all7 (known0 one among)) (head_.seen from0) (hx0.seen from0) closed blocked owns case_is
        (cases_there.seen from0 fun _ _ is => is.seen from0) (long case (List.mem_of_getElem? case_is))).beside_so fun types8 objects8 value more8 sees8 is => ?_
      exact told.next CopiesCase.seen sees8 case_is is)
    trace_state
    stop
'''
open(p,'w').write(t)
