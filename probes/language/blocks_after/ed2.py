p='knot/standing_cases.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
r("∧ items.length = block.families.length ∧\n        ∀ (place : Nat) family,","∧ items.length = block.families.length ∧\n        Sees ((s.by held).seen state.objects) ((s.by ((out, .list items) :: held)).seen objects') ∧ ∀ (place : Nat) family,")
r("(depth := 0) (Itemwise block.families fun family objects value => AllHeld objects (family.standing levels) value) (Itemwise.lasts fun sees is => is.seen sees)",
"(depth := 0) (fun results types objects => Itemwise block.families (fun family objects value => AllHeld objects (family.standing levels) value) results types objects ∧ Sees ((s.by held).seen state.objects) objects)\n    (fun later sees told => ⟨Itemwise.lasts (fun sees is => is.seen sees) later sees told.1, told.2.then sees⟩)")
r("(by intro place item at_; simp at at_) ?_) ?_","⟨by intro place item at_; simp at at_, fun there _ => there⟩ ?_) ?_")
r("told.next (fun sees is => is.seen sees) sees' family_is is","⟨told.1.next (fun sees is => is.seen sees) sees' family_is is, told.2.then sees'⟩")
r("long1, told⟩ := given","long1, told, sees1⟩ := given")
r("by simp at long; omega, fun place family is => ?_⟩","by simp at long; omega, sees1, fun place family is => ?_⟩")
open(p,'w').write(t)
p='knot/making_all.lean'; t=open(p).read()
r("rests_on record_shared\ntheorem cases_closure","theorem cases_closure")
r("h1, count, each⟩\n","h1, count, sees1, each⟩\n")
r("since1.extends ?_ h2","since1.extends (sees1.then since2.sees) h2")
r("  · trace_state\n    sorry\n  · rw [List.getElem?_map] at at_\n    obtain ⟨family, family_is, rfl⟩ := Option.map_eq_some_iff.mp at_\n    obtain ⟨item, item_is, held_⟩ := each place family family_is\n    exact","  rw [List.getElem?_map] at at_\n  obtain ⟨family, family_is, rfl⟩ := Option.map_eq_some_iff.mp at_\n  obtain ⟨item, item_is, held_⟩ := each place family family_is\n  exact")
a=t.index("theorem cases_closure"); b=t.index("/-- What the record of a block's facts says beside"); seg=t[a:b]; t=t[:a]+t[b:]
r("theorem making_goes","rests_on record_shared\n"+seg+"theorem making_goes")
open(p,'w').write(t)
