p='knot/enlarged.lean'; t=open(p).read()
def sub(a,b,n=1):
    global t
    assert t.count(a)==n,(a[:70],t.count(a)); t=t.replace(a,b)
sub("theorem Undoing.put {sight : List Object} {state : State}","theorem Undoing.put {sight : List Object}")
sub("(apart : T ≠ u) (h : Beside world types s held state.objects)","(apart : T ≠ u) (h : Beside world types s held objects)")
sub("∃ held' objects', state.changed field [.object u, value] = ({ state with objects := objects' }, .value value) ∧ Only [u] held held' ∧ Since world types (s.by held) state.objects","∃ held' objects', (∀ now : State, now.objects = objects → now.changed field [.object u, value] = ({ now with objects := objects' }, .value value)) ∧ Only [u] held held' ∧ Since world types (s.by held) objects")
sub("by simp only [State.changed, h.is among_], only","fun now still => by simp only [State.changed, still, h.is among_], only")
sub("by rcases List.mem_pair.mp is with rfl | rfl <;> simp [apart_u, apart_T]","by simp only [List.mem_cons, List.not_mem_nil, or_false] at is; rcases is with rfl | rfl <;> simp [apart_u, apart_T]")
i=t.index("    obtain ⟨held5, objects5, put5"); 
t=t[:i]+'''    obtain ⟨held5, objects5, put5, only5, since5, h5, undoing5⟩ := undoing3.put (Ne.symm apart_u.1) h3 (field := "containers") rfl
    have as5 : s.by held5 = s.by held := only5.by.trans as3
    rw [as3] at since5
    have all5 := since1.then ((since2.then since3).then since5)
    have sees5 : Sees _ _ := all5.sees
    obtain ⟨list, case_items, rfl, listed, count, cases_each⟩ := id cases_there
    turning [State.listed, objects3_is, put5, u_is, container_is, read_made, write_made, List.lookup]
    refine (case_list_count _ (by exact hide_sees (sees5 listed (by nofun)) (by nofun)) _).mpr ?_
    turning []
    refine (range_makes _ _ _ _).mpr ?_
    turning []
    have made6 := h5.makes [.record "Range" [("from", .int 1), ("last", .int case_items.length)]]
    have ranges := h5.stands.sees_new (more := [.record "Range" [("from", .int 1), ("last", .int case_items.length)]]) (object := .record "Range" [("from", .int 1), ("last", .int case_items.length)]) (Nat.le_refl _) (by simp)
    onward Beside.goes (state := State.mk _ _ _ _) (by exact made6.2) fun places stands sees => stands.makes (range_list 1 case_items.length case_items.length (by omega) (State.hiding _ (State.mk _ _ _ _)) objects5.length (sees ranges (by nofun))) fun sees is => is.seen sees
    rintro _ _ ⟨types6, objects6, rfl, since6, h6, places_at, rfl, places_there⟩
    have all6 := made6.1.then since6
    turning [u_is, container_is, read_made, write_made]
    trace_state
    stop
end Language.Kernel
'''
open(p,'w').write(t)
