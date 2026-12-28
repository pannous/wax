import re
L='[("c", Value.object s.checker), ("block", w), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)]'
def edit(p,subs):
    t=open(p).read()
    for a,b,*n in subs:
        n=n[0] if n else 1
        assert t.count(a)==n,(p,a[:80],t.count(a)); t=t.replace(a,b)
    open(p,'w').write(t)
edit('knot/nesting.lean',[
 ('  record : sight[u]? = some (.record "Unnesting" [("c", .object s.checker), ("block", w), ("parameters", p), ("types", .object T), ("containers", .object C), ("added", .object A)])',
  '  record : ∃ fields, (u, .record "Unnesting" fields) ∈ held ∧ ∀ name, fields.lookup name = '+L+'.lookup name'),
 ('(among_ : ∀ object, (T, object) ∈ held → (T, object) ∈ held\')','(among_ : ∀ place ∈ [u, T], ∀ object, (place, object) ∈ held → (place, object) ∈ held\')'),
 ('⟨sees record (by nofun), parameters.seen sees, variables, among_ _ is','⟨let ⟨fields, is, reads⟩ := record; ⟨fields, among_ _ (by simp) _ is, reads⟩, parameters.seen sees, variables, among_ _ (by simp) _ is'),
 ('h.moved (fun _ is => is) sees\n','h.moved (fun _ _ _ is => is) sees\n/-- The fields of its record, as they stand now. -/\ntheorem Undoing.reads {nesting : Nesting} {held : List (Nat × Object)} {sight objects : List Object} {u : Nat} {w p : Value} {T C A : Nat} (h : Undoing nesting s held sight u w p T C A) (beside : Beside world types s held objects) (now : State) (field : String) (still : now.objects = objects) :\n    now.part field (.object u) = '+L+'.lookup field :=\n  let ⟨_, among_, is⟩ := h.record; (part_is (beside.is among_) now field still).trans (is field)\n'),
 ("part_is (hide_sees undoing'.record (by nofun)) (State","undoing'.reads beside (State"),
 ("part_is (hide_sees undoing.record (by nofun)) (State","undoing.reads h (State"),
 ("part_is (hide_sees undoing5.record (by nofun)) (State","undoing5.reads h5 (State"),
])
t=open('knot/undone.lean').read()
i=t.index("/-- The fields of the record, wherever"); j=t.index("/-- Closed over the block's parameters, each binder of its")
open('knot/undone.lean','w').write(t[:i]+t[j:])
edit('knot/undone.lean',[("part_is (hide_sees undoing.record (by nofun)) (State","undoing.reads h (State",2)])
edit('knot/enlarged.lean',[
 ("part_is (hide_sees undoing.record (by nofun)) (State","undoing.reads h (State"),
 ("  apart : T ≠ C ∧ T ≠ A ∧ C ≠ A","  apart : [u, T, C, A].Nodup"),
 ("one.1 ∈ [T, C, A] → one ∈ held'","one.1 ∈ [u, T, C, A] → one ∈ held'"),
 ("h.undoing.moved (fun _ is => among_ _ is (by simp)) sees","h.undoing.moved (fun _ place _ is => among_ _ is (by simp only [List.mem_cons, List.not_mem_nil, or_false] at place ⊢; rcases place with rfl | rfl <;> simp)) sees"),
 ("  only : Only [T, C, A] held held'","  only : Only [u, T, C, A] held held'"),
 ("  have reads {objects : List Object} (sees : Sees ((s.by held).seen state.objects) objects) := part_is (sees undone.undoing.record (by nofun))\n","  have reads {types : List Term} {objects : List Object} (h : Beside world types s held objects) := undone.undoing.reads h\n"),
 ("reads hide_sees","reads h",2),
 ("only its three lists changed","only it and its three lists changed"),
])
t=open('knot/enlarged.lean').read()
for a,b in (("since","h1"),("(since.then since2)","h2"),("since0","h0"),("all1","h1")):
    t=t.replace(f"reads (Sees.then {a}.sees hide_sees)",f"reads {b}")
# put
i=t.index("/-- A field set to what it is"); j=t.index("/-- A case as the added type has it")
t=t[:i]+'''/-- A field of the record set to what it is: the record stands, though not as the same object. -/
theorem Undoing.put {sight : List Object} {state : State} (undoing : Undoing nesting s held sight u w p T C A) (apart : T ≠ u) (h : Beside world types s held state.objects) {field : String} {value : Value}
    (same : '''+L+'''.lookup field = some value) :
    ∃ held' objects', state.changed field [.object u, value] = ({ state with objects := objects' }, .value value) ∧ Only [u] held held' ∧ Since world types (s.by held) state.objects types objects' ∧ Beside world types s held' objects' ∧ Undoing nesting s held' sight u w p T C A := by
  obtain ⟨fields, among_, is⟩ := undoing.record
  obtain ⟨held', only, now, since, h'⟩ := h.turned among_ (.record "Unnesting" (replaced field value fields)) (by nofun)
  refine ⟨held', _, by simp only [State.changed, h.is among_], only, since, h', ⟨_, now, fun name => ?_⟩, undoing.parameters, ?_⟩
  · rw [lookup_replaced]; split
    · next is' => rw [is', same]
    · exact is name
  · obtain ⟨variables, is, rest⟩ := undoing.types
    exact ⟨variables, only.stays is (by simpa using apart), rest⟩
'''+t[j:]
i=t.index("    have record3 := undone"); j=t.index("    obtain ⟨list, case_items, rfl")
t=t[:i]+'''    obtain ⟨apart_u, apart_T, apart_C⟩ : (u ≠ T ∧ u ≠ C ∧ u ≠ A) ∧ (T ≠ C ∧ T ≠ A) ∧ C ≠ A := by simpa [and_assoc] using undone.apart
    have undoing3 := undone.undoing.moved (held' := held3) (fun place is object among_ => only3.stays among_ (by rcases List.mem_pair.mp is with rfl | rfl <;> simp [apart_u, apart_T])) sees3
    obtain ⟨held5, objects5, put5, only5, since5, h5, undoing5⟩ := undoing3.put (state := State.mk locals state.globals objects3 state.world) (Ne.symm apart_u.1) h3 (field := "containers") rfl
    trace_state
    stop
'''+t[j:]
open('knot/enlarged.lean','w').write(t)
