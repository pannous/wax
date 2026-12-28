import re
p='knot/closing_making.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
a=t.index("/-- A field of the record is put beside"); b=t.index("rests_on making_put")
t=t[:a]+'''/-- The record and the map of containers change beside the checker. -/
noncomputable def closing (R T : Nat) (p : Nat × Nat × Nat) (fields : List (String × Value)) (keys : List Int) (values slots : List Value) : List (Nat × Object) := (R, .record "Making" fields) :: mapped "map<int, Turned>" T p keys values slots
/-- The checker with these changing. -/
abbrev Site.closes (s : Site) (R T : Nat) (p : Nat × Nat × Nat) : Site := s.with [R, T, p.1, p.2.1, p.2.2]
/-- A field of the record is put beside the checker. -/
theorem making_put (front : List (Nat × Object)) {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {values slots : List Value} {keys : List Int} {objects : List Object} (h : Beside world types s (front ++ closing R T p fields keys values slots) objects) (name : String) (value : Value) :
    Since world types (s.with (front.map (·.1) ++ [R, T, p.1, p.2.1, p.2.2])) objects types (objects.set R (.record "Making" (replaced name value fields))) ∧ Beside world types s (front ++ closing R T p (replaced name value fields) keys values slots) (objects.set R (.record "Making" (replaced name value fields))) :=
  Beside.changes_at front (place := R) (old := .record "Making" fields) (by exact h) (.record "Making" (replaced name value fields)) (by nofun)
'''+t[b:]
c=t.index("/-- `making`'s last statements. -/"); head,tail=t[:c],t[c:]
tail=tail.replace("filling C R T p fields' standing","closing R T p fields'").replace("filling C R T p fields standing","closing R T p fields").replace("s.fills C R T p","s.closes R T p").replace("[filling]","[closing]").replace("{written F t C R T : Nat}","{written F t R T : Nat}").replace("{standing values slots","{values slots").replace("making_put h","making_put [] h")
assert "C R T" not in tail
t=head+tail
open(p,'w').write(t)
p='knot/making_all.lean'; t=open(p).read()
r('''making_put (C := C) (T := T) (p := p) (keys := []) (values := []) (slots := []) (standing := items) (by exact h1) "cases''','''making_put [(C, .list items)] (T := T) (p := p) (keys := []) (values := []) (slots := []) (by exact h1) "cases''')
i=t.index("structure AllMade"); j=t.index("theorem making_goes")
seg=t[i:j].replace("C R T","R T").replace("(standing : List Value) ","").replace("filling R T p fields standing","closing R T p fields").replace("s.fills","s.closes")
t=t[:i]+seg+t[j:]
r("made C R T p fields standing keys values slots objects', value","made R T p fields keys values slots objects', value")
r("made C R T p fields standing keys values slots objects')","made R T p fields keys values slots objects')")
r("obtain ⟨written, among, rfl⟩ := List.mem_map.mp among","obtain ⟨written, from_, rfl⟩ := List.mem_map.mp among")
r("cases_fit written among other","cases_fit written from_ other")
r("  trace_state\n  sorry\nend",'''  have to_closes : Sees ((s.fills C R T p).seen objects7) ((s.closes R T p).seen objects7) := Site.with_sees (by simp)
  have h7' : Beside world types7 s (closing R T p fields7 keys7 values7 slots7) objects7 := h7.fewer (by simp [filling, closing]) (by
    have := h7.stands.checking.apart
    sorry)
  have to_end : Sees (hide own objects) ((s.closes R T p).seen objects7) := Sees.then to7 to_closes
  trace_state
  sorry
end''')
open(p,'w').write(t)
