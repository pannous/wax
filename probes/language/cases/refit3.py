def edit(f, pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
edit('forms.lean',[
("""/-- A counted loop once its limit is known: while the place lies below it, the place goes up by one and the body runs. -/
def counted (key : String) (limit : Int) (body : Form) : Form :=
  .loop (.prim "int.lt" [.name key, .number limit]) (.block [.set key (.prim "int.add" [.name key, .number 1]), body])
""","""/-- The name a counted loop keeps its limit under, beside its place's. -/
def limitOf (key : String) : String := key ++ "·limit"
/-- A counted loop once its limit is kept: while the place lies below it, the place goes up by one and the body runs. -/
def counted (key : String) (body : Form) : Form :=
  .loop (.prim "int.lt" [.name key, .name (limitOf key)]) (.block [.set key (.prim "int.add" [.name key, .number 1]), body])
/-- The names a counted loop starts with. -/
def State.counting (state : State) (key : String) (limit : Int) : State := (state.write (limitOf key) (.int limit)).write key (.int 0)
/-- The least limit of which a counted loop's meaning is said: a machine word counts, and below this one a word is a big int's place. -/
def leastLimit : Int := -2 ^ 62
"""),
("      | (state, .value (.int limit)) => run program depth (state.write key (.int 0)) (counted key limit body)\n",
"""      | (state, .value (.int limit)) =>
        if leastLimit ≤ limit then run program depth (state.counting key limit) (counted key body) else (state, .stuck "a count to a limit below every word")
"""),
("""  | stopped {why : String} : Comes (.stopped why)
""","""  | stopped {why : String} : Comes (.stopped why)
  | stuck {why : String} : Comes (.stuck why)
"""),
])
edit('forms_meet.lean',[
("∃ limit, value = .int limit ∧ Meets program (counted key limit body) (state.write key (.int 0)) post","∃ limit, value = .int limit ∧ leastLimit ≤ limit ∧ Meets program (counted key body) (state.counting key limit) post"),
("obtain ⟨limit, rfl, last, outcome,","obtain ⟨limit, rfl, enough, last, outcome,"),
("    simp only [run, ends_from ends (by simp) b, ran]\n  | prim","    simp only [run, ends_from ends (by simp) b, ite_eq_left enough, ran]\n  | prim"),
])
edit('lists.lean',[
("  refine ⟨_, rfl, Meets.loop (fun rest now => ∃ done, rest + done = count ∧ now.read (variable% \"at·\" ∈ \"list (Range) -> list<int>\") = some (.int done) ∧",
 "  refine ⟨_, rfl, by simp only [leastLimit]; omega, Meets.loop (fun rest now => ∃ done, rest + done = count ∧ now.read (variable% \"at·\" ∈ \"list (Range) -> list<int>\") = some (.int done) ∧ now.read (limitOf (variable% \"at·\" ∈ \"list (Range) -> list<int>\")) = some (.int (last - first + 1)) ∧"),
("rintro rest now ⟨done, whole, at_, held,","rintro rest now ⟨done, whole, at_, limit, held,"),
("    round_does [at_, held, out]\n    refine ⟨fun more","    simp only [limitOf, String.reduceAppend] at limit\n    round_does [at_, limit, limitOf, held, out]\n    refine ⟨fun more"),
("[read_objects, locals_read, out, held, globals, output]\n      exact ⟨rest - 1, by omega, done","[read_objects, locals_read, limit, out, held, globals, output]\n      exact ⟨rest - 1, by omega, done"),
])
