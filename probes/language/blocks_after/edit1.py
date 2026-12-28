import re,glob
def ed(p,*rs):
    s=open(p).read()
    for a,b,*n in rs:
        n=n[0] if n else 1
        assert s.count(a)==n,(p,s.count(a),a[:150]); s=s.replace(a,b)
    open(p,'w').write(s)
ed('enrolled.lean',
 ("  /-- a promise may wait for its declaration -/\n  waits : Bool\n",""),
 ("  keeps : Rests → Prop := fun _ => True\n","  keeps : Rests → Prop := fun _ => True\n  /-- the ids that may be promised a declaration -/\n  waits : Int → Prop := fun _ => False\n/-- No promise waits for its declaration. -/\ndef Roll.Calm (r : Roll) : Prop := ∀ id, ¬ r.waits id\n"),
 ("world.Assumes id ∧ r.waits = true","world.Assumes id ∧ r.waits id"),
)
s=open('enrolled.lean').read()
i=s.index("/-- In the world with this declaration too, whatever part"); 
s=s[:i]+'''/-- More ids may wait. -/
theorem Enrolled.waiting {world : World} {r : Roll} {objects : List Object} {waits : Int → Prop} (h : Enrolled world r objects) (more : ∀ id, r.waits id → waits id) : Enrolled world { r with waits } objects := by
  refine ⟨h.single, h.inside, fun p => ?_⟩
  have fact := h.facts p
  cases p with
  | promised => obtain ⟨keys, values, is, all⟩ := fact; exact ⟨keys, values, is, fun id among => ⟨(all id among).1, more _ (all id among).2⟩⟩
  | _ => exact fact
'''+s[i:]
open('enrolled.lean','w').write(s)
ed('enrolling.lean',
 ("r.waits = true ∧ r.Promised","r.waits id ∧ r.Promised"),
 ("world.block id = none ∧ r.waits = true)) :=","world.block id = none ∧ r.waits id)) :="),
 ("/-- With its log telling of one more declaration the","""theorem Unpromised.unwaited {objects : List Object} {id : Int} (h : Unpromised world r objects id) : Unpromised world (r.unwaited id) objects id :=
  let ⟨keys, values, is, gone, all⟩ := h; ⟨keys, values, is, gone, fun other among => ⟨(all other among).1, (all other among).2, fun same => gone (same ▸ among)⟩⟩
theorem Enrolled.unwaited {objects : List Object} {id : Int} (h : Enrolled world r objects) (free : Unpromised world r objects id) : Enrolled world (r.unwaited id) objects := by
  refine ⟨h.single, h.inside, fun p => ?_⟩
  have fact := h.facts p
  cases p with
  | promised => let ⟨keys, values, is, _, all⟩ := free.unwaited; exact ⟨keys, values, is, all⟩
  | _ => exact fact
/-- What is not declared waits for no declaration. -/
theorem Enrolled.unknown {objects : List Object} {id : Int} (h : Enrolled world r objects) (none : world.declared id = .none) : Unpromised world r objects id :=
  let ⟨keys, values, is, all⟩ := h.facts .promised
  ⟨keys, values, is, fun among => (by obtain ⟨⟨_, known, _⟩, _⟩ := all id among; rw [none] at known; cases known), all⟩
theorem Goes.unwaited {state after : State} {id : Int} (h : Goes world r state after) (free : Unpromised world r after.objects id) : Goes world (r.unwaited id) state after := ⟨h.globals, h.output, h.sees, h.enrolled.unwaited free⟩
theorem Goes.waiting {waits : Int → Prop} {state after : State} (h : Goes world r state after) (more : ∀ id, r.waits id → waits id) : Goes world { r with waits } state after := ⟨h.globals, h.output, h.sees, h.enrolled.waiting more⟩
/-- With its log telling of one more declaration the"""),
 ("/-- No promise of this id is left. -/","/-- The same places, where this id waits for no declaration. -/\nabbrev Roll.unwaited (r : Roll) (id : Int) : Roll := { r with waits := fun other => r.waits other ∧ other ≠ id }\n/-- No promise of this id is left. -/"),
)
for f in ['given_ids','grounds','inductive_declared','quotients_told','together','whole_environment','program_start']:
    s=open(f+'.lean').read(); s=s.replace("r.waits = false","r.Calm"); open(f+'.lean','w').write(s)
ed('given_ids.lean',("fun calm => absurd (waits.symm.trans calm) (by nofun)","fun calm => absurd waits (calm _)"))
s=open('fresh_environment.lean').read()
s=s.replace("(Roll.new n waits)","(Roll.new n)").replace("Roll.new objects.length waits","Roll.new objects.length").replace("Roll.new state.objects.length waits","Roll.new state.objects.length").replace(" (waits : Bool)","").replace(" {waits : Bool}","").replace("  waits := waits\n","").replace("environment_enrolled waits","environment_enrolled").replace("environment_new_sees waits","environment_new_sees")
assert not re.search(r"\bwaits\b",s),re.findall(r".*\bwaits\b.*",s)
open('fresh_environment.lean','w').write(s)
A='admitting.lean'
s=open(A).read(); i=s.index("theorem added_told"); j=s.index("rests_on added_told"); b=s[i:j]
def r(a,c,n=1):
    global b
    assert b.count(a)==n,(b.count(a),a[:100]); b=b.replace(a,c)
r("Goes (world.with id declared block) r state after","Goes (world.with id declared block) (r.unwaited id) state after")
r("      have so_far := grown.then removed\n","      have removed := removed.unwaited free_\n      have free_ := free_.unwaited\n      have so_far : Goes world (r.unwaited place) _ _ := ⟨removed.globals.trans grown.globals, removed.output.trans grown.output, Sees.then grown.sees removed.sees, removed.enrolled⟩\n")
r("have free_ : Unpromised world r (((objects","have free_ : Unpromised world (r.unwaited place) (((objects")
s_n=b.count("h.lengthened"); print(s_n, b.count("(h.past listed)"))
b=b.replace("h.lengthened","(h.unwaited (h.unknown (h.past listed))).lengthened")
s=s[:i]+b+s[j:]
s=s.replace("fun _ _ ⟨id, a, b, c, _, d⟩ => ⟨id, a, b, c, d⟩","fun _ _ ⟨id, a, b, c, _, free, goes⟩ => ⟨id, a, b, c, free, goes.waiting fun _ is => is.1⟩")
open(A,'w').write(s)
