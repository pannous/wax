def edit(f, pairs):
    s=open(f).read()
    for a,b in pairs:
        assert s.count(a)==1,(f,a[:90],s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
edit('forms.lean',[
("theorem Stops.loop {body : Form}","theorem Stops.count {key : String} {body : Form} (h : Stops program state [form] after outcome) : Stops program state [.count key form body] after outcome := h.under _ (by first_ends)\ntheorem Stops.loop {body : Form}"),
("theorem Ends.loop_done","""/-- A counted loop is its limit, then its rounds; nothing is said of one whose limit is too low. -/
theorem Ends.count {key : String} {limit : Form} {n : Int} {outcome : Outcome} (asked : Ends program state limit mid (.value (.int n))) (enough : leastLimit ≤ n)
    (rounds : Ends program (mid.counting key n) (counted key body) after outcome) : Ends program state (.count key limit body) after outcome := by
  obtain ⟨_, a, asked⟩ := asked; obtain ⟨ended, b, rounds⟩ := rounds
  refine ⟨ended, a + b + 1, ?_⟩
  have rounds := ends_from ⟨ended, rounds⟩ a
  rw [Nat.add_comm b a] at rounds
  simp only [run, ends_from ⟨by simp, asked⟩ b, ite_eq_left enough, rounds]
theorem Ends.count_unsaid {key : String} {limit : Form} {n : Int} (asked : Ends program state limit mid (.value (.int n))) (low : ¬ leastLimit ≤ n) : Ends program state (.count key limit body) mid (.stuck unsaid) := by
  obtain ⟨_, a, asked⟩ := asked
  exact ⟨by simp, a + 1, by simp only [run, asked, ite_eq_right low]⟩
/-- What a counted loop asks before a round, and how its place goes up. -/
theorem counted_asks {key : String} {n limit : Int} (at_ : state.read key = some (.int n)) (to : state.read (limitOf key) = some (.int limit)) :
    Ends program state (.prim "int.lt" [.name key, .name (limitOf key)]) state (.value (.truth (decide (n < limit)))) :=
  ⟨by simp, 2, by simp [run, runAll, at_, to, State.operate, operation]⟩
theorem counted_up {key : String} {n : Int} (at_ : state.read key = some (.int n)) :
    Ends program state (.set key (.prim "int.add" [.name key, .number 1])) (state.write key (.int (n + 1))) (.value (.int (n + 1))) :=
  ⟨by simp, 3, by simp [run, runAll, at_, State.operate, operation]⟩
theorem Ends.loop_done"""),
])
s=open('sound.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a[:100],s.count(a)); s=s.replace(a,b)
r("""    gives is the answer. -/""","""    gives is the answer. -/""",0) if False else None
i=s.index("/-- The run ends in a call that takes the function's place"); j=s.index("/-- The forms answer for their function")
s=s[:i]+'''/-- The run ends in a call that takes the function's place: the called function stands there with its arguments, and what it
    gives is the answer. Or nothing is said of the forms, so nothing of the run. -/
def Hands (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (gives : Ty) (answers : State → Language.Forms.Outcome → Prop) (s : store)
    (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ state' : State, ∃ key signature address values vs kind below, signatures.functions key = some signature ∧ signature.gives = gives ∧ m.FUNCS[signature.place.toNat]? = some address ∧
    StandAll heap final.1 signature.takes values vs ∧ Held heap state'.objects final.1 ∧ heap.Later s final.1 ∧ outcome = .tail kind (below ++ pushed vs ++ [.REF_FUNC_ADDR address]) ∧
    ∀ body done ending out, program.function key = some body → body.parameters.length = values.length →
      Language.Forms.Ends program { state' with locals := body.parameters.zip values } body.body done ending → Language.Forms.called ending = out → Language.Forms.Comes out →
      ∃ done', done'.objects = done.objects ∧ answers done' out) ∨ ∃ done, answers done (.stuck Language.Forms.unsaid)

theorem Hands.from {answers answers' : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives answers s1 final outcome) (later : heap.Later s s1)
    (is : ∀ {done out}, answers done out → answers' done out) : Hands program heap m signatures gives answers' s final outcome := by
  rcases hands with ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later', same, go⟩ | ⟨done, h⟩
  · refine .inl ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later.trans later', same, fun body done ending out defined fits ends gives comes => ?_⟩
    obtain ⟨done', objects, h⟩ := go body done ending out defined fits ends gives comes
    exact ⟨done', objects, is h⟩
  · exact .inr ⟨done, is h⟩

theorem Hands.same {answers answers' : State → Language.Forms.Outcome → Prop} (hands : Hands program heap m signatures gives answers s final outcome)
    (is : ∀ {done out}, answers done out → answers' done out) : Hands program heap m signatures gives answers' s final outcome := by
  rcases hands with ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later, same, go⟩ | ⟨done, h⟩
  · refine .inl ⟨state', key, signature, address, values, vs, kind, below, known, is_type, at_address, stand, held, later, same, fun body done ending out defined fits ends gives comes => ?_⟩
    obtain ⟨done', objects, h⟩ := go body done ending out defined fits ends gives comes
    exact ⟨done', objects, is h⟩
  · exact .inr ⟨done, is h⟩

'''+s[j:]
r("/-- What a run of code for these forms comes to:","""/-- The run does not go on after the code: it leaves as the forms do, or hands over to another function. -/
def Leaves (program : Program) (heap : Heap functions) (m : moduleinst) (signatures : Module) (size : Nat) (gives : Ty) (last : Bool) (labels : List Label)
    (forms : List Form) (state : State) (s : store) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  (∃ state' s' locals' ending, Stops program state forms state' ending ∧ heap.Later s s' ∧ final = (s', ⟨locals', m⟩) ∧
    Left heap size gives labels state' s' locals' ending outcome) ∨
  Hands program heap m signatures gives (Answers program last state forms) s final outcome
/-- What a run of code for these forms comes to:""")
r("""    Good heap size after state' s' locals' ∧ Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome) ∨
  (∃ state' s' locals' ending, Stops program state forms state' ending ∧ heap.Later s s' ∧ final = (s', ⟨locals', m⟩) ∧
    Left heap size gives labels state' s' locals' ending outcome) ∨
  Hands program heap m signatures gives (Answers program last state forms) s final outcome
""","""    Good heap size after state' s' locals' ∧ Within d (s', ⟨locals', m⟩) (pushed (vs ++ stack)) rest final outcome) ∨
  Leaves program heap m signatures size gives last labels forms state s final outcome
""")
# Hands.out
r("""  obtain ⟨state', key, signature, address, values, vs, kind, below, is, is_type, at_address, stand, held, later, rfl, go⟩ := hands
  cases leaves
""","""  rcases hands with ⟨state', key, signature, address, values, vs, kind, below, is, is_type, at_address, stand, held, later, rfl, go⟩ | said
  rotate_left
  · exact .inr said
  cases leaves
""")
r("  exact ⟨state', key, signature, address, values, vs, kind, stack ++ below,","  exact .inl ⟨state', key, signature, address, values, vs, kind, stack ++ below,")
# CallsMeet
r("""      Language.Forms.Ends program { state with locals := body.parameters.zip values } body.body state' ending ∧ heap.Later s s' ∧ Held heap state'.objects s' ∧
      ((""","""      Language.Forms.Ends program { state with locals := body.parameters.zip values } body.body state' ending ∧ (Language.Forms.called ending = .stuck Language.Forms.unsaid ∨ heap.Later s s' ∧ Held heap state'.objects s' ∧
      ((""")
r("        final = (s', own) ∧ Falls heap s' (Language.Forms.called ending) outcome)\n","        final = (s', own) ∧ Falls heap s' (Language.Forms.called ending) outcome))\n")
r("or the body raises or stops, and the run with it. -/","or the body raises or stops, and the run with it; or nothing is said of the body. -/")
# loop
i=s.index("/-- Every finished run of a loop comes to that"); j=s.index("  intro d\n  induction d using Nat.strongRecOn with\n  | _ d lower =>\n  intro low state")
s=s[:i]+'''/-- Every finished run of a loop comes to that, by its height: the next round is lower. The code before a round puts the opposite
    of the loop's condition on the stack. `kept`: what holds before each round, where the run is no higher than so much. -/
theorem loop_meets {condition body : Form} {test round : List instr} (kept : Nat → State → Prop) (lowered : ∀ {d e state}, e ≤ d → kept d state → kept e state)
    (asks : ∀ {d state s locals rest final outcome}, d ≤ top → heap.ready s → Good heap size slots state s locals → kept d state → Within d (s, ⟨locals, m⟩) [] (test ++ rest) final outcome →
      (∃ yes state' s' locals', Language.Forms.Ends program state condition state' (.value (.truth yes)) ∧ heap.Later s s' ∧ Good heap size between state' s' locals' ∧
        Within d (s', ⟨locals', m⟩) (pushed [number (.I32 (boolToU32 !yes))]) rest final outcome) ∨
      Leaves program heap m signatures size gives false (.arm :: .arm :: labels) [condition] state s final outcome)
    (runs : ∀ {d state s locals rest final outcome}, d ≤ top → heap.ready s → Good heap size between state s locals → kept (d + 1) state → Within d (s, ⟨locals, m⟩) (pushed []) (round ++ rest) final outcome →
      Meets program heap m signatures size gives false (.round slots :: .exit slots isOpen :: labels) [body] [type] after state s d [] rest final outcome)
    (asked_keeps : ∀ {d state state'}, kept d state → Language.Forms.Ends program state condition state' (.value (.truth true)) → kept d state')
    (round_keeps : ∀ {d state state' ending}, kept (d + 1) state → Language.Forms.Ends program state body state' ending → kept d state')
    (shut : isOpen = false → condition = .truth true) (asked_grows : ∀ {key entry}, slots.lookup key = some entry → between.lookup key = some entry) (round_grows : ∀ {key entry}, between.lookup key = some entry → after.lookup key = some entry) :
    ∀ d ≤ top, ∀ {state : State} {s locals final inside}, heap.ready s → Good heap size slots state s locals → kept d state →
      Within d (s, ⟨locals, m⟩) [] [.LOOP (._RESULT none) (test ++ (.BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))] final inside →
      Rounds program heap m signatures size gives last isOpen labels (.loop condition body) slots state s d final inside := by
'''+s[j:]
r("  intro low state s locals final outcome ready good h\n  obtain ⟨least, mid","  intro low state s locals final outcome ready good keeps h\n  obtain ⟨least, mid")
r("""  rcases asks (stack := []) low ready good run with ⟨state1, s1, locals1, _, _, give1, stand1, later1, good1, run⟩ |""","""  rcases asks low ready good (lowered (Nat.le_of_lt less) keeps) run with ⟨yes, state1, s1, locals1, asked1, later1, good1, run⟩ |""")
r("""  · cases stand1 with | cons value none =>
    cases none
    cases value with | @truth yes =>
    have run := jump_ends (straight_ends (stack' := [number (.I32 (boolToU32 !yes))]) (locals' := locals1) (code := [.TESTOP (.inn .I32) .EQZ]) (by cases yes <;> rfl) run)
""","""  · have run := jump_ends run
""")
s=s.replace("(one ++ (.TESTOP (.inn .I32) .EQZ :: .BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))]","(test ++ (.BR_IF 1 :: (round ++ (dropped type ++ [.BR 0]))))]")
r("cases (give1.ends.same .truth).2","cases (asked1.same .truth).2")
r(".loop_done give1.ends, later1, good1.fewer asked_grows",".loop_done asked1, later1, good1.fewer asked_grows")
r("      replace run : Within least","      have keeps1 := asked_keeps (lowered less keeps) asked1\n      replace run : Within least")
r(".loop_round give1.ends ends (by rw [goes]; exact next)",".loop_round asked1 ends (by rw [goes]; exact next)")
r("lower least less low later2.1 good2 (by simpa using h)","lower least less low later2.1 good2 (round_keeps keeps1 ends) (by simpa using h)")
r("rcases runs low later1.1 good1 run with","rcases runs low later1.1 good1 keeps1 run with")
s=s.replace("Ends.loop_round give1.ends","Ends.loop_round asked1").replace(".loop_round give1.ends stop.ends",".loop_round asked1 stop.ends")
r("theorem compiled_meets {gives : Ty} (carries : Carries program functions m heap signatures) (calls","theorem compiled_meets {gives : Ty} (carries : Carries program functions m heap signatures) (short : top ≤ 2 ^ 62) (calls")
r("""    rcases loop_meets cond_ih body_ih shut asked.grows again.grows _ (by omega) ready good run with""","""    rcases loop_meets (fun _ _ => True) (fun _ _ => trivial) (fun low ready good _ run => ?_) (fun low ready good _ run => body_ih low ready good run) (fun _ _ => trivial) (fun _ _ => trivial)
      shut asked.grows again.grows _ (by omega) ready good trivial (test := _ ++ [.TESTOP (.inn .I32) .EQZ]) (by simpa using run) with""")
open('sound.lean','w').write(s)
