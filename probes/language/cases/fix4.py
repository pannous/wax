import re
def edit(file, pairs):
    t=open(file).read()
    for a,b,*n in pairs:
        n=n[0] if n else 1
        assert t.count(a)==n,(file,t.count(a),a[:90]); t=t.replace(a,b)
    open(file,'w').write(t)
edit('standing.lean',[
("""      ∃ s' : Memory, heap.Later s s' ∧ Held heap (state.operate operation values).1.objects s' ∧
        ((∃ value""","""      state.outgrown operation values = true ∨ ∃ s' : Memory, heap.Later s s' ∧ Held heap (state.operate operation values).1.objects s' ∧
        ((∃ value"""),
("""outcome = .thrown exception) ∨
          (state.operate operation values).2 = .stuck Language.Forms.unsaid)""","""outcome = .thrown exception))"""),
("    and the value the operation gives, or it ends as the operation does. -/","    and the value the operation gives, or it ends as the operation does; nothing is said where that needs too much room. -/"),
])
edit('helpers.lean',[
(" else if items.length < Language.Forms.leastUnsaidLength then ({ state with objects := state.objects.set where_ (.list (items.set p.toNat given)) }, .value .nothing) else (state, .stuck Language.Forms.unsaid) := by"," else ({ state with objects := state.objects.set where_ (.list (items.set p.toNat given)) }, .value .nothing) := by"),
(" = if items.length < Language.Forms.leastUnsaidLength then ({ state with objects := state.objects.set where_ (.list (items ++ [given])) }, .value .nothing) else (state, .stuck Language.Forms.unsaid) := by"," = ({ state with objects := state.objects.set where_ (.list (items ++ [given])) }, .value .nothing) := by"),
("    · rw [ite_eq_left big] at operates\n      have small","    · have small"),
("  · rw [ite_eq_left big] at operates\n    have small","  · have small"),
("""    · rw [ite_eq_right big] at operates
      exact ⟨s, .same ready, by rw [operates]; exact objects, .inr (.inr (by rw [operates]))⟩
""","""    · exact .inl (by simp [State.outgrown, State.items, object, Nat.not_lt.mp big])
"""),
("""  · rw [ite_eq_right big] at operates
    exact ⟨s, .same ready, by rw [operates]; exact objects, .inr (.inr (by rw [operates]))⟩
""","""  · exact .inl (by simp [State.outgrown, State.items, object, Nat.not_lt.mp big])
"""),
("refine ⟨_, later.trans later', by rw [operates]","refine .inr ⟨_, later.trans later', by rw [operates]"),
("refine ⟨_, (later.trans later2).trans later3, by rw [operates]","refine .inr ⟨_, (later.trans later2).trans later3, by rw [operates]"),
(".inr (.inl ⟨rfl, _, exception, by rw [operates]; rfl, raised, rfl⟩)",".inr ⟨rfl, _, exception, by rw [operates]; rfl, raised, rfl⟩"),
("    exact ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet","    exact .inr ⟨s', quiet.later, by rw [operates]; exact objects.quiet quiet"),
])
edit('compiled.lean',[(".both, .either, .differing].find?",".both, .either, .differing, .shift_left, .shift_right].find?")])
i=0
t=open('sound.lean').read()
a=t.index("/-- A row's value is what the operation gives. -/"); b=t.index("/-- A row that divides by 0 stops. -/")
t=t[:a]+"""/-- On a machine an operation needs more room than it is said to have, or does what it does. -/
theorem operate_cases (machine : program.machine = true) (state : State) (operation : String) (values : List Value) :
    program.operate state operation values = (state, .stuck Language.Forms.unsaid) ∨ state.outgrown operation values = false ∧ program.operate state operation values = state.operate operation values := by
  unfold Program.operate
  cases outgrown : state.outgrown operation values <;> simp [machine]

/-- A row's value is what the operation gives. -/
theorem row_operates (known : rowOf operation = some row) (some_divisor : row.divides = true → b ≠ 0) (state : State) : state.operate operation [.int a, .int b] = (state, .value (row.gives a b)) := by
  have named : row.name = operation := by simpa using List.find?_some known
  subst named
  cases row <;> first | rfl | simp [Row.name, State.operate, Language.Forms.operation, Row.gives, some_divisor rfl]
theorem row_asked (known : rowOf operation = some row) (some_divisor : row.divides = true → b ≠ 0) {state : State} (fits : state.outgrown operation [.int a, .int b] = false) : row.asked a b := by
  refine ⟨some_divisor, fun n is => ?_⟩
  have means := row_operates (a := a) known some_divisor state
  have named : row.name = operation := by simpa using List.find?_some known
  have reads : state.outgrown operation [.int a, .int b] = match (state.operate operation [.int a, .int b]).2 with | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2) | _ => false := by
    subst named; cases row <;> rfl
  rw [reads, means, is] at fits
  simpa using fits
theorem row_means (right : row.right heap a b s value) : Stands heap s row.ty (row.gives a b) [value] := by
  cases row
  case below | not_above | above | not_below => rw [show value = _ from right]; exact .truth
  all_goals obtain ⟨word, rfl, holds⟩ := right; exact .int holds

"""+t[b:]
open('sound.lean','w').write(t)
edit('sound.lean',[
("  serves : heap.Serves m signatures.toPlaces\n","  /-- the forms are run on a machine, which has only so much room -/\n  machine : program.machine = true\n  serves : heap.Serves m signatures.toPlaces\n"),
("""    have asked := fun divides zero => stops ⟨divides, zero⟩
    obtain ⟨s2, value, fast, later2, right, h⟩ := row_runs _ (carries.serves.slow _) asked later1.1 one two places apart h
    obtain ⟨gives, means, stands⟩ := row_means known asked right
    exact .inl ⟨_, s2, _, _, [value], .cons (.prim give1 (means _) (by simp)) .nil, stands.all,""","""    have some_divisor := fun divides zero => stops ⟨divides, zero⟩
    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩
    · exact .unsaid give1 much
    obtain ⟨s2, value, fast, later2, right, h⟩ := row_runs _ (carries.serves.slow _) (row_asked known some_divisor fits) later1.1 one two places apart h
    exact .inl ⟨_, s2, _, _, [value], .cons (.prim give1 (same.trans (row_operates known some_divisor _)) (by simp)) .nil, (row_means right).all,"""),
("      obtain ⟨why, means⟩ : ∃ why, ∀ state : State, state.operate _ [.int a, .int 0]","      rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩\n      · exact .unsaid give1 much\n      obtain ⟨why, means⟩ : ∃ why, ∀ state : State, state.operate _ [.int a, .int 0]"),
("(Language.Forms.Ends.prim give1 (means _) (by simp))","(Language.Forms.Ends.prim give1 (same.trans (means _)) (by simp))",2),
(".cons (.prim give1 (means _) (by simp)) .nil",".cons (.prim give1 (same.trans (means _)) (by simp)) .nil"),
("    rcases bare_ends known","    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩\n    · exact .unsaid give1 much\n    rcases bare_ends known"),
("    have same : (u == v) = decide (a = b) := by rw [Bool.eq_iff_iff]; simpa using heap.one_word later1.1 one two\n    rw [same] at h\n","    have equals : (u == v) = decide (a = b) := by rw [Bool.eq_iff_iff]; simpa using heap.one_word later1.1 one two\n    rw [equals] at h\n    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩\n    · exact .unsaid give1 much\n"),
("(.prim give1 rfl (by simp))","(.prim give1 same (by simp))",2),
("    obtain ⟨s2, later2, h⟩ := equates later1.1 one two h\n","    obtain ⟨s2, later2, h⟩ := equates later1.1 one two h\n    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩\n    · exact .unsaid give1 much\n"),
("    obtain ⟨s2, later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, t, exception, is, raised, rfl⟩ | is⟩ := operates (state := state1) later1.1 good1.objects stand1 h\n","    rcases operate_cases carries.machine _ _ _ with much | ⟨fits, same⟩\n    · exact .unsaid give1 much\n    rcases operates (state := state1) later1.1 good1.objects stand1 h with much | ⟨s2, later2, held2, ⟨value, vs2, is, stands, h⟩ | ⟨rfl, t, exception, is, raised, rfl⟩⟩\n    · rw [much] at fits; cases fits\n"),
("(.prim (outcome := .value value) give1 (Prod.ext rfl is) (by simp))","(.prim (outcome := .value value) give1 (same.trans (Prod.ext rfl is)) (by simp))"),
("      rw [Language.Forms.operate_keeps]; exact","      rw [Language.Forms.State.operate_keeps]; exact"),
("give1 (Prod.ext rfl is) (by simp)).stops (by simp), later1.trans","give1 (same.trans (Prod.ext rfl is)) (by simp)).stops (by simp), later1.trans"),
("    · exact .inr (.inr (.inr ⟨_, .inl ⟨_, (Language.Forms.Ends.prim (outcome := .stuck Language.Forms.unsaid) give1 (Prod.ext rfl is) (by simp)).stops (by simp), rfl, .unsaid rfl⟩⟩))\n",""),
("    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (by simp only [State.operate, State.items, object]) (by simp)) .nil","    rcases operate_cases carries.machine _ _ _ with much | ⟨_, same⟩\n    · exact .unsaid give1 much\n    exact .inl ⟨_, s1, locals1, _, [_], .cons (.prim give1 (same.trans (by simp only [State.operate, State.items, object])) (by simp)) .nil"),
("/-- Out of a block: the jump was","""/-- An operation that needs too much room says nothing. -/
theorem Meets.unsaid {state state1 : State} (give : Give program state forms state1 values) (much : program.operate state1 operation values = (state1, .stuck Language.Forms.unsaid)) :
    Meets program heap m signatures size gives last labels [.prim operation forms] types after state s d stack rest final outcome :=
  .inr (.inr (.inr ⟨_, .inl ⟨_, (Language.Forms.Ends.prim (outcome := .stuck Language.Forms.unsaid) give much (by simp)).stops (by simp), rfl, .unsaid rfl⟩⟩))

/-- Out of a block: the jump was"""),
])
