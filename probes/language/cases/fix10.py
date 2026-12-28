exec(open('../fix4.py').read().split("edit('standing.lean'")[0])
edit('named.lean',[
("""theorem same_texts (a b : String) : Gives exported (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := by
  intro state
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does

theorem level_same_there : exported.function""","""/-- The program with room without end or on a machine. -/
abbrev on (machine : Bool) : Program := { exported with machine }
theorem operates_on {machine : Bool} {state : State} {name : String} {values : List Value} :
    (on machine).operate state name values = if machine && state.outgrown name values then (state, .stuck unsaid) else state.operate name values := rfl
theorem same_texts_on (machine : Bool) (a b : String) : Gives (on machine) (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := by
  intro state
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [operates_on, State.outgrown]
theorem same_texts (a b : String) : Gives exported (key% "== (text, text) -> bool") [.text a, .text b] (.truth (a = b)) := same_texts_on false a b

variable {machine : Bool}
theorem level_same_there : (on machine).function"""),
("theorem level_same_is (a b : Level) : Gives exported (key%","theorem level_same_on (a b : Level) : Gives (on machine) (key%"),
("↓(same_texts name _).calls]","↓(same_texts_on machine name _).calls]"),
("exact ⟨fun is _ => is, fun no is => absurd is no⟩\nend Language.Kernel","exact ⟨fun is _ => is, fun no is => absurd is no⟩\ntheorem level_same_is (a b : Level) : Gives exported (key% \"level_same (Level, Level) -> bool\") [a.held, b.held] (.truth (a = b)) := level_same_on (machine := false) a b\nend Language.Kernel"),
])
