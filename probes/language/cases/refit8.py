exec(open('../refit7.py').read().split("edit('rows.lean'")[0])
edit('sound.lean',[
("  | loop asked again shut cond_ih body_ih =>","  | @loop _ _ _ one _ _ _ _ _ _ _ asked again shut cond_ih body_ih =>"),
("(fun low ready good _ run => ?_) (fun low ready good _ run => body_ih low ready good run)","""(fun low ready good _ run => by
        rw [List.append_assoc] at run
        rcases cond_ih (stack := []) low ready good run with ⟨state1, s1, locals1, _, _, give1, stand1, later1, good1, run⟩ | leaves
        · cases stand1 with | cons value none =>
          cases none
          cases value with | @truth yes =>
          exact .inl ⟨yes, state1, s1, locals1, give1.ends, later1, good1, straight_ends (code := [.TESTOP (.inn .I32) .EQZ]) (by cases yes <;> rfl) run⟩
        · exact .inr leaves) (fun low ready good _ run => body_ih low ready good run)"""),
("asked.grows again.grows _ (by omega) ready good trivial (test := _ ++","asked.grows again.grows least (by omega) ready good trivial (test := one ++"),
("  | @count _ limit one between key limit_place place body type round after last asked","  | @count labels slots limit one between key limit_place place body type round after last asked"),
])
