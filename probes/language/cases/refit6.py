s=open('checks.lean').read()
def r(a,b):
    global s
    assert s.count(a)==1,(a[:80],s.count(a)); s=s.replace(a,b)
r("    | [.leave], .BR label :: rest => match","""    | [.count key limit body], code => match self false labels slots [limit] code with
      | some ([.int], between, .LOCAL_SET limit_place :: .CONST (.I64 zero) :: .LOCAL_TEE place :: .DROP :: .BLOCK (._RESULT none) [.LOOP (._RESULT none) inside] :: rest) =>
        let known := counting between key limit_place place
        if zero = 0 ∧ between.takes (limitOf key) limit_place size .int ∧ Slots.takes ((limitOf key, limit_place, .int) :: between) key place size .int ∧
            body.writes key = false ∧ body.writes (limitOf key) = false then
          match after_code (count_done limit_place place ++ (.BR_IF 1 :: count_up place)) inside with
          | some round => match reads_round (fun isOpen => self false (.round known :: .exit known isOpen :: labels) known [body] round) 1 false true with
            | some _ => some ([.nothing], between, rest)
            | none => none
          | none => none
        else none
      | _ => none
    | [.leave], .BR label :: rest => match""")
r("      exact ⟨[_], rfl, .loop one_is other_is fun is => always_is (shut is)⟩\n","""      exact ⟨[_], rfl, .loop one_is other_is fun is => always_is (shut is)⟩
    · split at h <;> try cases h
      next inner =>
      dsimp only at h
      split at h <;> try cases h
      next is =>
      split at h <;> try cases h
      next head =>
      split at h <;> cases h
      next read =>
      obtain ⟨rfl, limit_takes, place_takes, alone⟩ := is
      obtain ⟨-, -, -, _, _, round⟩ := reads_round_is read
      obtain ⟨one, rfl, one_is⟩ := ih inner
      obtain ⟨other, same, other_is⟩ := ih round
      rw [after_code_is head, same]
      exact ⟨one ++ count_code _ _ (other ++ (dropped _ ++ [.BR 0])), by simp [count_code], .count one_is limit_takes place_takes other_is alone⟩
""")
open('checks.lean','w').write(s)
