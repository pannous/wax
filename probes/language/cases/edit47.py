p="a_host.lean"; s=open(p).read()
a=s.index("/-- A write leaves"); b=s.index("end Language.Host")
s=s[:a]+'''theorem letters_length (word : UInt32) : (letters word).length = 4 := by simp [letters]
/-- A write, once its bytes are named and its count's place lies in the memory. -/
theorem World.write_done {world : World} (named : world.named buffers count = some bytes) (inside : moved + 4 ≤ world.memory.length) :
    world.write file buffers count moved =
      let answer := world.answers world.seen.length
      some ({ world with
        memory := world.memory.take moved ++ letters (if answer.error = 0 then UInt32.ofNat (bytes.take answer.taken).length else answer.left) ++ world.memory.drop (moved + 4)
        seen := world.seen ++ [.wrote file (bytes.take answer.taken)] }, answer.error) := by
  simp only [World.write, named, Option.bind_eq_bind, Option.bind_some, World.put, letters_length, if_pos inside]; rfl

/-- A write leaves the memory alone but for the count it is asked to leave, and what it passes on are the first bytes of those it was given. -/
theorem World.write_keeps {world after : World} (h : world.write file buffers count moved = some (after, error)) :
    after.memory.length = world.memory.length ∧ (∀ place, place < moved ∨ moved + 4 ≤ place → after.memory[place]? = world.memory[place]?) ∧
      ∃ bytes taken, world.named buffers count = some bytes ∧ after.seen = world.seen ++ [.wrote file (bytes.take taken)] := by
  cases named : world.named buffers count with
  | none => simp [World.write, named] at h
  | some bytes =>
    by_cases inside : moved + 4 ≤ world.memory.length
    · rw [World.write_done named inside] at h
      cases h
      refine ⟨by simp [letters_length]; omega, fun place out => ?_, bytes, _, rfl, rfl⟩
      rcases out with low | high
      · simp only [List.append_assoc]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt low]
      · simp only []
        rw [List.getElem?_append_right (by simp [letters_length]; omega), List.getElem?_drop]
        congr 1; simp [letters_length]; omega
    · simp [World.write, named, World.put, letters_length, inside] at h
'''+s[b:]
a=s.index("  have done : World.write"); b=s.index("end Language.Wasm")
s=s[:a]+'''  have done := World.write_done (world := { memory := kept.BYTES.data.toList, answers := fun _ => willing.answers z.1.DATAS.size }) (file := file) (moved := moved.toNat) (by rw [same]; exact named) (by simpa using inside)
  refine ⟨_, .write (at_place rfl writes) memory there done, ?_⟩
  simp [List.take_of_length_le few]
'''+s[b:]
open(p,"w").write(s)
