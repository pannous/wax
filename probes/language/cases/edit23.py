exec(open("../edit5.py").read().split('edit("calls"')[0])
edit("standing",[("  | absent | boxed => exact always _ rfl\n","  | absent | boxed => exact always _ rfl\n  | narrow is => exact is\n")])
p=Path("crossing.lean"); t=p.read_text()
i=t.index("theorem load_crosses"); t=t[:i]+'''theorem Heap.Calm.same {s : Memory} (ready : heap.ready s) : heap.Calm s s := ⟨.same ready, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
/-- What is shared with the host changes by the operation alone. -/
theorem borders {state : State} (is : Language.Forms.outside state.world operation values = (world', ending))
    (same : state.operate operation values = ({ state with world := (Language.Forms.outside state.world operation values).1 }, (Language.Forms.outside state.world operation values).2) := by rfl) :
    state.operate operation values = ({ state with world := world' }, ending) := by rw [same, is]
/-- Nothing is said of a word that is no address, or of an address past the memory. -/
theorem past {state : State} (is : (Language.Forms.outside state.world operation values).2 = .stuck why) (which : why = pastWord ∨ why = pastMemory)
    (same : state.outgrown operation values = (match (Language.Forms.outside state.world operation values).2 with
      | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2)
      | .stuck why => decide (why = Language.Forms.pastText ∨ why = pastWord ∨ why = pastMemory)
      | _ => false) := by rfl) : state.outgrown operation values = true := by
  rw [same, is]; rcases which with rfl | rfl <;> simp

theorem load_crosses {s : Memory} {state : State} {stack : List val} (ready : heap.ready s) (outside : heap.outside s state.world) (at_memory : m.MEMS[0]? = some heap.memory)
    (stand : StandAll heap s [.narrow] values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (.LOAD .I32 none 0 ⟨2, 0⟩ :: widen :: rest) final outcome) :
    Crosses heap m state "i32.load" values (.small 32) s d locals stack rest final outcome := by
  obtain ⟨value, word, _, _, rfl, rfl, is, none⟩ := stand.narrow
  cases none
  cases value with
  | bare n => exact .inl (past (by rfl) (.inl rfl))
  | int n =>
    by_cases few : 0 ≤ n ∧ n < 2 ^ 32
    · cases reads : state.world.word (UInt32.ofNat n.toNat).toNat with
      | none => exact .inl (past (by simp only [Language.Forms.outside, low, if_pos few, reads]) (.inr rfl))
      | some got =>
        refine .inr ⟨state.world, s, .same ready, outside, .inl ⟨.int got, _, borders (by simp only [Language.Forms.outside, low, if_pos few, reads]), ?_, ?_⟩⟩
        rotate_left
        · rw [List.nil_append, List.singleton_append] at h
          have h := load_ends outside at_memory rfl (by rw [low_same ready is few]; exact reads) h
          exact looks_ends (code := [widen]) (locals' := locals) (stack' := int64 (UInt32.ofNat got).toUInt64 :: stack) (by simp [looks, widens, kind32, wide_word]) h
        · have small : got < 2 ^ 32 := by
            obtain ⟨fits, rfl⟩ := word_there reads
            have := number_few (bytes := (state.world.memory.drop (UInt32.ofNat n.toNat).toNat).take 4)
            rw [show (List.take 4 (state.world.memory.drop (UInt32.ofNat n.toNat).toNat)).length = 4 by simp; omega] at this
            exact this
          have := widened (heap := heap) ready (UInt32.ofNat got)
          rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt small] at this
    · exact .inl (past (by simp only [Language.Forms.outside, low, if_neg few]) (.inr rfl))
  | _ => exact is.elim

theorem store_crosses {s : Memory} {state : State} {stack : List val} (ready : heap.ready s) (outside : heap.outside s state.world) (at_memory : m.MEMS[0]? = some heap.memory)
    (stand : StandAll heap s [.narrow, .narrow] values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (.STORE .I32 none 0 ⟨2, 0⟩ :: rest) final outcome) :
    Crosses heap m state "i32.store" values .nothing s d locals stack rest final outcome := by
  obtain ⟨value, word, _, _, rfl, rfl, is, more⟩ := stand.narrow
  obtain ⟨value', word', _, _, rfl, rfl, is', none⟩ := more.narrow
  cases none
  cases value' with
  | bare n => cases value with
    | _ => first | exact is.elim | exact .inl (past (by rfl) (.inl rfl))
  | int n' => cases value with
    | bare n => exact .inl (past (by rfl) (.inl rfl))
    | int n =>
      by_cases few : 0 ≤ n ∧ n < 2 ^ 32
      · by_cases small : inWord n' = true
        · cases writes : state.world.put (UInt32.ofNat n.toNat).toNat (Language.Host.letters (UInt32.ofNat (n' % 2 ^ 32).toNat)) with
          | none => exact .inl (past (by simp only [Language.Forms.outside, low, if_pos few, small, if_true, writes, met]) (.inr rfl))
          | some world' =>
            have same : word'.toUInt32 = UInt32.ofNat (n' % 2 ^ 32).toNat := by
              apply UInt32.toNat_inj.mp
              rw [low_half ready is' (in_word small), UInt32.toNat_ofNat']; omega
            obtain ⟨_, outside', h⟩ := store_ends (word := word'.toUInt32) (address := word.toUInt32) (stack := stack) outside at_memory rfl (by rw [low_same ready is few, same]; exact writes) h
            exact .inr ⟨world', _, Heap.border ready outside outside' ⟨#[], by simp⟩, outside', .inl ⟨.nothing, [], borders (by simp only [Language.Forms.outside, low, if_pos few, small, if_true, writes, met]), .nothing, h⟩⟩
        · exact .inl (past (by simp only [Language.Forms.outside, low, if_pos few, if_neg small]) (.inl rfl))
      · exact .inl (past (by simp only [Language.Forms.outside, low, if_neg few]) (.inr rfl))
    | _ => exact is.elim
  | _ => exact is'.elim

theorem store_byte_crosses {s : Memory} {state : State} {stack : List val} (ready : heap.ready s) (outside : heap.outside s state.world) (at_memory : m.MEMS[0]? = some heap.memory)
    (stand : StandAll heap s [.narrow, .narrow] values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (.STORE .I32 (some .byte_i32) 0 ⟨0, 0⟩ :: rest) final outcome) :
    Crosses heap m state "i32.store8" values .nothing s d locals stack rest final outcome := by
  obtain ⟨value, word, _, _, rfl, rfl, is, more⟩ := stand.narrow
  obtain ⟨value', word', _, _, rfl, rfl, is', none⟩ := more.narrow
  cases none
  cases value' with
  | bare n => cases value with
    | _ => first | exact is.elim | exact .inl (past (by rfl) (.inl rfl))
  | int n' => cases value with
    | bare n => exact .inl (past (by rfl) (.inl rfl))
    | int n =>
      by_cases few : 0 ≤ n ∧ n < 2 ^ 32
      · by_cases small : inWord n' = true
        · cases writes : state.world.put (UInt32.ofNat n.toNat).toNat [UInt8.ofNat (n' % 2 ^ 8).toNat] with
          | none => exact .inl (past (by simp only [Language.Forms.outside, low, if_pos few, small, if_true, writes, met]) (.inr rfl))
          | some world' =>
            have same : UInt8.ofNat word'.toUInt32.toNat = UInt8.ofNat (n' % 2 ^ 8).toNat := by
              apply UInt8.toNat_inj.mp
              rw [low_half ready is' (in_word small), UInt8.toNat_ofNat', UInt8.toNat_ofNat']; omega
            obtain ⟨_, outside', h⟩ := store_byte_ends (word := word'.toUInt32) (address := word.toUInt32) (stack := stack) outside at_memory rfl rfl (by rw [low_same ready is few, same]; exact writes) h
            exact .inr ⟨world', _, Heap.border ready outside outside' ⟨#[], by simp⟩, outside', .inl ⟨.nothing, [], borders (by simp only [Language.Forms.outside, low, if_pos few, small, if_true, writes, met]), .nothing, h⟩⟩
        · exact .inl (past (by simp only [Language.Forms.outside, low, if_pos few, if_neg small]) (.inl rfl))
      · exact .inl (past (by simp only [Language.Forms.outside, low, if_neg few]) (.inr rfl))
    | _ => exact is.elim
  | _ => exact is'.elim
end Language.Wasm
'''; p.write_text(t)
