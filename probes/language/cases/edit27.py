from pathlib import Path
p=Path("crossing.lean"); t=p.read_text()
i=t.rindex("end Language.Wasm")
t=t[:i]+'''
/-- What a value of so many bits gives an operation that asks for an address. -/
theorem lows {s : Memory} (ready : heap.ready s) (is : Worded heap.holds s word value) (some_low : ∀ n, value = .int n → 0 ≤ n ∧ n < 2 ^ 32) (some_int : ∀ n, value ≠ .bare n) :
    ∃ n, value = .int n ∧ (0 ≤ n ∧ n < 2 ^ 32) ∧ word.toUInt32 = UInt32.ofNat n.toNat := by
  cases value with
  | int n => exact ⟨n, rfl, some_low n rfl, low_same ready is (some_low n rfl)⟩
  | bare n => exact absurd rfl (some_int n)
  | _ => exact is.elim

/-- A word that is a small int's, and one that is none's. -/
theorem worded_cases {s : Memory} (is : Worded heap.holds s word value) : (∃ n, value = .int n) ∨ ∃ n, value = .bare n := by
  cases value with
  | int n => exact .inl ⟨n, rfl⟩
  | bare n => exact .inr ⟨n, rfl⟩
  | _ => exact is.elim

theorem write_crosses {s : Memory} {state : State} {stack : List val} (ready : heap.ready s) (outside : heap.outside s state.world) (at_memory : m.MEMS[0]? = some heap.memory)
    (known : m.FUNCS[x.toNat]? = some address) (named : Hosted.function address = some "fd_write") (found : functions[address]? = some callee) (code : callee.CODE = .host ())
    (stand : StandAll heap s [.narrow, .narrow, .narrow, .narrow] values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (.CALL x :: widen :: rest) final outcome) :
    Crosses heap m state "fd_write" values (.small 32) s d locals stack rest final outcome := by
  obtain ⟨value1, word1, _, _, rfl, rfl, is1, more⟩ := stand.narrow
  obtain ⟨value2, word2, _, _, rfl, rfl, is2, more⟩ := more.narrow
  obtain ⟨value3, word3, _, _, rfl, rfl, is3, more⟩ := more.narrow
  obtain ⟨value4, word4, _, _, rfl, rfl, is4, none⟩ := more.narrow
  cases none
  rcases worded_cases is1 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases worded_cases is2 with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> rcases worded_cases is3 with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases worded_cases is4 with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
    try exact .inl (past (by rfl) (.inl rfl))
  by_cases few1 : 0 ≤ a ∧ a < 2 ^ 32
  case neg => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_right few1]) (.inr rfl))
  by_cases few2 : 0 ≤ b ∧ b < 2 ^ 32
  case neg => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few1, ite_eq_right few2]) (.inr rfl))
  by_cases few3 : 0 ≤ c ∧ c < 2 ^ 32
  case neg => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few1, ite_eq_left few2, ite_eq_right few3]) (.inr rfl))
  by_cases few4 : 0 ≤ e ∧ e < 2 ^ 32
  case neg => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few1, ite_eq_left few2, ite_eq_left few3, ite_eq_right few4]) (.inr rfl))
  cases writes : state.world.write (UInt32.ofNat a.toNat) (UInt32.ofNat b.toNat).toNat (UInt32.ofNat c.toNat).toNat (UInt32.ofNat e.toNat).toNat with
  | none => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few1, ite_eq_left few2, ite_eq_left few3, ite_eq_left few4, writes]) (.inr rfl))
  | some result =>
    obtain ⟨world', error⟩ := result
    rw [low_same ready is1 few1, low_same ready is2 few2, low_same ready is3 few3, low_same ready is4 few4] at h
    obtain ⟨_, more, outside', h⟩ := write_ends (stack := stack) outside at_memory known named (by rw [heap.functions_kept ready]; exact found) code writes h
    have calm := Heap.border ready outside outside' ⟨more, rfl⟩
    refine .inr ⟨world', _, calm, outside', .inl ⟨.int error.toNat, [int64 error.toUInt64], borders (by simp only [Language.Forms.outside, low, ite_eq_left few1, ite_eq_left few2, ite_eq_left few3, ite_eq_left few4, writes]), widened calm.later.1 error, ?_⟩⟩
    exact looks_ends (code := [widen]) (locals' := locals) (stack' := int64 error.toUInt64 :: stack) (by simp [looks, widens, kind32, wide_word]) h

theorem exit_crosses {s : Memory} {state : State} {stack : List val} (ready : heap.ready s) (outside : heap.outside s state.world)
    (known : m.FUNCS[x.toNat]? = some address) (named : Hosted.function address = some "proc_exit") (found : functions[address]? = some callee) (code : callee.CODE = .host ())
    (stand : StandAll heap s [.narrow] values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (.CALL x :: rest) final outcome) :
    Crosses heap m state "proc_exit" values .never s d locals stack rest final outcome := by
  obtain ⟨value, word, _, _, rfl, rfl, is, none⟩ := stand.narrow
  cases none
  rcases worded_cases is with ⟨n, rfl⟩ | ⟨n, rfl⟩
  case inr => exact .inl (past (by rfl) (.inl rfl))
  by_cases few : 0 ≤ n ∧ n < 2 ^ 32
  case neg => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_right few]) (.inr rfl))
  rw [low_same ready is few] at h
  obtain ⟨more, outside', rfl, rfl⟩ := exit_ends (stack := stack) outside known named (by rw [heap.functions_kept ready]; exact found) code h
  exact .inr ⟨_, _, Heap.border (memories := s.MEMS) ready outside outside' ⟨more, rfl⟩, outside', .inr ⟨⟨_, borders (by simp only [Language.Forms.outside, low, ite_eq_left few])⟩, rfl, rfl⟩⟩

/-- The code of an operation on the memory or of a call of the host's does what `host.lean` says. -/
theorem crosses {places : Places} {s : Memory} {state : State} {stack : List val} (finds : heap.Finds m places) (ready : heap.ready s) (outside : heap.outside s state.world)
    (known : places.crossing operation count = some (type, code)) (stand : StandAll heap s (List.replicate count .narrow) values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (code ++ rest) final outcome) :
    Crosses heap m state operation values type s d locals stack rest final outcome := by
  unfold Places.crossing at known
  split at known
  · cases known; exact load_crosses ready outside finds.memory stand h
  · cases known; exact store_crosses ready outside finds.memory stand h
  · cases known; exact store_byte_crosses ready outside finds.memory stand h
  · obtain ⟨x, there, is⟩ := Option.map_eq_some_iff.mp known
    cases is
    obtain ⟨address, callee, at_address, named, found, code⟩ := finds.outward _ _ there
    exact write_crosses ready outside finds.memory at_address named found code stand h
  · obtain ⟨x, there, is⟩ := Option.map_eq_some_iff.mp known
    cases is
    obtain ⟨address, callee, at_address, named, found, code⟩ := finds.outward _ _ there
    exact exit_crosses ready outside at_address named found code stand h
  · cases known
end Language.Wasm
'''
t=t[:t.index("/-- What a value of so many bits gives")]+t[t.index("/-- A word that is a small int's"):]
p.write_text(t)
