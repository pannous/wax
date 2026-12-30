/- What crosses the border between the program and its host: the code of the operations on the memory and of the calls of the host's functions, and
   that it does what `host.lean` says of them. -/
import patterns
import memory
namespace Language.Wasm
open _root_.Wasm Language.Words
variable [Hosted]
set_option linter.unusedSectionVars false
open Language.Forms (Value State Object inWord pastMemory pastWord low met)

/-- A byte read as a word. -/
def byte_read : loadop .I32 := .mk .S8 .U (by decide)
/-- The places where the module holds this function of the host's: one for each module it is made of that takes it in. -/
def Places.hosted (m : Places) (name : String) : List funcidx := (m.outward.filter (·.1 = name)).map (·.2)
theorem Places.hosted_is {m : Places} {name : String} (h : place ∈ m.hosted name) : (name, place) ∈ m.outward := by
  simp only [hosted, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨⟨_, _⟩, ⟨there, rfl⟩, rfl⟩ := h
  exact there
/-- The codes of an operation on so many words of 32 bits, each with the type of what it gives. -/
def Places.crossing (m : Places) : String → Nat → List (Ty × List instr)
  | "i32.load", 1 => [(.small 32, [.LOAD .I32 none 0 ⟨2, 0⟩, widen])]
  | "i32.load8_u", 1 => [(.small 32, [.LOAD .I32 (some byte_read) 0 ⟨0, 0⟩, widen])]
  | "i32.store", 2 => [(.nothing, [.STORE .I32 none 0 ⟨2, 0⟩])]
  | "i32.store8", 2 => [(.nothing, [.STORE .I32 (some .byte_i32) 0 ⟨0, 0⟩])]
  | "fd_write", 4 => (m.hosted "fd_write").map fun place => (.small 32, [.CALL place, widen])
  | "proc_exit", 1 => (m.hosted "proc_exit").map fun place => (.never, [.CALL place])
  | _, _ => []

variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst}

theorem StandAll.narrow (h : StandAll heap s (.narrow :: types) values vs) : ∃ value word values' vs', values = value :: values' ∧ vs = vs' ++ [number (.I32 word.toUInt32)] ∧ Worded heap.holds s word value ∧ StandAll heap s types values' vs' := by
  cases h with | cons one more => cases one with | narrow is => exact ⟨_, _, _, _, rfl, rfl, is, more⟩

/-- The lower half of a small int's word. -/
theorem low_half {s : Memory} (ready : heap.ready s) (is : heap.holds s word n) (small : Small n) : word.toUInt32.toNat = (n % 2 ^ 32).toNat := by
  have same := heap.small_word ready is small
  have := word.toNat_lt
  have whole : word.toBitVec.toNat = word.toNat := rfl
  rw [BitVec.toInt_eq_toNat_cond, whole] at same
  rw [UInt64.toNat_toUInt32]
  split at same <;> omega
theorem low_same {s : Memory} (ready : heap.ready s) (is : heap.holds s word n) (few : 0 ≤ n ∧ n < 2 ^ 32) : word.toUInt32 = UInt32.ofNat n.toNat := by
  apply UInt32.toNat_inj.mp
  rw [low_half ready is (by unfold Small; omega), UInt32.toNat_ofNat']
  omega

/-- What changes the memory and what the host has seen changes nothing else. -/
theorem Heap.border {s : Memory} (ready : heap.ready s) (before : heap.outside s world) (after : Outside heap.memory heap.start { s.tostore with MEMS := memories, DATAS := segments } world') (more : ∃ more, segments = s.DATAS ++ more) :
    heap.Calm s { s with MEMS := memories, DATAS := segments } :=
  let ⟨ready', numbers, texts⟩ := heap.beyond ready before after more
  ⟨⟨ready', numbers, texts, fun _ _ there _ => there, fun _ _ there => there⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- What a run of the code leaves: a value, or the end of the program. -/
def Crosses (heap : Heap functions) (m : moduleinst) (state : State) (operation : String) (values : List Value) (type : Ty) (s : Memory) (d : Nat) (locals : Locals) (stack : List val) (rest : List instr) (final : _root_.Wasm.state) (outcome : Outcome) : Prop :=
  state.outgrown operation values = true ∨ ∃ world', ∃ s' : Memory, heap.Calm s s' ∧ heap.outside s' world' ∧
    ((∃ value vs, state.operate operation values = ({ state with world := world' }, .value value) ∧ Stands heap s' type value vs ∧ Within d (s', ⟨locals, m⟩) (pushed (vs ++ stack)) rest final outcome) ∨
      (∃ why, state.operate operation values = ({ state with world := world' }, .stopped why)) ∧ final = (s'.tostore, ⟨locals, m⟩) ∧ outcome = .trap)

theorem number_few : ∀ {bytes : List UInt8}, Language.Host.number bytes < 256 ^ bytes.length
  | [] => by simp [Language.Host.number]
  | byte :: rest => by
    have := number_few (bytes := rest); have := byte.toNat_lt
    simp only [Language.Host.number, List.foldr, List.length_cons, Nat.pow_succ] at *; omega

/-- A number of 32 bits widened to a word stands for itself. -/
theorem widened {s : Memory} (ready : heap.ready s) (word : u32) : Stands heap s (.small 32) (.int word.toNat) [int64 word.toUInt64] := by
  have few := word.toNat_lt
  have same : word.toUInt64.toBitVec.toInt = (word.toNat : Int) := by rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp
  exact .small ((heap.small ready (by rw [same]; unfold Small; omega)).mpr same) (by simpa using few)

theorem Heap.Calm.same {s : Memory} (ready : heap.ready s) : heap.Calm s s := ⟨.same ready, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
/-- What is shared with the host changes by the operation alone. -/
theorem borders {state : State} (is : Language.Forms.outside state.world operation values = (world', ending))
    (same : state.operate operation values = ({ state with world := (Language.Forms.outside state.world operation values).1 }, (Language.Forms.outside state.world operation values).2) := by rfl) :
    state.operate operation values = ({ state with world := world' }, ending) := by rw [same, is]
/-- Nothing is said of a word that is no address, or of an address past the memory. -/
theorem past {state : State} (is : (Language.Forms.outside state.world operation values).2 = .stuck why) (which : why = pastWord ∨ why = pastMemory)
    (same : state.outgrown operation values = (match (Language.Forms.outside state.world operation values).2 with
      | .value (.int n) => decide (Language.Forms.leastUnsaidBits ≤ n.natAbs.log2)
      | .stuck why => decide (why = Language.Forms.pastText ∨ why = pastWord ∨ why = pastMemory ∨ why = Language.Forms.noMeaning)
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
      | none => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few, reads]) (.inr rfl))
      | some got =>
        refine .inr ⟨state.world, s, .same ready, outside, .inl ⟨.int got, [int64 (UInt32.ofNat got).toUInt64], borders (by simp only [Language.Forms.outside, low, ite_eq_left few, reads]), ?_, ?_⟩⟩
        rotate_left
        · rw [List.nil_append, List.singleton_append] at h
          have h := load_ends outside at_memory rfl (by rw [low_same ready is few]; exact reads) h
          exact looks_ends (code := [widen]) (locals' := locals) (stack' := int64 (UInt32.ofNat got).toUInt64 :: stack) (by simp [looks, widens, kind32, wide_word]) h
        · have small : got < 2 ^ 32 := by
            obtain ⟨fits, rfl⟩ := word_there reads
            have := number_few (bytes := (state.world.memory.drop (UInt32.ofNat n.toNat).toNat).take 4)
            rw [show (List.take 4 (state.world.memory.drop (UInt32.ofNat n.toNat).toNat)).length = 4 by rw [List.length_take, List.length_drop]; omega] at this
            exact this
          have := widened (heap := heap) ready (UInt32.ofNat got)
          rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt small] at this
    · exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_right few]) (.inr rfl))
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
          | none => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few, small, ite_true, writes, met]) (.inr rfl))
          | some world' =>
            have same : word'.toUInt32 = UInt32.ofNat (n' % 2 ^ 32).toNat := by
              apply UInt32.toNat_inj.mp
              rw [low_half ready is' (in_word small), UInt32.toNat_ofNat']; omega
            obtain ⟨_, outside', h⟩ := store_ends (word := word'.toUInt32) (address := word.toUInt32) (stack := stack) outside at_memory rfl (by rw [low_same ready is few, same]; exact writes) h
            exact .inr ⟨world', _, Heap.border ready outside outside' ⟨#[], by simp⟩, outside', .inl ⟨.nothing, [], borders (by simp only [Language.Forms.outside, low, ite_eq_left few, small, ite_true, writes, met]), .nothing, h⟩⟩
        · exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few, ite_eq_right small]) (.inl rfl))
      · exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_right few]) (.inr rfl))
    | _ => exact is.elim
  | _ => exact is'.elim

theorem load_byte_crosses {s : Memory} {state : State} {stack : List val} (ready : heap.ready s) (outside : heap.outside s state.world) (at_memory : m.MEMS[0]? = some heap.memory)
    (stand : StandAll heap s [.narrow] values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (.LOAD .I32 (some byte_read) 0 ⟨0, 0⟩ :: widen :: rest) final outcome) :
    Crosses heap m state "i32.load8_u" values (.small 32) s d locals stack rest final outcome := by
  obtain ⟨value, word, _, _, rfl, rfl, is, none⟩ := stand.narrow
  cases none
  cases value with
  | bare n => exact .inl (past (by rfl) (.inl rfl))
  | int n =>
    by_cases few : 0 ≤ n ∧ n < 2 ^ 32
    · cases reads : state.world.bytes (UInt32.ofNat n.toNat).toNat 1 with
      | none => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few, reads]) (.inr rfl))
      | some got =>
        refine .inr ⟨state.world, s, .same ready, outside, .inl ⟨.int (Language.Host.number got), [int64 (UInt32.ofNat (Language.Host.number got)).toUInt64], borders (by simp only [Language.Forms.outside, low, ite_eq_left few, reads]), ?_, ?_⟩⟩
        rotate_left
        · rw [List.nil_append, List.singleton_append] at h
          have h := load_byte_ends outside at_memory rfl rfl rfl (by rw [low_same ready is few]; exact reads) h
          exact looks_ends (code := [widen]) (locals' := locals) (stack' := int64 (UInt32.ofNat (Language.Host.number got)).toUInt64 :: stack) (by simp [looks, widens, kind32, wide_word]) h
        · have small : Language.Host.number got < 2 ^ 32 := by
            simp only [Language.Host.World.bytes, Option.ite_none_right_eq_some, Option.some.injEq] at reads
            obtain ⟨_, rfl⟩ := reads
            have := number_few (bytes := (state.world.memory.drop (UInt32.ofNat n.toNat).toNat).take 1)
            exact Nat.lt_of_lt_of_le this (Nat.le_trans (Nat.pow_le_pow_right (by decide) (List.length_take_le 1 _)) (by decide))
          have := widened (heap := heap) ready (UInt32.ofNat (Language.Host.number got))
          rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt small] at this
    · exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_right few]) (.inr rfl))
  | _ => exact is.elim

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
          | none => exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few, small, ite_true, writes, met]) (.inr rfl))
          | some world' =>
            have same : UInt8.ofNat word'.toUInt32.toNat = UInt8.ofNat (n' % 2 ^ 8).toNat := by
              apply UInt8.toNat_inj.mp
              rw [low_half ready is' (in_word small), UInt8.toNat_ofNat', UInt8.toNat_ofNat']; omega
            obtain ⟨_, outside', h⟩ := store_byte_ends (word := word'.toUInt32) (address := word.toUInt32) (stack := stack) outside at_memory rfl rfl (by rw [low_same ready is few, same]; exact writes) h
            exact .inr ⟨world', _, Heap.border ready outside outside' ⟨#[], by simp⟩, outside', .inl ⟨.nothing, [], borders (by simp only [Language.Forms.outside, low, ite_eq_left few, small, ite_true, writes, met]), .nothing, h⟩⟩
        · exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_left few, ite_eq_right small]) (.inl rfl))
      · exact .inl (past (by simp only [Language.Forms.outside, low, ite_eq_right few]) (.inr rfl))
    | _ => exact is.elim
  | _ => exact is'.elim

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
  exact .inr ⟨state.world.exit (UInt32.ofNat n.toNat), _, Heap.border (memories := s.MEMS) ready outside outside' ⟨more, rfl⟩, outside', .inr ⟨⟨"the program has ended", borders (by simp only [Language.Forms.outside, low, ite_eq_left few])⟩, rfl, rfl⟩⟩

/-- The code of an operation on the memory or of a call of the host's does what `host.lean` says. -/
theorem crosses {places : Places} {s : Memory} {state : State} {stack : List val} (finds : heap.Finds m places) (ready : heap.ready s) (outside : heap.outside s state.world)
    (known : (type, code) ∈ places.crossing operation count) (stand : StandAll heap s (List.replicate count .narrow) values vs) (h : Within d (s.tostore, ⟨locals, m⟩) (pushed (vs ++ stack)) (code ++ rest) final outcome) :
    Crosses heap m state operation values type s d locals stack rest final outcome := by
  unfold Places.crossing at known
  split at known
  · cases List.mem_singleton.mp known; exact load_crosses ready outside finds.memory stand h
  · cases List.mem_singleton.mp known; exact load_byte_crosses ready outside finds.memory stand h
  · cases List.mem_singleton.mp known; exact store_crosses ready outside finds.memory stand h
  · cases List.mem_singleton.mp known; exact store_byte_crosses ready outside finds.memory stand h
  · obtain ⟨x, there, is⟩ := List.mem_map.mp known
    cases is
    obtain ⟨address, callee, at_address, named, found, code⟩ := finds.outward _ _ (Places.hosted_is there)
    exact write_crosses ready outside finds.memory at_address named found code stand h
  · obtain ⟨x, there, is⟩ := List.mem_map.mp known
    cases is
    obtain ⟨address, callee, at_address, named, found, code⟩ := finds.outward _ _ (Places.hosted_is there)
    exact exit_crosses ready outside at_address named found code stand h
  · cases known
end Language.Wasm
