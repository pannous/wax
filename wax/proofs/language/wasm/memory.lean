/- What the instructions on the memory do, in the words of `host.lean`: they read and write the bytes the program shares with its host, and a call
   of the host's answers as the host does. -/
import arrays
import calls
namespace Language.Wasm
open _root_.Wasm Language.Words Language.Host
variable [Hosted]
set_option linter.unusedSectionVars false

theorem letters_bytes (word : u32) : u32ToBytesLE word = Language.Host.letters word := by
  have part (n : Nat) (few : n < 32) : (word >>> UInt32.ofNat n).toUInt8 = UInt8.ofNat (word.toNat / 2 ^ n) := by
    apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat', UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.mod_eq_of_lt few]
  have one := part 8 (by decide)
  have two := part 16 (by decide)
  have three := part 24 (by decide)
  have none : word.toUInt8 = UInt8.ofNat word.toNat := by apply UInt8.toNat_inj.mp; simp
  simp only [u32ToBytesLE, Language.Host.letters, List.range, List.range.loop, List.map, Nat.reducePow, Nat.div_one] at *
  rw [none]
  exact congr (congrArg _ rfl) (by rw [← one, ← two, ← three]; rfl)
theorem number_bytes {bytes : List byte} (four : bytes.length = 4) : u32OfBytesLE bytes = UInt32.ofNat (Language.Host.number bytes) := by
  match bytes, four with
  | [a, b, c, d], _ =>
    simp only [u32OfBytesLE, Language.Host.number, List.foldr]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
    have one : a.toUInt32 ||| b.toUInt32 <<< 8 ||| c.toUInt32 <<< 16 ||| d.toUInt32 <<< 24 = a.toUInt32 + b.toUInt32 <<< 8 + c.toUInt32 <<< 16 + d.toUInt32 <<< 24 := by
      apply UInt32.toNat_inj.mp
      have places (x y k : Nat) (few : x < 2 ^ k) : x ||| y <<< k = x + y <<< k := by rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt few, Nat.add_comm]
      have at1 : b.toNat <<< 8 % 2 ^ 32 = b.toNat <<< 8 := by rw [Nat.shiftLeft_eq]; omega
      have at2 : c.toNat <<< 16 % 2 ^ 32 = c.toNat <<< 16 := by rw [Nat.shiftLeft_eq]; omega
      have at3 : d.toNat <<< 24 % 2 ^ 32 = d.toNat <<< 24 := by rw [Nat.shiftLeft_eq]; omega
      simp only [UInt32.toNat_or, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.reduceToNat, Nat.reduceMod, at1, at2, at3]
      rw [places _ _ 8 (by omega), places _ _ 16 (by rw [Nat.shiftLeft_eq]; omega), places _ _ 24 (by simp only [Nat.shiftLeft_eq]; omega)]
      simp only [Nat.shiftLeft_eq]; omega
    rw [one]
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_ofNat', UInt32.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
    omega

/-- A write in the memory is one in the bytes shared with the host. -/
theorem put_there {s : store} {fr : frame} {world world' : World} {bytes : List byte} (outside : Outside place start s world) (at_memory : fr.MODULE.MEMS[0]? = some place)
    (put : world.put address bytes = some world') (does : with_mem (s, fr) 0 address bytes.length ⟨bytes.toArray⟩ = some after) :
    ∃ memories, after = ({ s with MEMS := memories }, fr) ∧ Outside place start { s with MEMS := memories } world' := by
  obtain ⟨⟨kept, pages, there, holds, word, size, few⟩, seen, answers⟩ := outside
  simp only [with_mem, show (0 : UInt32).toNat = 0 from rfl, at_memory, there, Option.some.injEq] at does
  subst does
  simp only [World.put, Option.ite_none_right_eq_some, Option.some.injEq] at put
  obtain ⟨fits, rfl⟩ := put
  have count : kept.BYTES.size = world.memory.length := by rw [← holds]; rfl
  have spliced : (ByteArray.copySlice ⟨bytes.toArray⟩ 0 kept.BYTES address (min bytes.length (ByteArray.size ⟨bytes.toArray⟩))).data = kept.BYTES.data.extract 0 address ++ bytes.toArray ++ kept.BYTES.data.extract (address + bytes.length) kept.BYTES.data.size := by
    simp only [ByteArray.copySlice, ByteArray.size, List.size_toArray, Nat.min_self, Nat.zero_add, Nat.sub_zero]
    rw [Array.extract_eq_self_of_le (as := bytes.toArray) (by simp)]
  refine ⟨_, rfl, ⟨⟨kept.TYPE, ByteArray.copySlice ⟨bytes.toArray⟩ 0 kept.BYTES address (min bytes.length (ByteArray.size ⟨bytes.toArray⟩))⟩, pages, by simp only [Array.getElem?_modify, there, ite_true, Option.map_some], ?_, word, ?_, few⟩, seen, answers⟩
  · rw [spliced, ← holds]
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (l := List.drop _ _) (by rw [List.length_drop]; exact Nat.le_refl _)]
  · have all := congrArg Array.size spliced
    simp only [Array.size_append, Array.size_extract, List.size_toArray] at all
    refine Eq.trans (b := (ByteArray.data _).size) rfl (all.trans ?_)
    have count : kept.BYTES.data.size = world.memory.length := count
    have size : kept.BYTES.data.size = pages * page := size
    omega

theorem word_there {world : World} (h : world.word address = some n) : address + 4 ≤ world.memory.length ∧ n = Language.Host.number ((world.memory.drop address).take 4) := by
  simp only [World.word, World.bytes, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, ⟨fits, rfl⟩, rfl⟩ := h
  exact ⟨fits, rfl⟩
theorem put_fits {world : World} (h : world.put address bytes = some world') : address + bytes.length ≤ world.memory.length := by
  simp only [World.put, Option.ite_none_right_eq_some] at h; exact h.1

theorem load_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place) (flat : arg.offset = 0)
    (reads : world.word address.toNat = some n) (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 address) :: stack)) (.LOAD .I32 none 0 arg :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat n)) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨i, kept, rfl, rfl, found, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  obtain ⟨⟨kept', pages, there, holds, _⟩, _, _⟩ := outside
  obtain rfl : kept' = kept := by simpa [mem_z, at_memory, there] using found
  obtain ⟨fits, rfl⟩ := word_there reads
  have count : kept'.BYTES.size = world.memory.length := by rw [← holds]; rfl
  have width : size_ .I32 / 8 = 4 := rfl
  have flat' : arg.offset.toNat = 0 := by rw [flat]; rfl
  have same : (numval.I32 address).toBits.toNat = address.toNat := by simp [numval.toBits]
  rw [width, flat', same, Nat.add_zero] at rule
  rcases rule with ⟨no, _⟩ | ⟨_, rfl⟩
  · omega
  · refine one_more ?_
    rw [_root_.Wasm.ByteArray.toList_eq_data_toList, holds] at h
    have four : ((world.memory.drop address.toNat).take 4).length = 4 := by simp; omega
    simpa [nbytes_decode, number_bytes four, number, val_to_instr] using h

/-- A byte of the memory, as a word. -/
theorem load_byte_ends {s : store} {m : moduleinst} {stack : List val} {narrow : loadop .I32} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place) (flat : arg.offset = 0)
    (one_byte : narrow.size = .S8) (unsigned : narrow.sx = .U) (reads : world.bytes address.toNat 1 = some bytes)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 address) :: stack)) (.LOAD .I32 (some narrow) 0 arg :: rest) after outcome) :
    Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat (Language.Host.number bytes))) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨i, kept, rfl, rfl, found, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  obtain ⟨⟨kept', pages, there, holds, _⟩, _, _⟩ := outside
  obtain rfl : kept' = kept := by simpa [mem_z, at_memory, there] using found
  simp only [World.bytes, Option.ite_none_right_eq_some, Option.some.injEq] at reads
  obtain ⟨fits, rfl⟩ := reads
  have count : kept'.BYTES.size = world.memory.length := by rw [← holds]; rfl
  have width : narrow.size.toNat = 8 := by rw [one_byte]; rfl
  have flat' : arg.offset.toNat = 0 := by rw [flat]; rfl
  have same : (numval.I32 address).toBits.toNat = address.toNat := by simp [numval.toBits]
  rw [width, flat', same, Nat.add_zero, unsigned] at rule
  rcases rule with ⟨no, _⟩ | ⟨c, bytes_are, rfl⟩
  · omega
  · refine one_more ?_
    rw [_root_.Wasm.ByteArray.toList_eq_data_toList, holds, ibytes_, ibytes_] at bytes_are
    simp only [Nat.add_zero, Nat.reduceDiv, Nat.reduceSub, Nat.zero_div, ite_true, ite_false, Nat.succ_ne_self] at bytes_are
    rw [← bytes_are]
    have small : (UInt64.ofNat (c % 256)).toNat = c % 256 := by rw [UInt64.toNat_ofNat']; omega
    have byte : (numval.ofBits .I32 (UInt64.ofNat (c % 256))) = .I32 (UInt32.ofNat (c % 256)) := by show numval.I32 (UInt32.ofNat _) = _; rw [small]
    simpa [extend__, iextend_, byte, Language.Host.number, number, val_to_instr] using h

theorem store_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place) (flat : arg.offset = 0)
    (writes : world.put address.toNat (Language.Host.letters word) = some world')
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 word) :: number (.I32 address) :: stack)) (.STORE .I32 none 0 arg :: rest) after outcome) :
    ∃ memories, Outside place start { s with MEMS := memories } world' ∧ Within d ({ s with MEMS := memories }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨i, value, kept, rfl, found, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons, pushed_cons] at shape
  obtain ⟨rfl, one, two⟩ := last_two shape
  cases one; cases two
  have fits := put_fits writes
  have ⟨⟨kept', _, there, holds, _⟩, _, _⟩ := outside
  obtain rfl : kept' = kept := by simpa [mem_z, at_memory, there] using found
  have count : kept'.BYTES.size = world.memory.length := by rw [← holds]; rfl
  have width : size_ .I32 / 8 = 4 := rfl
  have flat' : arg.offset.toNat = 0 := by rw [flat]; rfl
  have same : (numval.I32 address).toBits.toNat = address.toNat := by simp [numval.toBits]
  have four : (Language.Host.letters word).length = 4 := rfl
  rw [width, flat', same, Nat.add_zero] at rule
  rcases rule with ⟨no, _⟩ | ⟨_, does, rfl⟩
  · omega
  · rw [show nbytes_encode (.I32 word) = Language.Host.letters word from letters_bytes word] at does
    obtain ⟨_, rfl, outside⟩ := put_there outside at_memory writes does
    exact ⟨_, outside, by simpa using h⟩

theorem store_byte_ends {s : store} {m : moduleinst} {stack : List val} {narrow : storeop .I32} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place) (flat : arg.offset = 0)
    (one_byte : narrow.size = .S8) (writes : world.put address.toNat [UInt8.ofNat word.toNat] = some world')
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 word) :: number (.I32 address) :: stack)) (.STORE .I32 (some narrow) 0 arg :: rest) after outcome) :
    ∃ memories, Outside place start { s with MEMS := memories } world' ∧ Within d ({ s with MEMS := memories }, ⟨locals, m⟩) (pushed stack) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨i, value, kept, rfl, found, rule⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons, pushed_cons] at shape
  obtain ⟨rfl, one, two⟩ := last_two shape
  cases one; cases two
  have fits := put_fits writes
  have ⟨⟨kept', _, there, holds, _⟩, _, _⟩ := outside
  obtain rfl : kept' = kept := by simpa [mem_z, at_memory, there] using found
  have count : kept'.BYTES.size = world.memory.length := by rw [← holds]; rfl
  have width : narrow.size.toNat = 8 := by rw [one_byte]; rfl
  have flat' : arg.offset.toNat = 0 := by rw [flat]; rfl
  have same : (numval.I32 address).toBits.toNat = address.toNat := by simp [numval.toBits]
  have same' : (numval.I32 word).toBits.toNat = word.toNat := by simp [numval.toBits]
  rw [width, flat', same, same', Nat.add_zero] at rule
  simp only [List.length_singleton] at fits
  rcases rule with ⟨no, _⟩ | ⟨_, does, rfl⟩
  · omega
  · have byte_is : ibytes_ 8 (wrap__ (size_ .I32) 8 word.toNat) = [UInt8.ofNat word.toNat] := by
      rw [ibytes_, ibytes_]
      simp only [wrap__, Nat.reduceDiv, Nat.reduceSub, Nat.zero_div, ite_true, ite_false, Nat.succ_ne_self, Nat.reducePow, Nat.mod_mod, List.cons.injEq, and_true]
      apply UInt8.toNat_inj.mp; simp
    rw [byte_is] at does
    obtain ⟨_, rfl, outside⟩ := put_there outside at_memory writes does
    exact ⟨_, outside, by simpa using h⟩

theorem zeros_go (n : Nat) (held : ByteArray) : (mkZeroBytes.go n held).data.toList = held.data.toList ++ List.replicate n 0 := by
  induction n generalizing held with
  | zero => simp [mkZeroBytes.go]
  | succ n ih => rw [mkZeroBytes.go, ih]; simp [ByteArray.push, List.replicate_succ]
theorem zeros (n : Nat) : (mkZeroBytes n).data.toList = List.replicate n 0 := by rw [mkZeroBytes, zeros_go]; rfl

/-- How many pages the memory has. -/
theorem size_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place)
    (h : Within d (s, ⟨locals, m⟩) (pushed stack) (.MEMORY_SIZE 0 :: rest) after outcome) :
    ∃ pages, world.memory.length = pages * page ∧ pages ≤ 65536 ∧ Within d (s, ⟨locals, m⟩) (pushed (number (.I32 (UInt32.ofNat pages)) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨kept, pages, rfl, rfl, found, size, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [List.append_nil] at shape; subst shape
  obtain ⟨⟨kept', pages', there, holds, word, size', few⟩, _, _⟩ := outside
  obtain rfl : kept' = kept := by simpa [mem_z, at_memory, there] using found
  have count : kept'.BYTES.size = world.memory.length := by rw [← holds]; rfl
  obtain rfl : pages = pages' := by simp only [Ki, page] at size size'; omega
  refine ⟨pages, by omega, few, one_more ?_⟩
  rw [word] at h
  have same : numval.ofBits (Inn.toNumtype .I32) (UInt64.ofNat pages) = .I32 (UInt32.ofNat pages) := by
    exact congrArg numval.I32 (UInt32.toNat_inj.mp (by simp))
  rw [same] at h
  exact h
theorem grow_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place)
    (size : world.memory.length = pages * page)
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 n) :: stack)) (.MEMORY_GROW 0 :: rest) after outcome) :
    ∃ memories answer, Outside place start { s with MEMS := memories } (world.grown (pages + n.toNat)) ∧ Within d ({ s with MEMS := memories }, ⟨locals, m⟩) (pushed (number (.I32 answer) :: stack)) rest after outcome := by
  obtain ⟨under, held, between, given, shape, ⟨n', kept, more, kind, rfl, is_kind, found, grows, does, rfl⟩, h⟩ := follows.ends rfl rfl h
  rw [pushed_cons] at shape
  obtain ⟨rfl, same⟩ := List.append_inj' shape rfl
  cases same
  obtain ⟨⟨kept', pages', there, holds, word, size', few⟩, seen, answers⟩ := outside
  obtain rfl : kept' = kept := by simpa [mem_z, at_memory, there] using found
  have count : kept'.BYTES.size = world.memory.length := by rw [← holds]; rfl
  obtain rfl : pages = pages' := by simp only [page] at size size'; omega
  have same : (numval.I32 n).toBits.toNat = n.toNat := by simp [numval.toBits]
  have whole : kept'.BYTES.size / (64 * Ki) = pages := by simp only [Ki, page] at size' ⊢; omega
  simp only [growmem, whole, same, word, Option.ite_none_right_eq_some, Option.some.injEq] at grows
  obtain ⟨⟨_, bound⟩, rfl⟩ := grows
  have bound : pages + n.toNat ≤ 65536 := bound
  simp only [with_meminst, show (0 : UInt32).toNat = 0 from rfl, at_memory, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at does
  subst does
  have inside := (Array.getElem?_eq_some_iff.mp there).1
  have kind_is : kind = .I32 := by cases kind <;> first | rfl | cases is_kind
  subst kind_is
  let grown : meminst := { TYPE := { at_ := .I32, lim := { kept'.TYPE.lim with min := UInt64.ofNat (pages + n.toNat) } }, BYTES := kept'.BYTES ++ mkZeroBytes (n.toNat * (64 * Ki)) }
  refine ⟨s.MEMS.set! place grown, UInt32.ofNat (UInt64.ofNat (kept'.BYTES.size / (64 * Ki))).toNat, ⟨⟨grown, pages + n.toNat, by rw [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_self_of_lt inside, ?_, rfl, ?_, bound⟩, seen, answers⟩, one_more h⟩
  · change (kept'.BYTES ++ mkZeroBytes (n.toNat * (64 * Ki))).data.toList = _
    simp only [ByteArray.data_append, Array.toList_append, holds, zeros, World.grown, Ki, page] at size ⊢
    congr 2; omega
  · change (kept'.BYTES ++ mkZeroBytes (n.toNat * (64 * Ki))).size = _
    have : (mkZeroBytes (n.toNat * (64 * Ki))).size = n.toNat * (64 * Ki) := by
      have := congrArg List.length (zeros (n.toNat * (64 * Ki))); simpa using this
    rw [ByteArray.size_append, this]; simp only [Ki, page] at size' ⊢; omega

/-! ### Calls of the host's -/

/-- A call of a function no module wrote is one the host answers. -/
theorem host_ends {store : store} {own : frame} (found : store.FUNCS[address]? = some callee) (code : callee.CODE = .host ())
    (h : Within d (store, own) (below ++ [.REF_FUNC_ADDR address]) (.CALL_REF type :: rest) after outcome) :
    ∃ under held between given, below ++ [.REF_FUNC_ADDR address] = under ++ held ∧ HostCall ((store, own), held ++ [.CALL_REF type]) (between, given) ∧ Within d between under (given ++ rest) after outcome := by
  obtain ⟨under, held, between, given, shape, call | ⟨rfl, none | ⟨values, address', callee', takes', gives', place, locals', code', found', type, body, size', rfl, rfl⟩⟩, h⟩ := follows.ends rfl rfl h
  · exact ⟨under, held, between, given, shape, call, h⟩
  · obtain ⟨rfl, rfl⟩ := none
    cases (List.append_inj' shape rfl).2
  · rw [← List.append_assoc] at shape
    cases (List.append_inj' shape rfl).2
    cases found.symm.trans found'
    cases code.symm.trans body

/-- What a list of buffers names is a matter of the memory alone. -/
theorem named_as {one other : World} (same : one.memory = other.memory) : ∀ {count buffers : Nat}, one.named buffers count = other.named buffers count
  | 0, _ => rfl
  | count + 1, _ => by simp only [World.named, World.word, World.bytes, same, named_as same (count := count)]
/-- So a write does the same whatever was seen before, but for the host's answer. -/
theorem write_as {one other : World} (same : one.memory = other.memory) (answer : one.answers one.seen.length = other.answers other.seen.length) (writes : one.write file buffers count moved = some (after, error)) :
    ∃ event, after = { one with memory := after.memory, seen := one.seen ++ [event] } ∧ after.memory.length = one.memory.length ∧
      other.write file buffers count moved = some ({ other with memory := after.memory, seen := other.seen ++ [event] }, error) := by
  simp only [World.write, World.put, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at writes
  obtain ⟨bytes, named, _, ⟨fits, rfl⟩, rfl, rfl⟩ := writes
  refine ⟨_, rfl, by simp at fits ⊢; omega, ?_⟩
  simp only [World.write, World.put, ← named_as same, named, ← answer, ← same, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_eq_left fits]

theorem write_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (at_memory : m.MEMS[0]? = some place) (known : m.FUNCS[x.toNat]? = some address)
    (named : Hosted.function address = some "fd_write") (found : s.FUNCS[address]? = some callee) (code : callee.CODE = .host ()) (writes : world.write file buffers.toNat count.toNat moved.toNat = some (world', error))
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 moved) :: number (.I32 count) :: number (.I32 buffers) :: number (.I32 file) :: stack)) (.CALL x :: rest) after outcome) :
    ∃ memories more, Outside place start { s with MEMS := memories, DATAS := s.DATAS ++ more } world' ∧
      Within d ({ s with MEMS := memories, DATAS := s.DATAS ++ more }, ⟨locals, m⟩) (pushed (number (.I32 error) :: stack)) rest after outcome := by
  obtain ⟨_, h⟩ := call_reference known h
  obtain ⟨under, held, between, given, shape, call, h⟩ := host_ends found code h
  generalize same : held ++ [instr.CALL_REF _] = instructions at call
  cases call with
  | exit host =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_] [_]] at shape
    cases (List.append_inj' shape rfl).2
    exact absurd (named.symm.trans host.1) (by simp)
  | write host at_memory' there' writes' =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_, _, _, _] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_, _, _, _] [_]] at shape
    obtain ⟨arguments, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    simp only [pushed_cons, List.append_assoc, List.cons_append, List.nil_append] at arguments
    obtain ⟨rfl, same_arguments⟩ := List.append_inj' (t₁ := [_, _, _, _]) (t₂ := [_, _, _, _]) arguments rfl
    cases same_arguments
    obtain ⟨⟨kept, pages, there, holds, word, size, few⟩, seen, answers⟩ := outside
    cases at_memory.symm.trans at_memory'
    have same_kept := Option.some.inj (there.symm.trans there')
    rw [← same_kept] at writes' h
    have inside := (Array.getElem?_eq_some_iff.mp there).1
    have count : s.DATAS.size = start.size + world.seen.length := by rw [seen]; simp
    obtain ⟨event, is, length, alike⟩ := write_as (other := { memory := kept.BYTES.data.toList, answers := fun _ => Hosted.answers s.DATAS.size }) holds.symm (by rw [answers, count]) writes
    cases alike.symm.trans writes'
    refine ⟨_, _, ⟨⟨⟨kept.TYPE, ⟨world'.memory.toArray⟩⟩, pages, by rw [Array.set!_eq_setIfInBounds]; exact Array.getElem?_setIfInBounds_self_of_lt inside, rfl, word, ?_, few⟩, ?_, ?_⟩, one_more h⟩
    · rw [← size]; show world'.memory.toArray.size = kept.BYTES.data.size; rw [List.size_toArray, length, ← holds]; rfl
    · rw [is, seen]; simp
    · rw [is]; exact answers

theorem exit_ends {s : store} {m : moduleinst} {stack : List val} (outside : Outside place start s world) (known : m.FUNCS[x.toNat]? = some address)
    (named : Hosted.function address = some "proc_exit") (found : s.FUNCS[address]? = some callee) (code : callee.CODE = .host ())
    (h : Within d (s, ⟨locals, m⟩) (pushed (number (.I32 status) :: stack)) (.CALL x :: rest) after outcome) :
    ∃ more, Outside place start { s with DATAS := s.DATAS ++ more } (world.exit status) ∧ after = ({ s with DATAS := s.DATAS ++ more }, ⟨locals, m⟩) ∧ outcome = .trap := by
  obtain ⟨_, h⟩ := call_reference known h
  obtain ⟨under, held, between, given, shape, call, h⟩ := host_ends found code h
  generalize same : held ++ [instr.CALL_REF _] = instructions at call
  cases call with
  | write host =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_, _, _, _] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_, _, _, _] [_]] at shape
    cases (List.append_inj' shape rfl).2
    exact absurd (named.symm.trans host.1) (by simp)
  | exit host =>
    obtain rfl := (List.append_inj' (same.trans (List.append_assoc [_] [_] [_]).symm) rfl).1
    rw [← List.append_assoc under [_] [_], pushed_cons] at shape
    obtain ⟨arguments, same_address⟩ := List.append_inj' shape rfl
    cases same_address
    cases (List.append_inj' arguments rfl).2
    exact ⟨#[noted (.ended status)], ⟨outside.held, by rw [outside.seen]; simp [World.exit], outside.answers⟩, ends_trap h⟩
end Language.Wasm
