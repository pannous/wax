/- What a program's memory holds after it is written to, and what a write passes on. -/
import host
namespace Language.Host

/-- So many bytes of the memory from an address on. -/
def World.part (world : World) (address count : Nat) : List UInt8 := (world.memory.drop address).take count
/-- The memory with these bytes written over what stands from an address on, where there is room. -/
def World.over (world : World) (address : Nat) (bytes : List UInt8) : World :=
  { world with memory := world.memory.take address ++ bytes ++ world.memory.drop (address + bytes.length) }
variable {world : World} {address other count : Nat} {bytes : List UInt8}

theorem put_over (room : address + bytes.length ≤ world.memory.length) : world.put address bytes = some (world.over address bytes) := by simp [World.put, World.over, room]
theorem over_length (room : address + bytes.length ≤ world.memory.length) : (world.over address bytes).memory.length = world.memory.length := by
  simp [World.over]; omega
theorem part_over (room : address + bytes.length ≤ world.memory.length) : (world.over address bytes).part address bytes.length = bytes := by
  have : (world.memory.take address).length = address := by simp; omega
  simp only [World.part, World.over, List.append_assoc]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, List.take_left']
  rfl
theorem part_apart (room : address + bytes.length ≤ world.memory.length) (apart : other + count ≤ address ∨ address + bytes.length ≤ other) :
    (world.over address bytes).part other count = world.part other count := by
  apply List.ext_getElem?
  intro place
  simp only [World.part, World.over, List.getElem?_take, List.getElem?_drop, List.append_assoc]
  split
  · rcases apart with low | high
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp; omega
  · rfl
theorem bytes_part (room : address + count ≤ world.memory.length) : world.bytes address count = some (world.part address count) := by simp [World.bytes, World.part, room]
theorem word_part (room : address + 4 ≤ world.memory.length) : world.word address = some (number (world.part address 4)) := by simp [World.word, bytes_part room]
theorem part_part (within : other + count ≤ length) : (world.part (address + other) count) = ((world.part address length).drop other).take count := by
  simp only [World.part, List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
theorem part_length (room : address + count ≤ world.memory.length) : (world.part address count).length = count := by simp [World.part]; omega

theorem part_more : world.part address (count + other) = world.part address count ++ world.part (address + count) other := by simp only [World.part, List.take_add, List.drop_drop]
/-- Grown memory keeps what it held. -/
theorem grown_part {pages : Nat} (room : address + count ≤ world.memory.length) : (world.grown pages).part address count = world.part address count := by
  simp only [World.part, World.grown]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem grown_length {pages : Nat} : world.memory.length ≤ (world.grown pages).memory.length ∧ pages * page ≤ (world.grown pages).memory.length := by simp [World.grown]; omega

/-- A write of one buffer, its address and its length named in the memory. -/
theorem write_one {buffer length moved : Nat} {file : UInt32} (named : world.word buffer = some address) (long : world.word (buffer + 4) = some length)
    (inside : address + length ≤ world.memory.length) (room : moved + 4 ≤ world.memory.length) :
    world.write file buffer 1 moved =
      let answer := world.answers world.seen.length
      let taken := (world.part address length).take answer.taken
      some ({ world.over moved (letters (if answer.error = 0 then UInt32.ofNat taken.length else answer.left)) with seen := world.seen ++ [.wrote file taken] }, answer.error) := by
  have bytes : world.named buffer 1 = some (world.part address length) := by simp [World.named, named, long, bytes_part inside]
  simp only [World.write, bytes, Option.bind_eq_bind, Option.bind_some]
  rw [put_over (by rw [letters_length]; exact room)]; rfl

/-- The memory once its one buffer names so many bytes from an address on. -/
def World.naming (world : World) (address count : Nat) : World := (world.over 0 (letters (UInt32.ofNat address))).over 4 (letters (UInt32.ofNat count))
/-- What a write of the one buffer does, whatever the host answers: the first bytes of those named are passed on, the memory from the third cell on stays,
    and a write without an error leaves the count of the bytes it took. -/
theorem written_once {file : UInt32} (low : address < 2 ^ 32) (few : count < 2 ^ 32) (inside : address + count ≤ world.memory.length) (cells : 16 ≤ address) :
    ∃ (after : World) (error : UInt32) (taken : List UInt8) (left : Nat), (world.naming address count).write file 0 1 8 = some (after, error) ∧ taken <+: world.part address count ∧ after.seen = world.seen ++ [.wrote file taken] ∧
      after.answers = world.answers ∧ after.memory.length = world.memory.length ∧ (∀ place length, 16 ≤ place → after.part place length = world.part place length) ∧ after.word 8 = some left ∧ left < 2 ^ 32 ∧ (error = 0 → left = taken.length) := by
  have one : ((world.over 0 (letters (UInt32.ofNat address)))).memory.length = world.memory.length := over_length (by rw [letters_length]; omega)
  have both : (world.naming address count).memory.length = world.memory.length := by
    unfold World.naming; rw [over_length (by rw [letters_length, one]; omega), one]
  have keeps : ∀ place length, 16 ≤ place → (world.naming address count).part place length = world.part place length := by
    intro place length far
    unfold World.naming
    rw [part_apart (by rw [letters_length, one]; omega) (.inr (by rw [letters_length]; omega)), part_apart (by rw [letters_length]; omega) (.inr (by rw [letters_length]; omega))]
  have named : (world.naming address count).word 0 = some address := by
    rw [word_part (by omega)]; unfold World.naming
    rw [part_apart (by rw [letters_length, one]; omega) (.inl (by omega))]
    have := part_over (world := world) (address := 0) (bytes := letters (UInt32.ofNat address)) (by rw [letters_length]; omega)
    rw [letters_length] at this
    rw [this, letters_number, UInt32.toNat_ofNat_of_lt' low]
  have long : (world.naming address count).word (0 + 4) = some count := by
    rw [word_part (by omega)]; unfold World.naming
    have := part_over (world := world.over 0 (letters (UInt32.ofNat address))) (address := 4) (bytes := letters (UInt32.ofNat count)) (by rw [letters_length, one]; omega)
    rw [letters_length] at this
    rw [Nat.zero_add, this, letters_number, UInt32.toNat_ofNat_of_lt' few]
  have wrote := write_one (file := file) (moved := 8) named long (by omega) (by omega)
  rw [keeps address count cells] at wrote
  generalize (world.naming address count).answers (world.naming address count).seen.length = answer at wrote
  have left : ∃ left, left = (if answer.error = 0 then UInt32.ofNat ((world.part address count).take answer.taken).length else answer.left) := ⟨_, rfl⟩
  obtain ⟨left, is⟩ := left
  simp only [← is] at wrote
  have room : 8 + (letters left).length ≤ (world.naming address count).memory.length := by rw [letters_length]; omega
  refine ⟨_, _, _, left.toNat, wrote, List.take_prefix _ _, rfl, rfl, (over_length room).trans both, fun place length far => (part_apart room (.inr (by rw [letters_length]; omega))).trans (keeps place length far), ?_, left.toNat_lt, ?_⟩
  · refine (word_part (Nat.le_trans (by omega) (Nat.le_of_eq (over_length room).symm))).trans ?_
    have := part_over room
    rw [letters_length] at this
    exact (congrArg (fun b => some (number b)) this).trans (by rw [letters_number])
  · intro none
    rw [is, ite_eq_left none]
    refine UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt ?_ few)
    simp [World.part]; omega

/-- The events of a text passed on to a file, in one write or several. -/
def Passed (file : UInt32) (bytes : List UInt8) (events : List Event) : Prop := ∃ pieces : List (List UInt8), events = pieces.map (.wrote file) ∧ pieces.flatten = bytes
theorem Passed.none : Passed file [] [] := ⟨[], rfl, rfl⟩
theorem Passed.more {before after : List Event} {others : List UInt8} (h : Passed file bytes before) (g : Passed file others after) : Passed file (bytes ++ others) (before ++ after) := by
  obtain ⟨one, rfl, rfl⟩ := h; obtain ⟨two, rfl, rfl⟩ := g; exact ⟨one ++ two, by simp, by simp⟩
theorem Passed.one : Passed file bytes [.wrote file bytes] := ⟨[bytes], rfl, by simp⟩
end Language.Host
