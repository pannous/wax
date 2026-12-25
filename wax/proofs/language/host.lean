/- What every proof about a program that prints takes from the host: WASI's `fd_write` and `proc_exit`, as the runtime promises them. A host is any
   function that answers each write, so what is proven for every host holds for each, whatever it answers and whenever. It may take fewer bytes than
   it is given, or none, or say an error; of the program's memory it changes only the count it is asked to leave. -/
namespace Language.Host

/-- What a host says to a write: an error, 0 for none; the most bytes it takes; and what it leaves in place of the count after an error. -/
structure Answer where
  error : UInt32 := 0
  taken : Nat := 0
  left : UInt32 := 0

/-- What a program does that is seen from outside: it passes bytes on to a file, or ends with a status. -/
inductive Event where
  | wrote (file : UInt32) (bytes : List UInt8)
  | ended (status : UInt32)
deriving DecidableEq, Repr

/-- The program's memory, what has been seen of it so far, and the host's answers to the writes, by how much was seen before each. -/
structure World where
  memory : List UInt8 := []
  seen : List Event := []
  answers : Nat → Answer := fun _ => {}
instance : Inhabited World := ⟨{}⟩

/-- A word of 32 bits in the memory, its low byte first. -/
def letters (word : UInt32) : List UInt8 := (List.range 4).map fun place => UInt8.ofNat (word.toNat / 256 ^ place)
def number (bytes : List UInt8) : Nat := bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0
theorem letters_length (word : UInt32) : (letters word).length = 4 := by simp [letters]
theorem letters_number (word : UInt32) : number (letters word) = word.toNat := by
  have := word.toNat_lt
  simp only [letters, number, List.range, List.range.loop, List.map, List.foldr, UInt8.toNat_ofNat']
  omega

/-- So many bytes of the memory from an address on, where it has them. -/
def World.bytes (world : World) (address count : Nat) : Option (List UInt8) :=
  if address + count ≤ world.memory.length then some ((world.memory.drop address).take count) else none
def World.word (world : World) (address : Nat) : Option Nat := (world.bytes address 4).map number
/-- The memory with these bytes written over what stands from an address on. -/
def World.put (world : World) (address : Nat) (bytes : List UInt8) : Option World :=
  if address + bytes.length ≤ world.memory.length then
    some { world with memory := world.memory.take address ++ bytes ++ world.memory.drop (address + bytes.length) } else none

/-- The bytes a list of this many buffers names, each by its address and its length. -/
def World.named (world : World) (buffers : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | count + 1 => do
    let address ← world.word buffers
    let length ← world.word (buffers + 4)
    let first ← world.bytes address length
    let others ← world.named (buffers + 8) count
    return first ++ others

/-- `fd_write(file, buffers, count, moved)`: the bytes the host takes are passed on, their count is left at `moved`, and the error is the result.
    Nothing is said of a call that names what is not in the memory. -/
def World.write (world : World) (file : UInt32) (buffers count moved : Nat) : Option (World × UInt32) := do
  let bytes ← world.named buffers count
  let answer := world.answers world.seen.length
  let taken := bytes.take answer.taken
  let after ← world.put moved (letters (if answer.error = 0 then UInt32.ofNat taken.length else answer.left))
  return ({ after with seen := world.seen ++ [.wrote file taken] }, answer.error)

/-- `proc_exit(status)`: the program ends. -/
def World.exit (world : World) (status : UInt32) : World := { world with seen := world.seen ++ [.ended status] }

/-- The memory grown by pages of zeros until it holds so many. -/
def page : Nat := 65536
def World.grown (world : World) (pages : Nat) : World := { world with memory := world.memory ++ List.replicate (pages * page - world.memory.length) 0 }
end Language.Host
