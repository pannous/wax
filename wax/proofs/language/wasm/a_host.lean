/- That what `host.lean` asks of a host can be kept, and that it asks no more than WASI promises. -/
import hosted
import names
namespace Language.Host

/-- A write, once its bytes are named and its count's place lies in the memory. -/
theorem World.write_done {world : World} {bytes : List UInt8} (named : world.named buffers count = some bytes) (inside : moved + 4 ≤ world.memory.length) :
    world.write file buffers count moved =
      let answer := world.answers world.seen.length
      some ({ world with
        memory := world.memory.take moved ++ letters (if answer.error = 0 then UInt32.ofNat (bytes.take answer.taken).length else answer.left) ++ world.memory.drop (moved + 4)
        seen := world.seen ++ [.wrote file (bytes.take answer.taken)] }, answer.error) := by
  simp only [World.write, named, Option.bind_eq_bind, Option.bind_some, World.put, letters_length, ite_eq_left inside]; rfl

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
end Language.Host

namespace Language.Wasm
open _root_.Wasm Language.Host

/-- More bytes than a write can name: a count of buffers and a length of 32 bits each. -/
def allOfThem : Nat := 2 ^ 64
/-- A simple host: it takes every byte, and its two functions are the first two of the store. -/
abbrev willing : Hosted where
  answers _ := { taken := allOfThem }
  function address := if address = 0 then some "fd_write" else if address = 1 then some "proc_exit" else none

/-- The simple host does take every call: a write whose buffers and count lie in the memory passes all their bytes on and says no error, and an exit ends the program. -/
theorem willing_answers {z : state} {kept : meminst} {bytes : List UInt8} (writes : (funcinst_z z)[0]?.map (·.CODE) = some (.host ())) (exits : (funcinst_z z)[1]?.map (·.CODE) = some (.host ()))
    (memory : z.2.MODULE.MEMS[0]? = some place) (there : z.1.MEMS[place]? = some kept)
    (named : World.named { memory := kept.BYTES.data.toList } buffers.toNat count.toNat = some bytes) (few : bytes.length ≤ allOfThem) (inside : moved.toNat + 4 ≤ kept.BYTES.data.size) :
    (∃ s, letI := willing; HostCall (z, [.CONST (.I32 file), .CONST (.I32 buffers), .CONST (.I32 count), .CONST (.I32 moved), .REF_FUNC_ADDR 0, .CALL_REF type]) ((s, z.2), [.CONST (.I32 0)]) ∧
      s.DATAS = z.1.DATAS ++ #[noted (.wrote file bytes)]) ∧
    ∀ status, ∃ s, letI := willing; HostCall (z, [.CONST (.I32 status), .REF_FUNC_ADDR 1, .CALL_REF exitType]) ((s, z.2), [.TRAP]) := by
  letI := willing
  have at_place : ∀ {address : Nat} {name}, willing.function address = some name → (funcinst_z z)[address]?.map (·.CODE) = some (.host ()) → HostAt z address name := by
    intro address name is code
    cases found : (funcinst_z z)[address]? with
    | none => rw [found] at code; cases code
    | some callee => rw [found] at code; exact ⟨is, callee, found, by simpa using code⟩
  have same : ∀ {answers : Nat → Answer} count buffers, World.named { memory := kept.BYTES.data.toList, answers } buffers count = World.named { memory := kept.BYTES.data.toList } buffers count := by
    intro answers count
    induction count with
    | zero => intro _; rfl
    | succ count ih => intro buffers; simp only [World.named, World.word, World.bytes, ih]
  refine ⟨?_, fun status => ⟨_, .exit (at_place rfl exits)⟩⟩
  have done := World.write_done (world := { memory := kept.BYTES.data.toList, answers := fun _ => willing.answers z.1.DATAS.size }) (file := file) (moved := moved.toNat) (by rw [same]; exact named) (by simpa using inside)
  refine ⟨_, .write (at_place rfl writes) memory there done, ?_⟩
  show z.1.DATAS ++ #[noted (.wrote file (bytes.take allOfThem))] = _
  rw [List.take_of_length_le few]
rests_on willing_answers
rests_on Language.Host.World.write_keeps
end Language.Wasm
