/- Runs of wasm with a host. The specification leaves out what a call of a host function does, so WasmPi has no step for it; here are the steps of
   the two a program that prints imports, with what `host.lean` says they do. A host keeps what it has seen of the program in the store, as data
   segments of its own: a store may always grow by some, and no module knows these. -/
import WasmPi.Execution.Instructions
import host
namespace Language.Wasm
open _root_.Wasm Language.Host

/-- The host a program runs with: its answers to the writes, by the number of data segments in the store before each, and which functions of the
    store are its own, by their names in WASI. -/
class Hosted where
  answers : Nat → Answer
  function : funcaddr → Option String
variable [Hosted]

/-- What the host has seen, as a data segment: the kind, the file or the status, the bytes. -/
def noted : Event → datainst
  | .wrote file bytes => ⟨⟨(0 :: letters file ++ bytes).toArray⟩⟩
  | .ended status => ⟨⟨(1 :: letters status).toArray⟩⟩
/-- The host's function of this name stands at this address. -/
def HostAt (z : state) (address : funcaddr) (name : String) : Prop :=
  Hosted.function address = some name ∧ ∃ callee, (funcinst_z z)[address]? = some callee ∧ callee.CODE = .host ()

/-- A call of a host function. The memory it works on is the first of the module that calls. -/
inductive HostCall : config → config → Prop where
  | write : HostAt z address "fd_write" → z.2.MODULE.MEMS[0]? = some place → z.1.MEMS[place]? = some kept →
      World.write { memory := kept.BYTES.data.toList, answers := fun _ => Hosted.answers z.1.DATAS.size } file buffers.toNat count.toNat moved.toNat = some (after, error) →
      HostCall (z, [.CONST (.I32 file), .CONST (.I32 buffers), .CONST (.I32 count), .CONST (.I32 moved), .REF_FUNC_ADDR address, .CALL_REF type])
        (({ z.1 with MEMS := z.1.MEMS.set! place ⟨kept.TYPE, ⟨after.memory.toArray⟩⟩, DATAS := z.1.DATAS ++ (after.seen.map noted).toArray }, z.2), [.CONST (.I32 error)])
  | exit : HostAt z address "proc_exit" →
      HostCall (z, [.CONST (.I32 status), .REF_FUNC_ADDR address, .CALL_REF type]) (({ z.1 with DATAS := z.1.DATAS ++ #[noted (.ended status)] }, z.2), [.TRAP])

/-- The machine refuses the memory a program asks for: the program is at that instruction, and minus one comes in its place. What stands around it a step leaves as it is. -/
inductive Refused : List instr → List instr → Prop where
  | grow : Refused [.CONST n, .MEMORY_GROW x] [.CONST (numval.ofBits n.ntype (UInt64.ofNat (inv_signed_ (size_ n.ntype) (-1))))]
  | among : Refused inner inner' → (∀ value ∈ under, instr_is_val value ≠ none) → Refused (under ++ inner ++ rest) (under ++ inner' ++ rest')
  | label : Refused inner inner' → Refused [.LABEL_ n again inner] [.LABEL_ n again' inner']
  | handler : Refused inner inner' → Refused [.HANDLER_ n catches inner] [.HANDLER_ n catches' inner']
  | frame : Refused inner inner' → Refused [.FRAME_ n own inner] [.FRAME_ n own' inner']

/-- Such a step anywhere the specification lets one be taken: among values and further instructions, in a block, a handler or a call. -/
inductive Amid (root : config → config → Prop) : config → config → Prop where
  | here : root start next → Amid root start next
  | among : Amid root (z, inner) (z', inner') → (∀ value ∈ under, instr_is_val value ≠ none) → Amid root (z, under ++ inner ++ rest) (z', under ++ inner' ++ rest)
  | label : Amid root (z, inner) (z', inner') → Amid root (z, [.LABEL_ n again inner]) (z', [.LABEL_ n again inner'])
  | handler : Amid root (z, inner) (z', inner') → Amid root (z, [.HANDLER_ n catches inner]) (z', [.HANDLER_ n catches inner'])
  | frame : Amid root ((s, own), inner) ((s', own'), inner') → Amid root ((s, outer), [.FRAME_ n own inner]) ((s', outer), [.FRAME_ n own' inner'])

/-- A step of a program with its host: the specification's own, or a call of the host. Nothing is said of a run in which memory is refused. -/
inductive Moves : config → config → Prop where
  | own : Step start next → ¬ Refused start.2 next.2 → Moves start next
  | host : Amid HostCall start next → Moves start next
end Language.Wasm
