/- The checker as it is shipped, inside `wax verify`: the tool's module joined with the library it imports, two instances that run as one, and in it each function of the kernel read against the forms the checker's theorems speak of. -/
import shipped_parts
import calls_served
import joined_runs
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]

/-- Each function of the kernel in the shipped tool is what its forms compile to. -/
compiled_by_parts shipped_compiles : shipped.program of 32
rests_on shipped_compiles

variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst} {kept : List Int} {now : store} {start_ : Memory} {tokens tokens' : List Token} {held : List (Typing.Ty × Value)}
  {places : List Nat} {state : State}
/-- Calls into linked instances are such calls of the instance they are joined to. -/
theorem CallsServed.joined {ways : moduleinst → Way} {own : Places} {entries : List Entry} {first : store} (leads : ∀ m, (ways m).Leads m) (empty : (ways ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩).home = ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩) (all : Direct first)
    (calls : CallsServed (movedStore ways) own entries heap m first tokens now tokens') : CallsServed id own entries heap m (movedStore ways first) tokens (movedStore ways now) tokens' ∧ Direct now := by
  induction calls with
  | start => exact ⟨.start, all⟩
  | call _ signed emitted at_address arguments answered ih =>
    have ⟨before, all⟩ := ih
    have ⟨answered, all⟩ := call_moved leads empty all answered
    exact ⟨.call before signed emitted at_address arguments answered, all⟩

/-- The shipped tool runs as two linked instances, its own and the library's. Where each number of either stands for what its number in the joined module does in one instance, and the functions of the store, read there, are the joined module's, and
    the heap serves them: whatever is called of the kernel's functions, in whatever order, and handed what they gave, the environment in the store came of the first by licensed steps. Or at one of these calls the machine had no room. -/
theorem shipped_session {ways : moduleinst → Way} {first : store} {heap : Heap (movedStore ways first).FUNCS} (leads : ∀ m, (ways m).Leads m) (empty : (ways ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩).home = ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[]⟩)
    (all : Direct first) (begins_ : start_.tostore = movedStore ways first) (installed : Installed (movedStore ways first).FUNCS m shipped.program.entries) (served : heap.Serves m shipped.program.places (.machine kept)) (h : Serves s places state held)
    (ready : heap.ready start_) (stands : Held heap state.objects state.globals state.world start_) (known : Tokens heap start_ tokens held)
    (calls : CallsServed (movedStore ways) shipped.program.places shipped.program.entries heap m first tokens now tokens') :
    (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
    ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (more : List Nat) (end_ : Memory), end_.tostore = movedStore ways now ∧ Session state held after held' ∧ s.Grows next ∧ Serves next (places ++ more) after held' ∧
      heap.ready end_ ∧ Held heap after.objects after.globals after.world end_ ∧ Tokens heap end_ tokens' held' :=
  session_served shipped_compiles installed served h ready stands known (begins_ ▸ (calls.joined leads empty all).1)
rests_on shipped_session

/-- The functions that let something into an environment all stand in the shipped tool, each of its type. -/
theorem shipped_doors :
    let emitted := EmittedAmong exported shipped.program.places shipped.program.entries
    emitted environmentKey [] anEnvironment ∧ emitted declaredKey [anEnvironment, aDeclaration, .truth] .int ∧ emitted promiseKey [anEnvironment, aDeclaration, .truth, .truth] .nothing ∧
    emitted inductiveKey [anEnvironment, .record "InductiveBlock", .truth] (.record "InductiveFacts") ∧ emitted quotientsKey [anEnvironment, .record "Term"] .nothing ∧ emitted equalityKey [anEnvironment] .int ∧
    emitted logicKey [anEnvironment] .nothing ∧ emitted countKey [anEnvironment] .int ∧ emitted intKey [anEnvironment] .int := by decide +kernel
rests_on shipped_doors
end Language.Wasm
