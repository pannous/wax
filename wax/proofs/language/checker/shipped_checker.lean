/- The checker as it is shipped, inside `wax verify`: the tool's module joined with the library it imports, and in it each function of the kernel read against the forms the checker's theorems speak of. -/
import shipped_parts
import calls_served
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]

/-- Each function of the kernel in the shipped tool is what its forms compile to. -/
compiled_by_parts shipped_compiles : shipped.program
rests_on shipped_compiles

variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst} {kept : List Int} {now : store} {start_ : Memory} {tokens tokens' : List Token} {held : List (Typing.Ty × Value)}
  {places : List Nat} {state : State}
/-- Where the shipped tool's functions stand in a store and the heap serves them, whatever is called of the kernel's functions, in whatever order, and handed what they gave: the environment in the store came
    of the first by licensed steps. Or at one of these calls the machine had no room. -/
theorem shipped_session (installed : Installed functions m shipped.program.entries) (served : heap.Serves m shipped.program.places (.machine kept)) (h : Serves s places state held) (ready : heap.ready start_)
    (stands : Held heap state.objects state.globals state.world start_) (known : Tokens heap start_ tokens held) (calls : CallsServed shipped.program.places shipped.program.entries heap m start_.tostore tokens now tokens') :
    (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
    ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (more : List Nat) (end_ : Memory), end_.tostore = now ∧ Session state held after held' ∧ s.Grows next ∧ Serves next (places ++ more) after held' ∧
      heap.ready end_ ∧ Held heap after.objects after.globals after.world end_ ∧ Tokens heap end_ tokens' held' :=
  session_served shipped_compiles installed served h ready stands known calls
rests_on shipped_session

/-- The functions that let something into an environment all stand in the shipped tool, each of its type. -/
theorem shipped_doors :
    let emitted := EmittedAmong exported shipped.program.places shipped.program.entries
    emitted environmentKey [] anEnvironment ∧ emitted declaredKey [anEnvironment, aDeclaration, .truth] .int ∧ emitted promiseKey [anEnvironment, aDeclaration, .truth, .truth] .nothing ∧
    emitted inductiveKey [anEnvironment, .record "InductiveBlock", .truth] (.record "InductiveFacts") ∧ emitted quotientsKey [anEnvironment, .record "Term"] .nothing ∧ emitted equalityKey [anEnvironment] .int ∧
    emitted logicKey [anEnvironment] .nothing ∧ emitted countKey [anEnvironment] .int ∧ emitted intKey [anEnvironment] .int := by decide +kernel
rests_on shipped_doors
end Language.Wasm
