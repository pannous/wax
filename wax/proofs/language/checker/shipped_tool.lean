/- The kernel in the loaded `wax verify`: whatever is asked of it, in whatever order, leaves an environment that grew from the one it had by licensed steps. -/
import shipped_checker
import shipped_loaded
import tool_direct
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
variable {given : Nat → funcinst} {kept : List Int}
/-- The tool is given the host's functions it names, and its runtime keeps at most these ints past a word, those it writes among them. -/
structure ToolHosting (given : Nat → funcinst) (kept : List Int) : Prop where
  served : ToolServed given
  allowed : Layout.Allowed kept
  written : ∀ n ∈ shipped.program.places.large, n ∈ kept
/-- Such ints are those it writes. -/
theorem tool_hosting {given : Nat → funcinst} (served : ToolServed given) : ToolHosting given shipped.program.places.large where
  served
  allowed := Layout.allowed_short (by computed)
  written _ is := is
/-- The heap of the kernel in it. -/
noncomputable abbrev toolHeap (hosting : ToolHosting given kept) : Heap (tool_store given).FUNCS := (shipped_serving given hosting.served).heap kept
/-- The shipped tool and its library, loaded, are two instances whose calls are those of one. Its statements make its environment. Where that stands as the kernel's rules want it (`Serves`), whoever then calls the kernel's functions, in whatever order, handing on
    what they gave, holds an environment that grew from it by licensed steps. Or at one of these calls the machine had no room. -/
theorem tool_session (hosting : ToolHosting given kept) {begun now : store} {start_ : Memory} {s : Setting} {places : List Nat} {state : State} {held : List (Typing.Ty × Value)} {tokens tokens' : List Token}
    (functions : begun.FUNCS = (tool_left given).1.FUNCS) (begins_ : start_.tostore = movedStore (tool_ways given) begun) (serves : Serves s places state held) (ready : (toolHeap hosting).ready start_)
    (stands : Held (toolHeap hosting) state.objects state.globals state.world start_) (known : Tokens (toolHeap hosting) start_ tokens held)
    (calls : CallsServed (movedStore (tool_ways given)) shipped.program.places shipped.program.entries (toolHeap hosting) (tool_home given) begun tokens now tokens') :
    (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
    ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (more : List Nat) (end_ : Memory), end_.tostore = movedStore (tool_ways given) now ∧ Session state held after held' ∧ s.Grows next ∧ Serves next (places ++ more) after held' ∧
      (toolHeap hosting).ready end_ ∧ Held (toolHeap hosting) after.objects after.globals after.world end_ ∧ Tokens (toolHeap hosting) end_ tokens' held' :=
  shipped_session (tool_ways_lead given) (tool_ways_else given) (fun a f body found => tool_direct hosting.served.host a f body (functions ▸ found)) begins_ (shipped_installed given)
    ((shipped_serving given hosting.served).serves hosting.allowed hosting.written) serves ready stands known calls
rests_on tool_session
end Language.Wasm
