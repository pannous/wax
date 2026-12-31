/- The kernel in the loaded `wax verify`: from the moment its statements have run, whatever is asked of it, in whatever order, leaves an environment that came by licensed steps. -/
import shipped_checker
import shipped_loaded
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
/-- Neither instance hands on a call through a word it computes. -/
theorem tool_direct (hosting : ToolHosting given kept) : Direct (tool_left given).1 :=
  direct_left (direct_left (direct_hosted fun f among => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp among; exact hosting.served.host _) (by computed)) (by computed)
/-- The shipped tool and its library, loaded, are two instances whose calls are those of one. Once its statements have run, so that the kernel's own are what its forms say, a host asks it for an environment and then calls the kernel's functions as it likes, in whatever order,
    handing on what they gave: the environment that stands in the store then came from the empty world by licensed steps. Or on this way the machine had no room. -/
theorem tool_session (hosting : ToolHosting given kept) {begun made now : store} {start_ : Memory} {state : State} {make : funcaddr} {environment : List val} {tokens' : List Token}
    (functions : begun.FUNCS = (tool_left given).1.FUNCS) (begins_ : start_.tostore = movedStore (tool_ways given) begun) (opened : Language.Kernel.Opened state) (bare : state.locals = []) (ready : (toolHeap hosting).ready start_)
    (stands : Held (toolHeap hosting) state.objects state.globals state.world start_) (at_make : (tool_home given).FUNCS[(placeAmong shipped.program.entries environmentKey).place.toNat]? = some make) (makes : Finishes begun make [] environment made)
    (calls : CallsServed (movedStore (tool_ways given)) shipped.program.places shipped.program.entries (toolHeap hosting) (tool_home given) made [(.atom "Environment", anEnvironment, environment)] now tokens') :
    Unmade kept state ∨ ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (places : List Nat) (end_ : Memory), end_.tostore = movedStore (tool_ways given) now ∧ next.world.Came next.all (fun _ => False) ∧ Serves next places after held' ∧
      (toolHeap hosting).ready end_ ∧ Held (toolHeap hosting) after.objects after.globals after.world end_ ∧ Tokens (toolHeap hosting) end_ tokens' held' := by
  have direct : Direct begun := fun a f body found => tool_direct hosting a f body (functions ▸ found)
  have ⟨makes, direct⟩ := call_moved (tool_ways_lead given) (tool_ways_else given) direct makes
  exact environment_served shipped_compiles (shipped_installed given) ((shipped_serving given hosting.served).serves hosting.allowed hosting.written) (by decide +kernel) opened bare ready stands at_make (begins_ ▸ makes)
    (calls.joined (tool_ways_lead given) (tool_ways_else given) direct).1
rests_on tool_session
end Language.Wasm
