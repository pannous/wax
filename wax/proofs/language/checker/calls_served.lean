/- Calls of a module's functions one after the other, by a host that holds the words it was given and hands them on: the module may be any whose functions are read against the checker's forms. -/
import finished
import sessions
import program_start
import laws_started
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

/-! The functions of the kernel that let something into an environment. -/
abbrev anEnvironment : Ty := .record "Environment"
abbrev aDeclaration : Ty := .record "Declaration"
abbrev declaredKey : String := key% "declared (Environment, Declaration, bool) -> int"
abbrev promiseKey : String := key% "promise (Environment, Declaration, bool, bool) -> ø"
abbrev inductiveKey : String := key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts"
abbrev quotientsKey : String := key% "quotients_declared (Environment, Term) -> ø"
abbrev equalityKey : String := key% "equality_declared (Environment) -> int"
abbrev logicKey : String := key% "logic_declared (Environment) -> ø"
abbrev countKey : String := key% "count_declared (Environment) -> int"
abbrev intKey : String := key% "int_declared (Environment) -> int"

variable {m : moduleinst} {own : Places} {entries : List Entry} {kept : List Int}
/-- What a host holds: the type of the value in the forms, the type of its words in the module, and the words. -/
abbrev Token := Typing.Ty × Ty × List val
variable {functions : Array funcinst} {heap : Heap functions} {first now : store} {start_ : Memory} {tokens tokens' : List Token} {held : List (Typing.Ty × Value)} {places : List Nat} {state : State}
/-- The words for a function's parameters: what the host holds, or words for a number, a truth, a text or nothing. -/
inductive Arguments (heap : Heap functions) (s : store) (tokens : List Token) : List Typing.Ty → List Ty → List val → Prop
  | nil : Arguments heap s tokens [] [] []
  | held {of : Typing.Ty} {type : Ty} {one more : List val} {takes : List Typing.Ty} {types : List Ty} : (of, type, one) ∈ tokens → Arguments heap s tokens takes types more → Arguments heap s tokens (of :: takes) (type :: types) (more ++ one)
  | written {of : Typing.Ty} {type : Ty} {value : Value} {one more : List val} {takes : List Typing.Ty} {types : List Ty} : CallerWrites of value → (∀ at_ : Memory, at_.tostore = s → heap.ready at_ → Stands heap at_ type value one) → Arguments heap s tokens takes types more → Arguments heap s tokens (of :: takes) (type :: types) (more ++ one)
/-- A finished call from outside, in fewer than 2^62 steps, that gave an answer, from one store to another. -/
def Finishes (s : store) (address : funcaddr) (words answer : List val) (now : store) : Prop :=
  ∃ start stop steps, Invoke_ s address words.reverse start ∧ Takes steps start stop ∧ steps < 2 ^ 62 ∧ stop.2 = result_to_instrs (.VALS answer) ∧ stop.1.1 = now
/-- Such calls of the module's functions, each from the store the one before left; `seen` is that store as the heap reads it. -/
inductive CallsServed (seen : store → store) (own : Places) (entries : List Entry) (heap : Heap functions) (m : moduleinst) (first : store) (tokens : List Token) : store → List Token → Prop
  | start : CallsServed seen own entries heap m first tokens first tokens
  | call {s now : store} {tokens' : List Token} {key : String} {takes : List Typing.Ty} {gives : Typing.Ty} {types : List Ty} {given : Ty} {address : funcaddr} {words answer : List val} :
      CallsServed seen own entries heap m first tokens s tokens' → Fulfils key takes gives → EmittedAmong exported own entries key types given →
      m.FUNCS[(placeAmong entries key).place.toNat]? = some address → Arguments heap (seen s) tokens' takes types words →
      Finishes s address words answer now → CallsServed seen own entries heap m first tokens now ((gives, given, answer) :: tokens')
/-- Each word a host holds stands for a value of its type that the forms gave. -/
def Tokens (heap : Heap functions) (s : Memory) (tokens : List Token) (held : List (Typing.Ty × Value)) : Prop := ∀ of type words, (of, type, words) ∈ tokens → ∃ value, (of, value) ∈ held ∧ Stands heap s type value words
theorem Tokens.arguments (h : Tokens heap start_ tokens held) (ready : heap.ready start_) {takes : List Typing.Ty} {types : List Ty} {words : List val} (arguments : Arguments heap start_.tostore tokens takes types words) : ∃ values, StandAll heap start_ types values words ∧ Typing.Each (Handed held) takes values := by
  induction arguments with
  | nil => exact ⟨[], .nil, .nil⟩
  | held among _ ih => obtain ⟨values, stand, each⟩ := ih; obtain ⟨value, is, stands⟩ := h _ _ _ among; exact ⟨value :: values, .cons stands stand, .cons (.inl is) each⟩
  | written plain stands _ ih => obtain ⟨values, stand, each⟩ := ih; exact ⟨_ :: values, .cons (stands _ rfl ready) stand, .cons (.inr plain) each⟩
/-- Whatever a host calls of the functions the kernel's laws are made with, in whatever order, and hands them of what they gave: the environment in the store came of the first by licensed steps. Or at one of
    these calls the machine had no room. -/
theorem session_served (check : compiles exported own entries = true) (installed : Installed functions m entries) (served : heap.Serves m own (.machine kept)) (h : Serves s places state held) (ready : heap.ready start_) (stands : Held heap state.objects state.globals state.world start_)
    (known : Tokens heap start_ tokens held) (calls : CallsServed id own entries heap m start_.tostore tokens now tokens') :
    (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
    ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (more : List Nat) (end_ : Memory), end_.tostore = now ∧ Session state held after held' ∧ s.Grows next ∧ Serves next (places ++ more) after held' ∧
      heap.ready end_ ∧ Held heap after.objects after.globals after.world end_ ∧ Tokens heap end_ tokens' held' := by
  suffices goes : (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
      ∃ (after : State) (held' : List (Typing.Ty × Value)) (end_ : Memory), end_.tostore = now ∧ Session state held after held' ∧ heap.ready end_ ∧ Held heap after.objects after.globals after.world end_ ∧ Tokens heap end_ tokens' held' by
    refine goes.imp id fun ⟨after, held', end_, same, session, rest⟩ => ?_
    obtain ⟨next, more, grows, serves⟩ := h.session session
    exact ⟨after, held', next, more, end_, same, session, grows, serves, rest⟩
  induction calls with
  | start => exact .inr ⟨state, held, start_, rfl, .start, ready, stands, known⟩
  | call _ signed emitted at_address arguments answered ih =>
    obtain ⟨start, stop, steps, invoked, run, short, final, is⟩ := answered
    rcases ih with cramped | ⟨before, held', begin_, rfl, session, ready, stands, known⟩
    · exact .inl cramped
    obtain ⟨values, stand, handed⟩ := known.arguments ready arguments
    obtain ⟨function, rfl, rfl⟩ := emitted
    rcases compiled_whole rfl (compiles_carries check installed served) function at_address ready stands stand invoked run short final with cramped | ⟨after, ending, runs, s', is', later, stands, answers⟩
    · exact .inl ⟨before, held', _, values, session, cramped⟩
    cases answers with | value answer_stands =>
    refine .inr ⟨after, _, s', is'.symm.trans is, session.call signed handed runs, later.1, stands, fun of type words among => ?_⟩
    rcases List.mem_cons.mp among with same | among
    · cases same; exact ⟨_, .head _, answer_stands⟩
    · obtain ⟨value, is, stands⟩ := known _ _ _ among
      exact ⟨value, .tail _ is, stands.later later⟩
rests_on session_served
/-- On the way from this state the machine had no room: at the call that makes the environment, or at one after it. -/
def Unmade (kept : List Int) (state : State) : Prop := Cramped exported kept state environmentKey [] ∨
  ∃ made e between held' key values, Runs exported state environmentKey [] made (.value e) ∧ Session made [(.atom "Environment", e)] between held' ∧ Cramped exported kept between key values
/-- A host that asks the program, once its statements have run, for an environment and then calls its functions as it likes, in whatever order, handing on what they gave: the environment that stands in the store then came from the empty world by licensed steps. -/
theorem environment_served (check : compiles exported own entries = true) (installed : Installed functions m entries) (served : heap.Serves m own (.machine kept)) (emitted : EmittedAmong exported own entries environmentKey [] anEnvironment)
    (opened : Language.Kernel.Opened state) (bare : state.locals = []) (ready : heap.ready start_) (stands : Held heap state.objects state.globals state.world start_) {make : funcaddr} {environment : List val} {made : store}
    (at_make : m.FUNCS[(placeAmong entries environmentKey).place.toNat]? = some make) (makes : Finishes start_.tostore make [] environment made)
    (calls : CallsServed id own entries heap m made [(.atom "Environment", anEnvironment, environment)] now tokens') :
    Unmade kept state ∨ ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (places : List Nat) (end_ : Memory), end_.tostore = now ∧ next.world.Came next.all (fun _ => False) ∧ Serves next places after held' ∧
      heap.ready end_ ∧ Held heap after.objects after.globals after.world end_ ∧ Tokens heap end_ tokens' held' := by
  obtain ⟨start, stop, steps, invoked, run, short, final, is⟩ := makes
  obtain ⟨function, takes_is, gives_is⟩ := emitted
  rcases compiled_whole rfl (compiles_carries check installed served) function at_make (before := state) ready stands (values := []) (vs := []) (takes_is ▸ .nil) invoked run short final with cramped | ⟨made_, ending, runs, s', is', later, stands', answers⟩
  · exact .inl (.inl cramped)
  cases answers with | value answer_stands =>
  rw [gives_is] at answer_stands
  obtain ⟨ends, same⟩ := environment_called bare runs
  obtain ⟨r, places, env, started⟩ := environment_started opened.primed ends
  have serves := (laws_ready_first (s := ⟨World.empty, r, fun _ => none, fun _ => False⟩) started (fun _ => False.elim) (same ▸ opened.unkept)).serves env
  obtain rfl : s'.tostore = made := is'.symm.trans is
  rcases session_served check installed served serves later.1 stands' (fun of type words among => by cases List.mem_singleton.mp among; exact ⟨_, .head _, answer_stands⟩) calls with ⟨between, held', key, values, session, cramped⟩ | ⟨last, held', next, more, end_, there, _, grows, serves', rest⟩
  · exact .inl (.inr ⟨made_, _, between, held', key, values, runs, session, cramped⟩)
  · exact .inr ⟨last, held', next, _, end_, there, by have := grows.became; rw [grows.toFollows.none rfl] at this; exact this, serves', rest⟩
rests_on environment_served
end Language.Wasm
