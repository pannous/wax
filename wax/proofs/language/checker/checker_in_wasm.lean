/- The kernel's checker in its emitted wasm: what a finished call of `declared`, `promise`, `inductive_declared` or `quotients_declared` lets into the environment, the rules license. -/
import program_loaded
import beginning
import program_start
import laws_started
import sessions
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

variable {one other : funcinst} {stop : config} {kept : List Int} {answer : List val}
  {world : World} {r : Roll} {waits : Int → Prop} {all : Dependences} {places : List Nat} {state : State}
  {names : List String} {written : WrittenBlock} {equality : Int} {declared : Declared} {law : Bool} {offered : Option Term} {d e : Value}

/-- A finished call of a function of the loaded checker's module that gave an answer; and what it left, where the machine had room for it. -/
abbrev Checked (one other : funcinst) (kept : List Int) (before : State) (key : String) (takes : List Ty) (values : List Value) (stop : config) (answer : List val) : Prop :=
  LoadedCall one other kept before key takes values stop (.VALS answer)
abbrev Lets (one other : funcinst) (kept : List Int) (before : State) (key : String) (given : Ty) (values : List Value) (stop : config) (answer : List val) (holds : State → Value → Prop) : Prop :=
  Leaving exported (programHeap one other kept) kept before key given values stop answer holds
abbrev anEnvironment : Ty := .record "Environment"
abbrev aDeclaration : Ty := .record "Declaration"

abbrev declaredKey : String := key% "declared (Environment, Declaration, bool) -> int"
/-- The kernel's emitted `declared` lets a declaration in only where the rules license it. -/
theorem declared_in_wasm (core : Bool) (hosting : Hosting one other kept) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (call : Checked one other kept state declaredKey [anEnvironment, aDeclaration, .truth] [e, d, .truth core] stop answer) :
    Lets one other kept state declaredKey .int [e, d, .truth core] stop answer (DeclaredStarts world r waits all places state declared law offered d e) :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => declared_started core h env offers runs
rests_on declared_in_wasm

abbrev promiseKey : String := key% "promise (Environment, Declaration, bool, bool) -> ø"
/-- So does its `promise`: the axiom that waits for its declaration. -/
theorem promise_in_wasm (core named : Bool) (axiomatic : Axiomatic (r.across places state.objects) d) (bare : offered = none) (hosting : Hosting one other kept) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (call : Checked one other kept state promiseKey [anEnvironment, aDeclaration, .truth, .truth] [e, d, .truth core, .truth named] stop answer) :
    Lets one other kept state promiseKey .nothing [e, d, .truth core, .truth named] stop answer fun after _ => PromiseStarts world r waits all places declared law offered after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => promise_started core named axiomatic bare h env offers runs
rests_on promise_in_wasm

abbrev inductiveKey : String := key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts"
/-- Its `inductive_declared` lets types in with their cases and recursors as the rules make them. -/
theorem inductive_in_wasm {w levels : Value} (core : Bool) (hosting : Hosting one other kept) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (writes : Writes (r.across places state.objects) written w)
    (called_ : BlockCalled (Unawaited waits state.objects e) (r.across places state.objects) w) (apart_ : ∀ type, Unawaited waits state.objects e (type ++ ".recursor")) (levelled : Levelled (r.across places state.objects) levels w)
    (named : Items (r.across places state.objects) (names.map .text) levels) (call : Checked one other kept state inductiveKey [anEnvironment, .record "InductiveBlock", .truth] [e, w, .truth core] stop answer) :
    Lets one other kept state inductiveKey (.record "InductiveFacts") [e, w, .truth core] stop answer fun after _ => InductiveStarts world r waits all places names written after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => inductive_started core h env writes called_ apart_ levelled named runs
rests_on inductive_in_wasm

abbrev quotientsKey : String := key% "quotients_declared (Environment, Term) -> ø"
/-- And its `quotients_declared` the quotients. -/
theorem quotients_in_wasm {others : List Level} {x : Value} (hosting : Hosting one other kept) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (clear_ : ∀ name ∈ Quotients.names, Unawaited waits state.objects e name)
    (hx : Kernel.Held (r.across places state.objects) (.constant equality others) x) (call : Checked one other kept state quotientsKey [anEnvironment, .record "Term"] [e, x] stop answer) :
    Lets one other kept state quotientsKey .nothing [e, x] stop answer fun after _ => QuotientsStart world r waits all places equality after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => quotients_started h env clear_ hx runs
rests_on quotients_in_wasm

/-! What the kernel declares by itself, from an environment in which no promise waits. -/
variable {s : Setting}
abbrev equalityKey : String := key% "equality_declared (Environment) -> int"
/-- Equality with its laws. -/
theorem equality_in_wasm (hosting : Hosting one other kept) (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (call : Checked one other kept state equalityKey [anEnvironment] [e] stop answer) :
    Lets one other kept state equalityKey .int [e] stop answer fun after _ => LawsStart s s.Grows places after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => equality_started h env runs
rests_on equality_in_wasm
abbrev logicKey : String := key% "logic_declared (Environment) -> ø"
/-- What is true and false with its laws. -/
theorem logic_in_wasm (hosting : Hosting one other kept) (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (call : Checked one other kept state logicKey [anEnvironment] [e] stop answer) :
    Lets one other kept state logicKey .nothing [e] stop answer fun after _ => LawsStart s s.Grows places after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => logic_started h env runs
rests_on logic_in_wasm
abbrev countKey : String := key% "count_declared (Environment) -> int"
/-- The counts, where the environment has none. -/
theorem count_in_wasm (uncounted : s.world.counting = none) (none_ : s.r.counts = []) (hosting : Hosting one other kept) (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (call : Checked one other kept state countKey [anEnvironment] [e] stop answer) :
    Lets one other kept state countKey .int [e] stop answer fun after _ => LawsStart s s.Grows places after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => count_started uncounted none_ h env runs
rests_on count_in_wasm
abbrev intKey : String := key% "int_declared (Environment) -> int"
/-- The ints, where it has none. -/
theorem int_in_wasm (unsigned : s.world.signs = none) (hosting : Hosting one other kept) (h : LawsReady s places state) (env : Like places e (.object s.r.record)) (call : Checked one other kept state intKey [anEnvironment] [e] stop answer) :
    Lets one other kept state intKey .int [e] stop answer fun after _ => LawsStart s s.Follows places after :=
  (called_finished hosting call).leaves rfl program_compiles (by decide +kernel) fun runs => int_started unsigned h env runs
rests_on int_in_wasm

/-! Calls one after the other, by a host that holds the words it was given and hands them on. -/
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
/-- Such calls of the module's functions, each from the store the one before left. -/
inductive CallsServed (one other : funcinst) (kept : List Int) (first : store) (tokens : List Token) : store → List Token → Prop
  | start : CallsServed one other kept first tokens first tokens
  | call {s now : store} {tokens' : List Token} {key : String} {takes : List Typing.Ty} {gives : Typing.Ty} {types : List Ty} {given : Ty} {address : funcaddr} {words answer : List val} :
      CallsServed one other kept first tokens s tokens' → Signed key ⟨[], takes, .plain gives⟩ → EmittedAmong exported module.program.places module.program.entries key types given →
      (left one other).2.FUNCS[(placeAmong module.program.entries key).place.toNat]? = some address → Arguments (programHeap one other kept) s tokens' takes types words →
      Finishes s address words answer now → CallsServed one other kept first tokens now ((gives, given, answer) :: tokens')
/-- Each word a host holds stands for a value of its type that the forms gave. -/
def Tokens (heap : Heap functions) (s : Memory) (tokens : List Token) (held : List (Typing.Ty × Value)) : Prop := ∀ of type words, (of, type, words) ∈ tokens → ∃ value, (of, value) ∈ held ∧ Stands heap s type value words
theorem Tokens.arguments (h : Tokens heap start_ tokens held) (ready : heap.ready start_) {takes : List Typing.Ty} {types : List Ty} {words : List val} (arguments : Arguments heap start_.tostore tokens takes types words) : ∃ values, StandAll heap start_ types values words ∧ Typing.Each (Handed held) takes values := by
  induction arguments with
  | nil => exact ⟨[], .nil, .nil⟩
  | held among _ ih => obtain ⟨values, stand, each⟩ := ih; obtain ⟨value, is, stands⟩ := h _ _ _ among; exact ⟨value :: values, .cons stands stand, .cons (.inl is) each⟩
  | written plain stands _ ih => obtain ⟨values, stand, each⟩ := ih; exact ⟨_ :: values, .cons (stands _ rfl ready) stand, .cons (.inr plain) each⟩
/-- Whatever a host calls of the functions the kernel's laws are made with, in whatever order, and hands them of what they gave: the environment in the store came of the first by licensed steps. Or at one of
    these calls the machine had no room. -/
theorem session_in_wasm (hosting : Hosting one other kept) (h : Serves s places state held) (ready : (programHeap one other kept).ready start_) (stands : Held (programHeap one other kept) state.objects state.globals state.world start_)
    (known : Tokens (programHeap one other kept) start_ tokens held) (calls : CallsServed one other kept start_.tostore tokens now tokens') :
    (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
    ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (more : List Nat) (end_ : Memory), end_.tostore = now ∧ Session state held after held' ∧ s.Grows next ∧ Serves next (places ++ more) after held' ∧
      (programHeap one other kept).ready end_ ∧ Held (programHeap one other kept) after.objects after.globals after.world end_ ∧ Tokens (programHeap one other kept) end_ tokens' held' := by
  suffices goes : (∃ between held' key values, Session state held between held' ∧ Cramped exported kept between key values) ∨
      ∃ (after : State) (held' : List (Typing.Ty × Value)) (end_ : Memory), end_.tostore = now ∧ Session state held after held' ∧ (programHeap one other kept).ready end_ ∧ Held (programHeap one other kept) after.objects after.globals after.world end_ ∧ Tokens (programHeap one other kept) end_ tokens' held' by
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
    rcases compiled_whole rfl (compiles_carries program_compiles (program_installed one other) (loaded_serves one other hosting.served hosting.allowed hosting.written)) function at_address ready stands stand invoked run short final with cramped | ⟨after, ending, runs, s', is', later, stands, answers⟩
    · exact .inl ⟨before, held', _, values, session, cramped⟩
    cases answers with | value answer_stands =>
    refine .inr ⟨after, _, s', is'.symm.trans is, session.call signed handed runs, later.1, stands, fun of type words among => ?_⟩
    rcases List.mem_cons.mp among with same | among
    · cases same; exact ⟨_, .head _, answer_stands⟩
    · obtain ⟨value, is, stands⟩ := known _ _ _ among
      exact ⟨value, .tail _ is, stands.later later⟩
rests_on session_in_wasm

/-! From the module as its loading leaves it. -/
/-- A program's state before its statements, in the loaded module. -/
noncomputable abbrev unbegun (one other : funcinst) : State := { world := first_world (left one other).1 (left one other).2 }
/-- The statements, where they end with a value, leave what the theorems start from. Lean evaluates them (`opens`), outside its kernel. -/
def Opens (one other : funcinst) : Prop := ∀ after ending value, Ends exported (unbegun one other) others after ending → called ending = .value value → Kernel.Opened { after with locals := [] }
theorem opened_in_wasm (hosting : Hosting one other kept) {address : funcaddr} {ended : store} (at_address : (left one other).2.FUNCS[statementsPlace]? = some address) (answers : Finishes (left one other).1 address [] answer ended) :
    (∃ after ending, Ends (exported.within (.machine kept)) (unbegun one other) others after ending ∧ called ending = .stuck unsaid) ∨
    ∃ (after : State) (ending : Language.Forms.Outcome) (value : Value) (end_ : Memory), Ends exported (unbegun one other) others after ending ∧ called ending = .value value ∧ end_.tostore = ended ∧
      (programHeap one other kept).ready end_ ∧ Held (programHeap one other kept) after.objects after.globals after.world end_ := by
  obtain ⟨start, stop, steps, invoked, run, short, final, is⟩ := answers
  have ends := ends_of_steps run final
  obtain ⟨_, _, _, _⟩ := invoked
  obtain ⟨s, after, s', ending, means, said⟩ := statements_run one other hosting.served hosting.allowed hosting.written (under := []) (rest := []) (d := steps + 1) (by omega) at_address
    (values_within (given := [.REF_FUNC_ADDR address]) (rest := [.CALL_REF _]) (values_cons (by simp [instr_is_val]) values_nil) (by simpa [vals_to_instrs] using ends))
  rcases said with said | ⟨later, held, ⟨value, _, gives, _, ended_⟩ | ⟨_, fell⟩⟩
  · exact .inl ⟨after, ending, means, said⟩
  · have whole : Ends exported (unbegun one other) others after ending := by
      obtain ⟨finite, depth, ran⟩ := means
      exact ⟨finite, depth, (run_within exported rfl _ _ _ _ (by rw [ran]; rintro rfl; cases gives)).trans ran⟩
    exact .inr ⟨after, ending, value, s', whole, gives, by rw [← is, (ends_done ended_).1], later.1, held⟩
  · generalize called ending = out at fell
    cases fell <;> simp [Language.Wasm.finished] at *
rests_on opened_in_wasm
/-- Somewhere on this way the machine had no room: at the statements, at the call that makes the environment, or at one after it. -/
def Unroomed (one other : funcinst) (kept : List Int) : Prop :=
  (∃ after ending, Ends (exported.within (.machine kept)) (unbegun one other) others after ending ∧ called ending = .stuck unsaid) ∨
  ∃ begun ending value, Ends exported (unbegun one other) others begun ending ∧ called ending = .value value ∧ (Cramped exported kept { begun with locals := [] } environmentKey [] ∨
    ∃ made e between held' key values, Runs exported { begun with locals := [] } environmentKey [] made (.value e) ∧ Session made [(.atom "Environment", e)] between held' ∧ Cramped exported kept between key values)
/-- A host that loads the checker's module, has its statements run, asks it for an environment and then calls its functions as it likes, in whatever order, handing on what they gave: the environment that stands in the store then came from the empty world by licensed steps. -/
theorem host_in_wasm (hosting : Hosting one other kept) (opens : Opens one other) {begin_ make : funcaddr} {nothing_ environment : List val} {begun made : store}
    (at_begin : (left one other).2.FUNCS[statementsPlace]? = some begin_) (begins_ : Finishes (left one other).1 begin_ [] nothing_ begun)
    (at_make : (left one other).2.FUNCS[(placeAmong module.program.entries environmentKey).place.toNat]? = some make) (makes : Finishes begun make [] environment made)
    (calls : CallsServed one other kept made [(.atom "Environment", anEnvironment, environment)] now tokens') :
    Unroomed one other kept ∨ ∃ (after : State) (held' : List (Typing.Ty × Value)) (next : Setting) (places : List Nat) (end_ : Memory), end_.tostore = now ∧ next.world.Came next.all (fun _ => False) ∧ Serves next places after held' ∧
      (programHeap one other kept).ready end_ ∧ Held (programHeap one other kept) after.objects after.globals after.world end_ ∧ Tokens (programHeap one other kept) end_ tokens' held' := by
  rcases opened_in_wasm hosting at_begin begins_ with cramped | ⟨after, ending, value, s, means, gives, rfl, ready, stands⟩
  · exact .inl (.inl cramped)
  have opened := opens _ _ _ means gives
  obtain ⟨start, stop, steps, invoked, run, short, final, is⟩ := makes
  have emitted : EmittedAmong exported module.program.places module.program.entries environmentKey [] anEnvironment := by decide +kernel
  obtain ⟨function, takes_is, gives_is⟩ := emitted
  rcases compiled_whole rfl (compiles_carries program_compiles (program_installed one other) (loaded_serves one other hosting.served hosting.allowed hosting.written)) function at_make (before := { after with locals := [] }) ready stands (values := []) (vs := []) (takes_is ▸ .nil) invoked run short final with cramped | ⟨made_, ending', runs, s', is', later, stands', answers⟩
  · exact .inl (.inr ⟨after, ending, value, means, gives, .inl cramped⟩)
  cases answers with | value answer_stands =>
  rw [gives_is] at answer_stands
  obtain ⟨ends, same⟩ := environment_called rfl runs
  obtain ⟨r, places, env, started⟩ := environment_started opened.primed ends
  have serves := (laws_ready_first (s := ⟨World.empty, r, fun _ => none⟩) started (same ▸ opened.unkept)).serves env
  obtain rfl : s'.tostore = made := is'.symm.trans is
  rcases session_in_wasm hosting serves later.1 stands' (fun of type words among => by cases List.mem_singleton.mp among; exact ⟨_, .head _, answer_stands⟩) calls with ⟨between, held', key, values, session, cramped⟩ | ⟨last, held', next, more, end_, there, _, grows, serves', rest⟩
  · exact .inl (.inr ⟨after, ending, value, means, gives, .inr ⟨made_, _, between, held', key, values, runs, session, cramped⟩⟩)
  · exact .inr ⟨last, held', next, _, end_, there, grows.became, serves', rest⟩
rests_on host_in_wasm
end Language.Wasm
