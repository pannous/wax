/- The kernel's checker in its emitted wasm: what a finished call of `declared`, `promise`, `inductive_declared` or `quotients_declared` lets into the environment, the rules license. -/
import program_loaded
import program_start
import laws_started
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
end Language.Wasm
