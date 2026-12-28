/- The kernel's checker in its emitted wasm: what a finished call of `declared`, `promise`, `inductive_declared` or `quotients_declared` lets into the environment, the rules license. -/
import decoded
import finished
import program_start
namespace Language.Wasm
open _root_.Wasm Language.Forms Language.Kernel
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
compiled_functions module "checker.mod.wasm" without "invisibles_escaped(text) → text", "digits(int, int) → text", "notation_escaped(text) → text"
compiled_by_parts checker_compile : module.program without module.left_out
rests_on checker_compile

variable {functions : Array funcinst} {heap : Heap functions} {m : moduleinst} {stop : config} {kept : List Int} {answer : List val}
  {world : World} {r : Roll} {waits : Int → Prop} {all : Dependences} {places : List Nat} {state : State}
  {names : List String} {written : WrittenBlock} {equality : Int} {declared : Declared} {law : Bool} {offered : Option Term} {d e : Value}

/-- A finished call of a function of the checker's module that gave an answer; and what it left, where the machine had room for it. -/
abbrev Checked (heap : Heap functions) (m : moduleinst) (kept : List Int) (before : State) (key : String) (takes : List Ty) (values : List Value) (stop : config) (answer : List val) : Prop :=
  FinishedAmong module.program.places module.program.entries heap m kept before key takes values stop (.VALS answer)
abbrev Lets (heap : Heap functions) (kept : List Int) (before : State) (key : String) (given : Ty) (values : List Value) (stop : config) (answer : List val) (holds : State → Value → Prop) : Prop :=
  Leaving exported module.left_out heap kept before key given values stop answer holds
abbrev anEnvironment : Ty := .record "Environment"
abbrev aDeclaration : Ty := .record "Declaration"

abbrev declaredKey : String := key% "declared (Environment, Declaration, bool) -> int"
/-- The kernel's emitted `declared` lets a declaration in only where the rules license it. -/
theorem declared_in_wasm (core : Bool) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (call : Checked heap m kept state declaredKey [anEnvironment, aDeclaration, .truth] [e, d, .truth core] stop answer) :
    Lets heap kept state declaredKey .int [e, d, .truth core] stop answer (DeclaredStarts world r waits all places state declared law offered d e) :=
  call.leaves rfl checker_compile (by decide +kernel) fun runs => declared_started core h env offers runs
rests_on declared_in_wasm

abbrev promiseKey : String := key% "promise (Environment, Declaration, bool, bool) -> ø"
/-- So does its `promise`: the axiom that waits for its declaration. -/
theorem promise_in_wasm (core named : Bool) (axiomatic : Axiomatic (r.across places state.objects) d) (bare : offered = none) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (call : Checked heap m kept state promiseKey [anEnvironment, aDeclaration, .truth, .truth] [e, d, .truth core, .truth named] stop answer) :
    Lets heap kept state promiseKey .nothing [e, d, .truth core, .truth named] stop answer fun after _ => PromiseStarts world r waits all places declared law offered after :=
  call.leaves rfl checker_compile (by decide +kernel) fun runs => promise_started core named axiomatic bare h env offers runs
rests_on promise_in_wasm

abbrev inductiveKey : String := key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts"
/-- Its `inductive_declared` lets types in with their cases and recursors as the rules make them. -/
theorem inductive_in_wasm {w levels : Value} (core : Bool) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (writes : Writes (r.across places state.objects) written w)
    (called_ : BlockCalled (Unawaited waits state.objects e) (r.across places state.objects) w) (apart_ : ∀ type, Unawaited waits state.objects e (type ++ ".recursor")) (levelled : Levelled (r.across places state.objects) levels w)
    (named : Items (r.across places state.objects) (names.map .text) levels) (call : Checked heap m kept state inductiveKey [anEnvironment, .record "InductiveBlock", .truth] [e, w, .truth core] stop answer) :
    Lets heap kept state inductiveKey (.record "InductiveFacts") [e, w, .truth core] stop answer fun after _ => InductiveStarts world r waits all places names written after :=
  call.leaves rfl checker_compile (by decide +kernel) fun runs => inductive_started core h env writes called_ apart_ levelled named runs
rests_on inductive_in_wasm

abbrev quotientsKey : String := key% "quotients_declared (Environment, Term) -> ø"
/-- And its `quotients_declared` the quotients. -/
theorem quotients_in_wasm {others : List Level} {x : Value} (h : Started world r waits all places state) (env : Like places e (.object r.record)) (clear_ : ∀ name ∈ Quotients.names, Unawaited waits state.objects e name)
    (hx : Kernel.Held (r.across places state.objects) (.constant equality others) x) (call : Checked heap m kept state quotientsKey [anEnvironment, .record "Term"] [e, x] stop answer) :
    Lets heap kept state quotientsKey .nothing [e, x] stop answer fun after _ => QuotientsStart world r waits all places equality after :=
  call.leaves rfl checker_compile (by decide +kernel) fun runs => quotients_started h env clear_ hx runs
rests_on quotients_in_wasm
end Language.Wasm
