/- Instances of a class in emitted wasm: a function that changes a field, from its forms to a finished run of its code. -/
import keys
namespace Language.Wasm
open _root_.Wasm Language.Forms
compiled_functions module "accounts.mod.wasm"

theorem accounts_compile : compiles exported module.places module.entries = true := by decide +kernel
rests_on accounts_compile

abbrev depositKey : String := key% "deposit (Account, int) -> int"
abbrev accountKey : String := variable% "account" ∈ "deposit (Account, int) -> int"
abbrev amountKey : String := variable% "amount" ∈ "deposit (Account, int) -> int"
abbrev plusKey : String := key% "+ (int, int) -> int"
/-- Where the module puts `deposit`, and its type. -/
noncomputable abbrev depositPlace : Signature := ((module.entries.lookup depositKey).map (·.1)).getD ⟨0, [], .nothing⟩

/-- The account at this place with another balance, every other object as it was. -/
def State.paid (state : State) (place : Nat) (fields : List (String × Value)) (balance : Int) : State :=
  { state with objects := state.objects.set place (.record "Account" (replaced "balance" (.int balance) fields)) }

/-- `deposit` adds the amount to the account's balance and gives the new one. -/
theorem deposit_runs {state : State} {fields : List (String × Value)} {balance : Int} (amount : Int) (there : state.objects[place]? = some (.record "Account" fields))
    (has : fields.lookup "balance" = some (.int balance)) :
    Runs exported state depositKey [.object place, .int amount] (State.paid state place fields (balance + amount)) (.value (.int (balance + amount))) := by
  have inside : place < state.objects.length := (List.getElem?_eq_some_iff.mp there).1
  have known : exported.function depositKey = some (function% "deposit (Account, int) -> int") := by computes
  have adds : exported.function plusKey = some (function% "+ (int, int) -> int") := by computes
  let entered : State := { state with locals := [accountKey, amountKey].zip [.object place, .int amount] }
  have account_is {objects : List Language.Forms.Object} : Language.Forms.Ends exported { entered with objects } (.name accountKey) { entered with objects } (.value (.object place)) := .name (by simp [entered, State.read])
  have given_is : Language.Forms.Ends exported entered (.name amountKey) entered (.value (.int amount)) := .name (by simp [entered, State.read, List.lookup, show (amountKey == accountKey) = false by decide])
  have old : Language.Forms.Ends exported entered (.get (.name accountKey) "balance") entered (.value (.int balance)) := .get account_is (by simp [entered, State.part, there, Language.Forms.Object.fields, has])
  have sum : Language.Forms.Ends exported entered (.call plusKey [.get (.name accountKey) "balance", .name amountKey]) entered (.value (.int (balance + amount))) :=
    Language.Forms.Ends.call (.cons old (.cons given_is .nil)) adds rfl
      (Language.Forms.Ends.prim (values := [.int balance, .int amount]) (.cons (.name (by simp [State.read])) (.cons (.name (by simp [State.read, List.lookup])) .nil))
        (last' := { entered with locals := (function% "+ (int, int) -> int").parameters.zip [.int balance, .int amount] }) (outcome := .value (.int (balance + amount))) (by simp [State.operate, operation]) (by simp)) (by simp [called])
  have put : Language.Forms.Ends exported entered (.put (.name accountKey) "balance" (.call plusKey [.get (.name accountKey) "balance", .name amountKey])) (State.paid entered place fields (balance + amount)) (.value (.int (balance + amount))) :=
    .put (.cons account_is (.cons sum .nil)) (changed_is there) (by simp)
  have new : Language.Forms.Ends exported (State.paid entered place fields (balance + amount)) (.get (.name accountKey) "balance") (State.paid entered place fields (balance + amount)) (.value (.int (balance + amount))) :=
    .get account_is (by simp [entered, State.paid, State.part, inside, Language.Forms.Object.fields, replaced])
  exact runs_of_ends known rfl (.block (.cons put (.cons new .nil))) (by simp [called])

variable {steps : Nat} {functions : Array funcinst} {m : moduleinst} {address : funcaddr} {words : List val} {start stop : config} {result : result}

/-- A finished call of `deposit`'s emitted code gives the new balance, and leaves the store holding the account with it and
    every other object as it was. -/
theorem deposit_in_wasm {heap : Heap functions} {s : store} {before : State} {fields : List (String × Value)} {balance : Int} (amount : Int) (installed : Installed functions m module.entries)
    (serves : heap.Serves m module.places) (at_address : m.FUNCS[depositPlace.place.toNat]? = some address)
    (ready : heap.ready s) (objects : Held heap before.objects s) (there : before.objects[place]? = some (.record "Account" fields)) (has : fields.lookup "balance" = some (.int balance))
    (arguments : StandAll heap s [.record "Account", .int] [.object place, .int amount] words)
    (invoked : Invoke_ s address words.reverse start) (run : Takes steps start stop) (short : steps < 2 ^ 62) (final : stop.2 = result_to_instrs result) :
    Held heap (State.paid before place fields (balance + amount)).objects stop.1.1 ∧ ∃ answer, result = .VALS answer ∧ Stands heap stop.1.1 .int (.int (balance + amount)) answer := by
  have known : (moduleOf exported module.places module.entries).functions depositKey = some depositPlace := by decide +kernel
  have takes : depositPlace.takes = [.record "Account", .int] := by decide +kernel
  have gives : depositPlace.gives = .int := by decide +kernel
  obtain ⟨_, ending, means, answers⟩ := compiled_right (compiles_carries accounts_compile installed serves) known at_address ready objects (takes ▸ arguments) invoked run short final
  obtain ⟨rfl, rfl⟩ := runs_once means (deposit_runs amount there has)
  obtain ⟨held, answers⟩ := answers (by simp)
  cases answers with | value stands => exact ⟨held, _, rfl, gives ▸ stands⟩
rests_on deposit_in_wasm
end Language.Wasm
