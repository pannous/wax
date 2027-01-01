/- `shows "Type"` and `agree "function"`: that the runs of a program's functions give what the kernel's own functions of these names give, stated and proven by its forms. -/
import shown
open Language.Forms Language.Kernel
open Wax (toInt truth)
namespace Language.Defined
set_option maxRecDepth 100000

/-! Each value of the running program is written as the value it is of the kernel's. -/
@[made] theorem int_made (n : Wax.int) : Value.int (toInt n) = value n := rfl
@[made] theorem truth_made (t : Wax.bool) : Value.truth (truth t) = value t := rfl
@[made] theorem yes_made : Value.truth true = value Wax.bool.yes := rfl
@[made] theorem no_made : Value.truth false = value Wax.bool.no := rfl
@[made] theorem text_made (t : String) : Value.text t = value t := rfl
@[held] theorem if_shown {program : Program} {yes no : Form} {t : Wax.bool} {state : State} {post : Post} : doesFirst program [.truth true, .truth false] [yes, no] (value t) state post ↔
    (t = .yes → does program yes state post) ∧ (t = .no → does program no state post) := by cases t <;> simp [doesFirst, value, Pattern.held, State.hold, truth]
attribute [held] chooses_shown
@[held] theorem on_stopped {next : Value → State → Prop} {post : Post} {why : String} {state : State} : Post.onValue next post (.stopped why) state ↔ post (.stopped why) state := .rfl
@[held] theorem on_stuck {next : Value → State → Prop} {post : Post} {why : String} {state : State} : Post.onValue next post (.stuck why) state ↔ post (.stuck why) state := .rfl
@[held] theorem raises_shown (state : State) (t : String) : state.operate "raise_text" [value t] = (state, .raised (value t)) := rfl

open Lean Meta Elab Term Command Tactic
/-- An int written out. -/
simproc [made] literal_made (Value.int _) := fun e => do
  let some n ← Int.fromExpr? e.appArg! | return .continue
  let word := match n with | .ofNat n => mkApp (mkConst ``Wax.int.natural) (mkRawNatLit n) | .negSucc n => mkApp (mkConst ``Wax.int.negative) (mkRawNatLit n)
  let is ← mkAppM ``Shown.value #[word]
  return .done { expr := is, proof? := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e is) }
/-- `shows "Type"`: how the values of an enum of the program are written when it runs. -/
elab "shows " name:str : command => do
  elabCommand (← `(noncomputable instance : Shown (wax $name) := ⟨shown% $name⟩))
  let cases ← liftTermElabM do
    let .const typeName _ ← elabTerm (← `(wax $name)) none | throwError "no type"
    let words ← unsafe Meta.evalExpr (List Forms.Case) (mkApp (mkConst ``List [0]) (mkConst ``Forms.Case)) (mkConst `Language.Forms.exported_cases)
    (← getConstInfoInduct typeName).ctors.mapM fun constructor => do
      let some word := words.find? (fun case => withoutPlaces case.key == constructor.getString! && case.enum == name.getString) | throwError "no case {constructor}"
      return (constructor, word.key, (← getConstInfoCtor constructor).numFields)
  for (constructor, key, count) in cases do
    let fields := (List.range count).toArray.map fun at_ => mkIdent ((`field).appendIndexAfter at_)
    let whole ← `(value (@$(mkCIdent constructor) $fields*))
    let parts ← `([$[value $fields],*])
    elabCommand (← `(@[made] theorem $(mkIdent (`made ++ constructor)) $[($fields)]* : Value.case $(quote key) $parts = $whole := rfl))
    elabCommand (← `(@[held] theorem $(mkIdent (`held ++ constructor)) (word : String) (patterns : List Pattern) $[($fields)]* :
      (Pattern.case word patterns).held $whole = if $(quote key) = word then Pattern.allHeld patterns $parts else none := by exact held_case))

/-- The theorems `agree` has proven: of each function's key. -/
initialize agreed : SimplePersistentEnvExtension (String × Name) (List (String × Name)) ← registerSimplePersistentEnvExtension {
  addEntryFn := fun list entry => entry :: list, addImportedFn := fun all => all.toList.flatMap Array.toList }

/-- The operations on ints and texts, by what the kernel's own gives: each that the export has. -/
def rows : List (String × String × String × String) :=
  let int := fun (name word means : String) => (s!"int.{name}", s!"prim int", s!"{word} int -> int -> int", means)
  let truth := fun (kind name means : String) => (s!"{kind}.{name}", s!"prim {kind}", s!"{name} int -> int -> bool", means)
  [int "add" "add" "sum_is", int "sub" "sub" "subtracted_is", int "mul" "mul" "times_is",
   truth "int" "lt" "below_is", truth "int" "le" "not_above_is", truth "int" "gt" "below_is", truth "int" "ge" "not_above_is", truth "i64" "eq" "equal_is"]
/-- `operations`: the operations of the program on values of the kernel's give what the kernel's own operations give. -/
elab "operations" : command => do
  let has (group name : String) : CommandElabM (Option Ident) := do
    let is := (Name.anonymous.str "Wax").str group |>.str name
    return if (← getEnv).contains is then some (mkCIdent is) else none
  for (name, group, own, means) in rows do
    if let some own ← has group own then
      let means := mkCIdent (`Wax ++ .mkSimple means)
      elabCommand (← `(@[held high] theorem $(mkIdent (`operates ++ .mkSimple name)) (state : Forms.State) (a b : Wax.int) : state.operate $(quote name) [value a, value b] = (state, .value (value ($own a b))) := by
        first | exact congrArg (fun x => (state, Outcome.value (.int x))) ($means a b).symm | exact congrArg (fun x => (state, Outcome.value (.truth x))) ($means a b).symm | exact congrArg (fun x => (state, Outcome.value (.truth x))) ($means b a).symm))
  if let some equal ← has "prim i64" "eq int -> int -> bool" then
    elabCommand (← `(@[held] theorem number_held (n : Int) (a : Wax.int) : (Pattern.number n).held (value a) = tested ($equal a (Wax.ofInt n)) := by
      have := Wax.equal_is a (Wax.ofInt n); rw [Wax.toInt_ofInt] at this; simp only [tested]; rw [show truth ($equal a (Wax.ofInt n)) = _ from this]; simp [Pattern.held, value]))
    if let some differs ← has "prim i64" "ne int -> int -> bool" then
      elabCommand (← `(@[held high] theorem differs_operates (state : Forms.State) (a b : Wax.int) : state.operate "i64.ne" [value a, value b] = (state, .value (value ($differs a b))) := by
        refine congrArg (fun x => (state, Outcome.value (.truth x))) ?_
        show decide (toInt a ≠ toInt b) = truth (Wax.«·negated» (Wax.«·equal_integers» a b))
        have := Wax.equal_is a b; rw [show decide (toInt a ≠ toInt b) = !decide (toInt a = toInt b) by simp, ← this]; cases Wax.«·equal_integers» a b <;> rfl))
    for (name, own, means) in [("int.rem", "rem int -> int -> int", "remainders_is"), ("int.div", "div int -> int -> int", "quotient_is")] do
      if let some own ← has "prim int" own then
        elabCommand (← `(@[held high] theorem $(mkIdent (`operates ++ .mkSimple name)) (state : Forms.State) (a b : Wax.int) :
            state.operate $(quote name) [value a, value b] = (state, stopping ($equal b (.natural 0)) "a division by zero" (value ($own a b))) := by
          have := Wax.equal_is b (.natural 0); simp only [stopping]; rw [show truth ($equal b (.natural 0)) = _ from this]
          show (state, if toInt b = 0 then Outcome.stopped "a division by zero" else .value (.int _)) = _
          by_cases h : toInt b = 0
          · rw [ite_eq_left h, ite_eq_left (by simpa using (show toInt b = toInt (.natural 0) from h))]
          · rw [ite_eq_right h, ite_eq_right (by simpa using (show ¬toInt b = toInt (.natural 0) from h))]; exact congrArg (fun x => (state, Outcome.value (.int x))) ($(mkCIdent (`Wax ++ .mkSimple means)) a b).symm))
  if let some less ← has "prim int" "sub int -> int -> int" then
    elabCommand (← `(@[computed] theorem one_less (n : Nat) : $less (.natural n.succ) (.natural 1) = .natural n := by
      have := Wax.subtracted_is (.natural n.succ) (.natural 1)
      show Wax.«·subtracted» (.natural n.succ) (.natural 1) = _
      rw [← Wax.ofInt_toInt (Wax.«·subtracted» _ _), this, show toInt (.natural n.succ) - toInt (.natural 1) = Int.ofNat n from (by omega : ((n.succ : Nat) : Int) - ((1 : Nat) : Int) = (n : Int))]; rfl))
  if let some equal ← has "prim text" "equal text -> text -> bool" then
    elabCommand (← `(@[held] theorem text_held (t a : String) : (Pattern.text t).held (value a) = tested ($equal a t) := by
      by_cases h : a = t <;> simp [Pattern.held, value, tested, $equal:ident, h, truth]))
    elabCommand (← `(@[held high] theorem text_operates (state : Forms.State) (a b : String) : state.operate "text.equal" [value a, value b] = (state, .value (value ($equal a b))) := by
      refine congrArg (fun x => (state, Outcome.value (.truth x))) ?_
      by_cases h : a = b <;> simp [$equal:ident, h, truth]))
  if let some joined ← has "prim text" "join text -> text -> text" then
    elabCommand (← `(@[held high] theorem text_joins (state : Forms.State) (a b : String) : state.operate "text.join" [value a, value b] = (state, .value (value ($joined a b))) := rfl))
/-- An int of the kernel's written out. -/
simproc [held] literal_int (Wax.ofInt _) := fun e => do
  let some n ← Int.fromExpr? e.appArg! | return .continue
  let word := match n with | .ofNat n => mkApp (mkConst ``Wax.int.natural) (mkRawNatLit n) | .negSucc n => mkApp (mkConst ``Wax.int.negative) (mkRawNatLit n)
  return .done { expr := word, proof? := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e word) }

/-- The part of a goal that waits for the case of a value. -/
def waitsFor (e : Expr) : Option Expr := 
  let waits := fun e : Expr => if e.hasLooseBVars then none
    else if e.isAppOfArity ``Pattern.held 2 && (e.getArg! 1).isAppOf ``Shown.value then some (e.getArg! 1).appArg!
    else if e.isAppOf ``tested || e.isAppOf ``stopping then some (e.getArg! 0) else none
  (e.find? fun e => (waits e).isSome).bind waits

/-- What is known of a call of this key: a hypothesis or a theorem of `agree`. -/
def knownCall (key : String) : TacticM (Option Expr) := do
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      let is ← forallTelescope (← instantiateMVars h.type) fun _ body => return body.isAppOf ``Agrees && body.getArg! 1 == .lit (.strVal key)
      if is then return some h.toExpr
  return (agreed.getState (← getEnv)).lookup key |>.map mkConst

/-- What the forms do, one step after the other, the values they meet taken apart where a pattern waits for it. -/
partial def steps (left : Nat) : TacticM Unit := do
  let left + 1 := left | throwError "too many steps: {← getMainGoal}"
  evalTactic (← `(tactic| (try simp [↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓there, ↓does, ↓doesAll, State.read, State.write, hold_done, hold_next, ↓reduceIte, held_name, held_any, all_held, none_held, replaced, last, called_value, called_given, called_raised, look_here, look_past, -List.append_assoc, held, operates_upto, refuses_upto]); try simp only [made]))
  if (← getUnsolvedGoals).isEmpty then return
  let goal ← getMainGoal
  goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let each (goals : List MVarId) : TacticM Unit := do
    let mut rest := []
    for goal in goals do
      setGoals [goal]; steps left; rest := rest ++ (← getUnsolvedGoals)
    setGoals rest
  if let some of := waitsFor type then
    if of.isFVar then each ((← goal.cases of.fvarId!).toList.map (·.mvarId))
    else
      let (variables, goal) ← goal.generalize #[{ expr := of, hName? := some `is, xName? := some `x }]
      each ((← goal.cases variables[0]!).toList.map (·.mvarId))
  else if type.isAppOf ``Calls then
    let .lit (.strVal key) := type.getArg! 1 | throwError "a call of no known function: {goal}"
    let goals ← if let some known ← knownCall key then
      let is ← instantiateMVars (← inferType known)
      let (values, _, _) ← forallMetaBoundedTelescope is is.getForallBinderNames.length
      goal.apply (← mkAppM ``Agrees.calls #[mkAppN known values])
    else  -- one the kernel has no function of: its body stands for it
      let some function := (← exportedProgram).function key | throwError "no function {key}"
      let body ← mkConstWithFreshMVarLevels ``calls_by_body
      let (values, _, _) ← forallMetaTelescope (← inferType body)
      values[4]!.mvarId!.assign (toExpr function)
      let goals ← goal.apply (mkAppN body values)
      for (at_, is) in [(5, Lean.mkConst ``Bool.true), (6, ← mkAppM ``Option.some #[toExpr function]), (7, mkRawNatLit function.parameters.length)] do
        values[at_]!.mvarId!.assign (← mkEqRefl is)
      goals.filterM fun goal => return !(← goal.isAssigned)
    each goals
  else if type.isAppOf ``And then each (← goal.constructor)
  else if type.isForall then let (_, goal) ← goal.intro1; each [goal]
  else if type.isAppOf ``Post.easy then evalTactic (← `(tactic| repeat first | exact Gave.easy | apply Post.onValue_easy))
  else if let some (_, one, other) := type.eq? then
    if one.isAppOf ``Shown.value && other.isAppOf ``Shown.value then evalTactic (← `(tactic| refine congrArg value ?_))
    evalTactic (← `(tactic| by_definition))
  else throwError "no step for {goal}"
elab "steps" : tactic => steps 200

/-- What `agree` proves of a function at a depth. -/
elab "agreement% " depth:term:max name:str : term => do
  let function ← elabTerm (← `(wax $name)) none
  let depth ← elabTerm depth (mkConst ``Nat)
  let key ← elabTerm (← `(key% $name)) none
  forallTelescope (← inferType function) fun given _ => do
    let values ← given.mapM fun one => mkAppM ``Shown.value #[one]
    mkForallFVars given (mkAppN (mkConst ``Agrees) #[depth, key, ← mkListLit (mkConst ``Value) values.toList, ← mkAppM ``Shown.value #[mkAppN function given]])

/-- `agree "function (types) -> type"`: every call of it that ends gives what the kernel's function gives and changes nothing. -/
elab "agree " name:str : command => do
  let own := mkIdent (`agreed ++ .mkSimple name.getString)
  elabCommand (← `(theorem $own : ∀ depth, agreement% depth $name := by
    intro depth
    induction depth with
    | zero => intros; exact .of_body (function := function% $name) (by rfl) (by rfl) rfl nofun
    | succ depth ih =>
      intros; refine .of_body (function := function% $name) (by rfl) (by rfl) rfl ?_
      intro _ is state; cases is; steps))
  let key ← liftTermElabM (do
    let .lit (.strVal key) ← elabTerm (← `(key% $name)) none | throwError "no key"
    return key)
  let is := (← getCurrNamespace) ++ own.getId
  if (← getEnv).contains is then modifyEnv (agreed.addEntry · (key, is))
end Language.Defined
