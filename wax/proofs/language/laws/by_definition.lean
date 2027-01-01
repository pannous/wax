/- An equation of two terms that compute to one, once what they wait for is taken apart: a variable by its cases, a truth by what is known of it. -/
import Lean
import marks
namespace Language.Defined
open Lean Meta Elab Tactic

/-- Whether a term is a case of its type given its fields. -/
def isMade (e : Expr) : MetaM Bool := return e.getAppFn.constName?.any ((← getEnv).isConstructor ·) || e.isRawNatLit || e.isStringLit

/-- The term, and what it is once the names at its head are opened one after the other. -/
partial def openings (term : Expr) : MetaM (List Expr) := do
  match ← unfoldDefinition? term with
  | some opened => return term :: (← openings opened.headBeta)
  | none => return [term]
/-- What is known to be a case: a hypothesis `term = case`, or a law `computed`. -/
def known (term : Expr) : MetaM (Option Expr) := do
  let forms ← openings term
  let fits (left : Expr) : MetaM Bool := forms.anyM fun form => return form.getAppFn.constName? == left.getAppFn.constName? && (← withReducible (isDefEq left form))
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      if let some (_, left, right) := (← instantiateMVars h.type).eq? then
        if (← isMade right) && (← withNewMCtxDepth (fits left)) then return some h.toExpr
  for law in ← labelled `computed do
    let is ← mkConstWithFreshMVarLevels law
    let (values, _, type) ← forallMetaTelescope (← inferType is)
    let some (_, left, _) := type.eq? | continue
    if ← fits left then return some (← instantiateMVars (mkAppN is values))
  return none
/-- The term computed until it waits for another, and what it waits for. -/
partial def waiting (e : Expr) : MetaM (Expr × Option Expr) := do
  let e ← whnf e
  if let .proj type at_ of := e then
    let (of', wanted) ← waiting of
    return (.proj type at_ of', wanted)
  let some name := e.getAppFn.constName? | return (e, if e.isFVar then some e else none)
  let some (.recInfo facts) := (← getEnv).find? name | return (e, if (← isMade e) || e.isSort || e.isForall then none else some e)
  let arguments := e.getAppArgs
  let at_ := facts.getMajorIdx
  if h : at_ < arguments.size then
    let (major, wanted) ← if (← known arguments[at_]).isSome then pure (arguments[at_], some arguments[at_]) else waiting arguments[at_]
    return (mkAppN e.getAppFn (arguments.set at_ major), wanted.orElse fun _ => some major)
  return (e, none)

/-- Two terms computed as far as they are one, down to the first parts that are not, and what these wait for. -/
partial def apart (one other : Expr) : MetaM (Expr × Expr × Option Expr) := do
  if ← withNewMCtxDepth (isDefEq one other) then return (one, other, none)
  let (one, first) ← waiting one
  let (other, second) ← waiting other
  if (← isMade one) && (← isMade other) && one.getAppFn == other.getAppFn && one.getAppNumArgs == other.getAppNumArgs then
    let mut ones := one.getAppArgs
    let mut others := other.getAppArgs
    for at_ in [0:ones.size] do
      let (a, b, wanted) ← apart ones[at_]! others[at_]!
      ones := ones.set! at_ a; others := others.set! at_ b
      if wanted.isSome then return (mkAppN one.getAppFn ones, mkAppN other.getAppFn others, wanted)
    return (mkAppN one.getAppFn ones, mkAppN other.getAppFn others, none)
  return (one, other, second.orElse fun _ => first)

/-- A hypothesis that says two cases are one. -/
def refuted (goal : MVarId) : MetaM Bool := goal.withContext do
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      if let some (type, left, right) := (← instantiateMVars h.type).eq? then
        if ← isMade right then
          let left ← whnf left
          if (← isMade left) && left.getAppFn != right.getAppFn && left.getAppFn.isConst then
            let is ← mkEq left right
            let both ← mkExpectedTypeHint h.toExpr is
            let _ := type
            goal.assign (← mkNoConfusion (← goal.getType) both)
            return true
  return false

/-- A part of a goal that is known as it stands, and what it is. -/
def knownWithin (type : Expr) : MetaM (Option (Expr × Expr)) := do
  let found ← IO.mkRef none
  discard <| Meta.transform type (skipConstInApp := true) (pre := fun e => do
    if (← found.get).isSome then return .done e
    if e.isApp && !e.hasLooseBVars && e.getAppFn.isConst && !(← isMade e) then
      if let some is ← known e then found.set (some (e, is)); return .done e
    return .continue)
  found.get
/-- The goal with what a term is known to be in its place. -/
def put (goal : MVarId) (term is : Expr) : MetaM MVarId := goal.withContext do
  let some (_, _, to) := (← inferType is).eq? | throwError "no equation {is}"
  let type ← instantiateMVars (← goal.getType)
  let within ← kabstract type term
  unless within.hasLooseBVars do throwError "{term} is not found in {goal}"
  let within := Expr.lam `x (← inferType term) within .default
  let next ← mkFreshExprSyntheticOpaqueMVar (within.beta #[to])
  goal.assign (← mkEqMPR (← mkCongrArg within (← mkExpectedTypeHint is (← mkEq term to))) next)
  return next.mvarId!

partial def closed (goal : MVarId) (left : Nat) : MetaM Unit := goal.withContext do
  if ← refuted goal then return
  let type ← instantiateMVars (← goal.getType)
  let some (_, one, other) := type.eq? | throwError "no equation: {goal}"
  if let some (term, is) ← knownWithin type then return ← closed (← put goal term is) left
  let (one', other', wanted) ← apart one other
  let some wanted := wanted | goal.assign (← mkEqRefl one)
  match left with
  | 0 => throwError "waits still for {wanted}: {goal}"
  | left + 1 =>
  -- the terms stay as they are said while a variable is taken apart: what is computed too far fits no law
  let changed ← if wanted.isFVar then pure goal else goal.change (← mkEq one' other')
  if let some is ← known wanted then
    closed (← put changed wanted is) left
  else
    let (variable_, changed) ← if wanted.isFVar then pure (wanted.fvarId!, changed) else do
      let (variables, changed) ← changed.generalize #[{ expr := wanted, hName? := some `is, xName? := some `x }]
      pure (variables[0]!, changed)
    for case in ← changed.cases variable_ do closed case.mvarId left

/-- Closes an equation by the definitions of both sides, at most so many things taken apart one within the other. -/
elab "by_definition" : tactic => do let goal ← getMainGoal; closed goal 12; replaceMainGoal []
end Language.Defined
