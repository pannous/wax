t=open('wasm/split.lean').read()
i=t.index('#eval module.places.shared'); 
body='''open Lean Meta in
/-- What the kernel makes of a list, item by item. -/
partial def seen (e : Expr) : MetaM (List String) := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  match e.getAppFnArgs with
  | (``List.cons, #[_, item, rest]) => do
    let item ← ofExceptKernelException (Kernel.whnf (← getEnv) {} item)
    return s!"{← ppExpr item}" :: (← seen rest)
  | _ => return []
open Lean Meta Elab Command Term in
elab "see " t:term : command => liftTermElabM do
  let e ← instantiateMVars (← elabTermAndSynthesize t none)
  logInfo m!"{" ".intercalate (← seen e)}"
def runtimeKeys : List String := ["ONE", "SMALL_SIZE", "ZERO", "kept_bigs", "kept_places"]
abbrev inner : Places := { module.places with shared := module.places.shared.filter fun e => runtimeKeys.contains e.1, kept := [], raise := none, equal := none, refusal := none, texts := [], literals := [], built := [], closures := [] }
abbrev outer : Places := { module.places with shared := module.places.shared.filter fun e => !runtimeKeys.contains e.1 }
see module.places.shared.map (·.1)
see [module.places.kept.length, module.entries.length, module.places.texts.length, module.places.literals.length, module.places.built.length, module.places.closures.length]
see [module.places.raise.isSome, module.places.equal.isSome, module.places.refusal.isSome]
see module.entries.map (·.1)
see module.entries.map (Entry.right exported outer module.entries)
see module.entries.map (Entry.right exported inner module.entries)
end Language.Wasm
'''
open('wasm/split.lean','w').write(t[:i]+body)
