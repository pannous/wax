import re
p='wasm/decoded.lean'; t=open(p).read()
m=re.search(r"    defined \(name\.getId \+\+ `places\) \(mkConst ``Places\) \((mkAppN .*)\)\n",t)
print(m[1][:1200])
expr=m[1]
t=t.replace(m[0],'''    let write (part : Name) (places : Places) := defined (part ++ `places) (mkConst ``Places) (%s)
    write name.getId places
    /- the two halves of a module that keeps big ints: the runtime, which is what its slow words call, with the variables and constants that code reads, and the program -/
    let slows := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder].map places.slow
    if slows.all fun x => entries.any fun (_, signature, _) => signature.place = x then
      let runs := reached (fun x => m.funcs[x.toNat - taken]?) [] slows
      let reads := (runs.filterMap fun x => m.funcs[x.toNat - taken]?).flatMap fun f => gathered (fun | .GLOBAL_GET x => some x | _ => none) f.body
      let half (part : Name) (runtime : Bool) := do
        let (places, entries) := accepted program { places with
          kept := places.kept.filter fun one => reads.contains one.held == runtime
          shared := places.shared.filter fun (_, one) => reads.contains one.held == runtime } entries
        write (name.getId ++ part) places
        let there := entries.map fun (_, signature, _) => signature.place
        defined (name.getId ++ part ++ `entries) (toTypeExpr (List Entry)) (mkApp2 (mkConst ``standing) (toExpr there) (mkConst (name.getId ++ `entries)))
      half `runtime true
      half `program false
''' % expr)
t=t.replace('''/-- The first of this in some code or in the code inside it. -/''','''/-- What is found in some code and in the code inside it. -/
partial def gathered (found : instr → Option α) (code : List instr) : List α := code.flatMap fun i => (found i).toList ++ match i with
  | .IF _ one other => gathered found one ++ gathered found other
  | .BLOCK _ inside | .LOOP _ inside => gathered found inside
  | _ => []
/-- The functions that run where these are called, by name. -/
partial def reached (body : funcidx → Option func) (there : List funcidx) : List funcidx → List funcidx
  | [] => there
  | x :: rest => if there.contains x then reached body there rest else
    reached body (x :: there) (((body x).map fun f => gathered (fun | .CALL x | .RETURN_CALL x => some x | _ => none) f.body).getD [] ++ rest)
/-- The entries at these places. -/
def standing (places : List funcidx) (entries : List Entry) : List Entry := entries.filter fun (_, signature, _) => places.contains signature.place

/-- The first of this in some code or in the code inside it. -/''',1)
open(p,'w').write(t)
p='wasm/split.lean'; t=open(p).read()
i=t.index('def runtimeKeys')
t=t[:i]+'''theorem runtime_compiles : compiles exported module.runtime.places module.runtime.entries = true := by decide +kernel
theorem program_compiles : compiles exported module.program.places module.program.entries = true := by decide +kernel
see [module.entries.length, module.runtime.entries.length, module.program.entries.length, module.places.closures.length, module.runtime.places.closures.length, module.program.places.closures.length]
see module.runtime.places.kept.map (·.held)
see module.program.places.kept.map (·.held)
see module.runtime.places.shared.map (·.1)
see module.program.places.shared.map (·.1)
see (module.entries.filter fun e => !(module.program.entries.map (·.1)).contains e.1).map (·.1)
see [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder].map fun row => ((Layout.carried row).bind (module.runtime.entries.lookup ·)).isSome
see [key% "level_same (Level, Level) -> bool", key% "placed_all (Term, int, list<Term>) -> Term", key% "bound_from (Term, int, int, bool) -> Term", key% "same (Term, Term) -> bool"].map fun key => (module.program.entries.lookup key).isSome
end Language.Wasm
'''
open(p,'w').write(t)
