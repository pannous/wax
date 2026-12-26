from edit import edits
p="wasm/decoded.lean"
s=open(p).read()
a=s.index("def headed (name"); b=s.index("/-- A function's name as both spell it. -/")
s=s[:a]+'''def headed (name : String) : Option (String × List String × String) := match (name.replace " → " " -> ").splitOn "(" with
  | word :: first :: more =>
    let rest := "(" ++ "(".intercalate (first :: more)
    match parted " -> " rest with
    | [takes] => some (word.trimAscii.toString, inside takes, "ø")
    | takes :: gives => some (word.trimAscii.toString, inside takes, " -> ".intercalate gives)
    | [] => none
  | _ => none
where inside (all : String) : List String := let all := ((all.drop 1).dropEnd 1).toString; if all.isEmpty then [] else parted ", " all
'''+s[b:]
open(p,"w").write(s)
edits(p,
("(.REF _ .ANY)","(.REF _ (.abs .ANY))"),
('''/-- What a module puts into its table. -/''','''/-- The functions a form makes values of, each with the variables it keeps. -/
partial def closedIn : Language.Forms.Form → List (String × List String)
  | .function key names => [(key, names)]
  | .block forms | .call _ forms | .prim _ forms | .case _ forms | .record _ _ forms | .listed forms => forms.flatMap closedIn
  | .choose condition yes no => [condition, yes, no].flatMap closedIn
  | .loop condition body | .count _ condition body => closedIn condition ++ closedIn body
  | .fits subject _ results => (subject :: results).flatMap closedIn
  | .apply function arguments => (function :: arguments).flatMap closedIn
  | .set _ value | .give value | .get value _ | .share _ value => closedIn value
  | .put subject _ value => closedIn subject ++ closedIn value
  | _ => []
/-- What a function's name says of it as a value: its kind and the types of what it keeps, `λ (fn λ<int>, text) -> bool` a `(text) -> bool` that keeps an int. -/
def closureNamed (key : String) : Option (String × List String) := do
  let (_, takes, gives) ← headed (withoutPlaces key)
  let (own, kept) := match takes with
    | first :: rest => match first.dropPrefix? "fn " with
      | some type => (rest, match type.toString.splitOn "<" with | _ :: kept@(_ :: _) => parted ", " (("<".intercalate kept).dropEnd 1).toString | _ => [])
      | none => (takes, [])
    | [] => ([], [])
  return (s!"({", ".intercalate own}) -> {gives}", kept)
/-- What a module puts into its table. -/'''),
('''  let entries := accepted program places (all ++ helpers)
''','''  /- the functions used as values: what stands in the table for one says in its name for which; of several of one name the first that is right -/
  let tabled := tabledOf m
  let body (x : funcidx) : Option func := m.funcs[x.toNat - taken]?
  let adapters := tabled.zipIdx.filterMap fun (x, slot) => do return (withoutPlaces (← (functionNames bytes).lookup x.toNat), slot, x, ← body x)
  let used := (program.functions.flatMap fun f => closedIn f.body).eraseDups
  let known (key : String) (names : List String) : List ((String × Closure) × (String × Kind) × List Entry) := ((do
    let (kind, held) ← closureNamed key
    let (_, takes, gives) ← headed kind
    let takes ← takes.mapM named
    let gives ← named gives
    let held ← held.mapM named
    if held.length ≠ names.length then none
    return (adapters.filter (·.1 = s!"adapter {withoutPlaces key} {kind}")).filterMap fun (_, slot, x, f) => do
      let inner := f.body.findSome? fun | .REF_CAST ⟨.REF _ (.typeuse (._IDX inner)), _⟩ => some inner | _ => none
      let handed : Entry := (handing, ⟨x, .function kind :: takes, gives⟩, f)
      let more ← if inner.isNone then some [] else do
        let own ← f.body.findSome? fun | .CALL own => some own | _ => none
        return [(key, ⟨own, .function kind :: takes, gives⟩, ← body own)]
      return ((key, ⟨kind, slot, names.zip held, inner⟩), (kind, ⟨takes, gives, f.typeidx_⟩), handed :: more)) : Option _).getD []
  let candidates := used.map fun (key, names) => known key names
  let first := candidates.filterMap List.head?
  let closed (chosen : List ((String × Closure) × (String × Kind) × List Entry)) : Places × List Entry :=
    ({ places with closures := chosen.map (·.1), kinds := (chosen.map (·.2.1)).eraseDups }, all ++ helpers ++ (chosen.flatMap (·.2.2)).eraseDups)
  let chosen := candidates.filterMap fun several => match several with
    | [] | [_] => several.head?
    | _ => several.find? fun one => let (places, entries) := closed (one :: first.filter (·.1.1 ≠ one.1.1)); one.1.2.right program places entries one.1.1
  let (places, entries) := (fun (places, entries) => accepted program places entries) (closed chosen)
'''),
("([], ((rootOf" if False else "boundsOf program, [], ((rootOf (typesOf m)).map (·.1)).getD 0⟩","boundsOf program, [], [], closingOf m, baseOfTable m, tabledOf m, [], ((rootOf (typesOf m)).map (·.1)).getD 0⟩"),
("toExpr places.kept, toExpr places.root]","toExpr places.kept, toExpr places.closures, toExpr places.closing, toExpr places.base, toExpr places.table, toExpr places.kinds, toExpr places.root]"),
("Language.Wasm.Literal Language.Wasm.Listing","Language.Wasm.Literal Language.Wasm.Listing Language.Wasm.Closure Language.Wasm.Kind"),
('''  logInfo m!"compiled right: ''','''  let all := all ++ (chosen.flatMap (·.2.2)).filter fun (key, _) => key ≠ handing ∧ (all.lookup key).isNone
  logInfo m!"compiled right: '''),
)
