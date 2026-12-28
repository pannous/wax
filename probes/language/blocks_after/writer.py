p='/Volumes/Worktrees/language-proof/probes/language/blocks_next/knot/derived.lean'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("instance : BEq Ty := inferInstanceAs (BEq Ty)\n","")
r("import infer\n","import found\nimport infer\n")
r('''def among (name : String) (names : List String) : MetaM Expr := do decided (← mkAppM ``Membership.mem #[toExpr names, toExpr name])
''','''def among (name : String) (names : List String) : MetaM Expr := do
  let some place := names.idxOf? name | throwError "{name} is not among {names}"
  standsAt textIs (names.map toExpr) place
''')
# all of already typed
r('''mutual
/-- A form's proof for the kind wanted. -/''','''/-- Forms already typed, each brought to its type. -/
def allOf (made : List (Expr × Kind × Expr)) (types : List Ty) : W (Expr × Expr) := do match made, types with
  | [], [] => return (listIs formIs [], ← rule ``AllTypes.nil #[])
  | (form, found, proof) :: made, of :: types =>
    let proof ← into form found proof (.plain of)
    let (all, more) ← allOf made types
    return (mkApp3 (mkConst ``List.cons [levelZero]) formIs form all, ← rule ``AllTypes.cons #[form, all, toExpr of, toExpr types, proof, more])
  | _, _ => throwError "{made.length} forms for {types.length} types"
def sameAs (of : Ty) : MetaM Expr := withLocalDeclD `type tyIs fun type => do mkLambdaFVars #[type] (← mkEq type (toExpr of))
def listOf (all proof : Expr) (of : Ty) (count : Nat) : W (Expr × Expr) := do
  let same ← (List.range count).foldrM (init := (([] : List Ty), mkApp2 (mkConst ``all_none) tyIs (← sameAs of))) fun _ (rest, proof) => do
    return (of :: rest, mkAppN (mkConst ``all_one) #[tyIs, ← sameAs of, toExpr of, toExpr rest, ← mkEqRefl (toExpr of), proof])
  return (mkApp (mkConst ``Form.listed) all, ← rule ``Types.listed #[all, toExpr of, toExpr same.1, proof, same.2])
/-- The arms of a match, their results already typed. -/
def armsOf (of : Ty) (want : Kind) : List Pattern → List (Expr × Expr) → W (Expr × Expr × Expr)
  | [], [] => return (listIs patternIs [], listIs formIs [], ← rule ``Arms.nil #[toExpr of, toExpr want])
  | pattern :: patterns, (result, proof) :: results => do
    let asked ← asks pattern of
    let (all, given, more) ← armsOf of want patterns results
    return (mkApp3 (mkConst ``List.cons [levelZero]) patternIs asked.pattern all, mkApp3 (mkConst ``List.cons [levelZero]) formIs result given,
      ← rule ``Arms.cons #[toExpr of, asked.pattern, all, result, given, asked.holds, toExpr want, asked.proof, asked.inside, proof, more])
  | _, _ => throwError "as many patterns as results"
/-- A match on a typed subject. -/
def matched (subject : Expr × Kind × Expr) (patterns : List Pattern) (results : List (Expr × Expr)) (want : Kind) : W (Expr × Expr) := do
  let (is, .plain of, proof) := subject | throwError "a list being filled fits no pattern"
  let (all, given, arms) ← armsOf of want patterns results
  return (mkApp3 (mkConst ``Form.fits) is all given, ← rule ``Types.fits #[is, toExpr of, all, given, toExpr want, proof, arms, ← covers patterns of want])
mutual
/-- A form's proof for the kind wanted. -/''')
a=s.index("    let types := items.map fun _ => of\n"); b=s.index("  | .choose condition yes no, _ =>\n")
s=s[:a]+'''    let (all, proof) ← checkAll items (items.map fun _ => of)
    listOf all proof of items.length
'''+s[b:]
a=s.index("    let (is, of, proof) ← synth subject\n    let .plain of"); b=s.index("  | .give inner, .plain of =>\n")
s=s[:a]+"    matched (← synth subject) patterns (← results.mapM (check · want)) want\n"+s[b:]
r("where sameAs (of : Ty) : MetaM Expr := withLocalDeclD `type tyIs fun type => do mkLambdaFVars #[type] (← mkEq type (toExpr of))\n","")
a=s.index("    let some last := forms.getLast?"); b=s.index("  | .set key inner =>\n")
s=s[:a]+'''    let some last := forms.getLast? | throwError "none"
    let last ← synth last
    let of := Infer.plain last.2.1
    let before ← forms.dropLast.mapM fun form => do let (is, proof) ← check form (.plain .any); return (is, Kind.plain .any, proof)
    let types := forms.dropLast.map (fun _ => Ty.any) ++ [of]
    let (all, proof) ← allOf (before ++ [last]) types
    return (mkApp (mkConst ``Form.block) all, .plain of, ← rule ``Types.block #[all, toExpr types, proof])
'''+s[b:]
a=s.index("  | .choose _ yes no =>\n"); b=s.index("  | .loop condition body =>\n")
s=s[:a]+'''  | .choose condition yes no =>
    let (c, hc) ← check condition (.plain .truth)
    let (a, one, ha) ← synth yes
    let (b, two, hb) ← synth no
    let of := (Infer.join (Infer.plain one) (Infer.plain two)).getD .any
    return (mkApp3 (mkConst ``Form.choose) c a b, .plain of, ← rule ``Types.choose #[c, a, b, toExpr (Kind.plain of), hc, ← into a one ha (.plain of), ← into b two hb (.plain of)])
  | .fits subject patterns results =>
    let results ← results.mapM synth
    let subject ← synth subject
    let of := results.foldl (fun of result => (Infer.join of (Infer.plain result.2.1)).getD .any) Ty.never
    let ended (of : Ty) : W (Expr × Kind × Expr) := do
      let (is, proof) ← matched subject patterns (← results.mapM fun (is, found, proof) => return (is, ← into is found proof (.plain of))) (.plain of)
      return (is, .plain of, proof)
    ended of <|> ended ((Infer.join (.optional .never) of).getD .any)
'''+s[b:]
a=s.index("    let types ← if ints.contains name"); b=s.index("  | .case word parts =>\n    let some (name, types) := Infer.cases.lookup (withoutPlaces word) | throwError \"no case {word}\"\n    let (all, proof) ← checkAll")
s=s[:a]+'''    let made ← arguments.mapM synth
    let types := if ints.contains name || tests.contains name then arguments.map fun _ => Ty.int else made.map (Infer.plain ·.2.1)
    let some gives := Infer.primOf name types | throwError "{name} of {types.map Infer.Ty.show}"
    let (all, proof) ← allOf made types
    return (mkApp2 (mkConst ``Form.prim) (toExpr name) all, gives, ← rule ``Types.prim #[toExpr name, toExpr types, toExpr gives, all, ← primSaid name types, proof])
'''+s[b:]
a=s.index("  | .listed items =>\n    let mut of"); b=s.index("  | .function key captured =>\n")
s=s[:a]+'''  | .listed items =>
    let made ← items.mapM synth
    let of := made.foldl (fun of item => (Infer.join of (Infer.plain item.2.1)).getD .any) Ty.never
    let (all, proof) ← allOf made (items.map fun _ => of)
    let (is, proof) ← listOf all proof of items.length
    return (is, .filling of, proof)
'''+s[b:]
r("end Language.Derived\n",'''
/-! ### All of them -/

/-- The proof of a door that this claim is of. -/
def doorSaid (claim : Expr) (doors : List Name) : MetaM Expr := do
  for name in doors do
    let door ← mkConstWithFreshMVarLevels name
    let (given, _, is) ← forallMetaTelescope (← inferType door)
    if ← withReducible (isDefEq is claim) then
      let proof ← instantiateMVars (mkAppN door given)
      if proof.hasExprMVar then throwError "{name} asks for more"
      return proof
  throwError "no door is proven for{indentExpr claim}"
/-- What is found of the functions typed, and the doors they call. -/
structure Table where
  typed : List Infer.Found
  doors : List String
  kept : List (String × Ty)
def table : MetaM Table := do
  let typed := Infer.found.filter (·.errors.isEmpty)
  let forms := typed.filterMap fun one => exported.function one.key
  return ⟨typed, (forms.flatMap (callees ·.body)).eraseDups.filter fun key => Infer.isDoor key, ((forms.flatMap (keeps ·.body)).eraseDups).map fun key => (key, (Infer.signature key).2)⟩
where keeps : Form → List String := fun form => keptIn form
def signatureIs (key : String) (held : List (String × Ty)) : Signature := let (given, gives) := signatureOf key; ⟨held, given, gives⟩
def Table.rows (table : Table) : List (String × Signature) := table.typed.map (fun one => (one.key, signatureIs one.key one.held)) ++ table.doors.map fun key => (key, signatureIs key [])
def rowName (place : Nat) : Name := (`Language.Kernel.Signed).str s!"row{place}"
def signedType : Expr := mkConst `Language.Kernel.Signed
/-- The functions typed by the rules and the doors they call, each with what it takes and gives; and the constants they keep. -/
elab "signed_functions" : command => Elab.Command.liftTermElabM do
  let table ← table
  let type ← mkArrow textIs (← mkArrow (mkConst ``Signature) (mkSort levelZero))
  let rows := table.rows.zipIdx.map fun ((key, signature), place) => { name := rowName place, type := mkApp2 signedType (toExpr key) (toExpr signature) : Constructor }
  addDecl (.inductDecl [] 0 [{ name := `Language.Kernel.Signed, type, ctors := rows }] false)
  let keptType := mkApp (mkConst ``List [levelZero]) heldIs
  addDecl (.defnDecl { name := `Language.Kernel.kept, levelParams := [], type := keptType, value := listIs heldIs (table.kept.map heldPair), hints := .abbrev, safety := .safe })
  logInfo m!"{table.typed.length} functions typed, {table.doors.length} doors, {table.kept.length} constants kept"
/-- Each function's entry, over this ground, by the rules or by its door. -/
elab "typed_functions" ground:ident " doors " doors:ident* : command => Elab.Command.liftTermElabM do
  let table ← table
  let rows := table.rows
  let ground := mkConst (← realizeGlobalConstNoOverload ground)
  let doors ← doors.toList.mapM fun door => realizeGlobalConstNoOverload door
  let world := mkConst ``Kernel.Standing
  let keptIs := mkConst `Language.Kernel.kept
  let lexicon := mkApp2 (mkConst ``Kernel.lexicon) signedType keptIs
  let entry (key : String) (signature : Signature) := mkAppN (mkConst ``Entry) #[world, lexicon, ground, mkConst ``exported, toExpr key, toExpr signature]
  let signed (key : String) : MetaM Expr := do
    let some place := rows.findIdx? (·.1 == key) | throwError "{key} is not among the typed"
    return mkConst (rowName place)
  let mut failed := 0
  for ((key, signature), place) in rows.zipIdx do
    let name := (rowName place).str "is"
    let type := entry key signature
    try
      let proof ← match table.typed[place]? with
        | some one =>
          let (function, found) ← foundIn key
          let variables := one.vars
          let variablesIs := listIs variableIs (variables.map kindPair)
          let given : In := ⟨lexicon, mkConst ``exported, variables, variablesIs, signature.gives, signed, table.kept, keptIs⟩
          let body ← (bodied function.body).run given
          let asked := signature.held ++ function.parameters.zip signature.given
          let inside ← (do asked.foldrM (init := (listIs heldIs [], mkApp2 (mkConst ``all_none) heldIs (← claimed))) fun one (rest, proof) => do
            return (mkApp3 (mkConst ``List.cons [levelZero]) heldIs (heldPair one) rest, mkAppN (mkConst ``all_one) #[heldIs, ← claimed, heldPair one, rest, ← variable one.1 (.plain one.2), proof]) : W (Expr × Expr)).run given
          pure (mkAppN (mkConst ``entry_typed) #[world, lexicon, ground, mkConst ``exported, toExpr key, toExpr signature, toExpr function, variablesIs, found, ← mkEqRefl (toExpr signature.given.length), ← decided (← mkAppM ``List.Nodup #[toExpr (variables.map (·.1))]), inside.2, body])
        | none =>
          let claim := mkAppN (mkConst ``Kernel.Door) #[signedType, keptIs, ground, toExpr key, toExpr signature.given, toExpr signature.gives]
          pure (mkAppN (mkConst ``entry_door) #[world, lexicon, ground, mkConst ``exported, toExpr key, toExpr signature.given, toExpr signature.gives, ← doorSaid claim doors])
      addDecl (.thmDecl { name, levelParams := [], type, value := proof })
    catch problem =>
      failed := failed + 1
      logError m!"{withoutPlaces key}: {problem.toMessageData}"
  if failed == 0 then
    let motive ← withLocalDeclD `key textIs fun key => withLocalDeclD `signature (mkConst ``Signature) fun signature => withLocalDeclD `is (mkApp2 signedType key signature) fun is => mkLambdaFVars #[key, signature, is] (mkAppN (mkConst ``Entry) #[world, lexicon, ground, mkConst ``exported, key, signature])
    let type ← withLocalDeclD `key textIs fun key => withLocalDeclD `signature (mkConst ``Signature) fun signature => withLocalDeclD `is (mkApp2 signedType key signature) fun is => mkForallFVars #[key, signature, is] (mkAppN (mkConst ``Entry) #[world, lexicon, ground, mkConst ``exported, key, signature])
    let value := mkAppN (mkConst `Language.Kernel.Signed.rec) (#[motive] ++ (rows.zipIdx.map fun (_, place) => mkConst ((rowName place).str "is")).toArray)
    let value ← withLocalDeclD `key textIs fun key => withLocalDeclD `signature (mkConst ``Signature) fun signature => withLocalDeclD `is (mkApp2 signedType key signature) fun is => mkLambdaFVars #[key, signature, is] (mkAppN value #[key, signature, is])
    addDecl (.thmDecl { name := `Language.Kernel.signed_typed, levelParams := [], type, value })
  logInfo m!"{rows.length - failed} of {rows.length} entries proven"
end Language.Derived
''')
r("where keeps : Form → List String := fun form => keptIn form\n","")
r("(keeps ·.body)","(keptIn ·.body)")
r("/-- The proof of a door that this claim is of. -/",'''/-- The constants a form keeps. -/
partial def keptIn : Form → List String
  | .kept key a => key :: keptIn a
  | .block xs | .prim _ xs | .case _ xs | .record _ _ xs | .listed xs | .call _ xs => xs.flatMap keptIn
  | .set _ a | .give a | .get a _ | .share _ a => keptIn a
  | .choose a b c => keptIn a ++ keptIn b ++ keptIn c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => keptIn a ++ keptIn b
  | .fits a _ xs | .apply a xs => keptIn a ++ xs.flatMap keptIn
  | _ => []
/-- The proof of a door that this claim is of. -/''')
r("namespace Language.Derived\nopen Lean Meta","namespace Language.Derived\nopen Lean hiding Kernel\nopen Lean.Meta") if False else None
s=s.replace("import grounds_read\n","import doors\n")
open(p,"w").write(s)
q='/Volumes/Worktrees/language-proof/probes/language/blocks_next/knot/infer.lean'
t=open(q).read()
a="| .count k l b => fit l .int; hold k (.plain .int);"
assert t.count(a)==1
t=t.replace(a,"| .count k l b => fit l .int; hold k (.plain .int); hold (limitOf k) (.plain .int);")
open(q,"w").write(t)
