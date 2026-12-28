import tells
import typing
import found
import infer
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
abbrev tTerm : Ty := .atom "Term"
abbrev tInts : Ty := .record "Integers" [("type", tTerm), ("natural", tTerm), ("negative", tTerm), ("sum", tTerm), ("minus", tTerm), ("not_above", tTerm)]
/-- What a part of an atom is. -/
inductive PartOf : String → String → Ty → Prop
  | shape : PartOf "Term" "shape" (.atom "Shape")
  | loose : PartOf "Term" "loose" .int
  | hash : PartOf "Term" "hash" .int
  | free : PartOf "Term" "holds_free" .truth
  | open_ : PartOf "Term" "holds_parameter" .truth
  | binder : PartOf "Local" "binder" .text
  | domain : PartOf "Local" "domain" tTerm
  | variable_ : PartOf "Local" "variable" tTerm
  | literals : PartOf "Environment" "literals" (.optional (.atom "Literals"))
  | numbers : PartOf "Environment" "numbers" (.optional (.atom "Numbers"))
  | integers : PartOf "Environment" "integers" (.optional tInts)
  | given : PartOf "Environment" "given" (.function [.text, tTerm] .truth)
  | core : PartOf "Environment" "core" (.atom "map")
  | environment : PartOf "Checker" "environment" (.atom "Environment")
  | levels : PartOf "Checker" "levels" (.list .text)
  | literal {field : String} : field ∈ ["number", "text", "truth", "yes_case", "no_case"] → PartOf "Literals" field tTerm
  | number {field : String} : field ∈ ["number", "zero", "successor", "truth", "yes_case", "no_case", "equality"] → PartOf "Numbers" field tTerm
/-- What the cases a function makes hold. -/
inductive BuildsOf : String → List Ty → String → Prop
  | parameter : BuildsOf (case% "Parameter") [.text] "Level"
  | zero : BuildsOf (case% "Zero") [] "Level"
  | successor : BuildsOf (case% "Successor") [.atom "Level"] "Level"
  | defined : BuildsOf (case% "Defined") [tTerm] "DeclarationKind"
  | theorem_ : BuildsOf (case% "Theorem") [tTerm] "DeclarationKind"
  | shortcut (shortcut : Shortcut) : BuildsOf shortcut.named [] "Shortcut"
/-- What the cases a pattern asks for hold. -/
inductive SplitsOf : String → String → List Ty → Prop
  | constant : SplitsOf "Shape" (case% "Constant") [.text, .list (.atom "Level"), .int]
  | pi : SplitsOf "Shape" (case% "Pi") [.text, tTerm, tTerm]
  | lambda : SplitsOf "Shape" (case% "Lambda") [.text, tTerm, tTerm]
  | letIn : SplitsOf "Shape" (case% "LetIn") [.text, tTerm, tTerm, tTerm]
  | apply : SplitsOf "Shape" (case% "Apply") [tTerm, tTerm]
  | free : SplitsOf "Shape" (case% "Free") [.int]
  | projection : SplitsOf "Shape" (case% "Projection") [.atom "Owner", .int, tTerm]
  | shortcut (shortcut : Shortcut) : SplitsOf "Shortcut" shortcut.named []
/-- All cases of the shortcuts. -/
inductive WordsOf : String → List String → Prop
  | shortcuts : WordsOf "Shortcut" ([.add, .subtract, .multiply, .power, .equal, .atMost, .divide, .remainder, .difference].map Shortcut.named)
/-- The words of the types, where these functions are typed and these constants kept. -/
def lexicon (signed : String → Signature → Prop) (kept : List (String × Ty)) : Lexicon := ⟨signed, kept, PartOf, BuildsOf, SplitsOf, WordsOf⟩


inductive Setting | one
def Door {signed : String → Signature → Prop} {kept : List (String × Ty)} (G : Ground (lexicon signed kept) Setting) (key : String) (given : List Ty) (gives : Typing.Kind) : Prop :=
  ∃ function, exported.function key = some function ∧ function.parameters.length = given.length ∧ ∀ depth, Typing.Answers G exported depth function ⟨[], given, gives⟩
axiom trial_door {signed : String → Signature → Prop} {kept : List (String × Ty)} (G : Ground (lexicon signed kept) Setting) (key : String) (given : List Ty) (gives : Typing.Kind) : Door G key given gives
end Language.Kernel
/- Lean writes the typings: what infer.lean finds of a function becomes a proof by the rules, which Lean's kernel checks. -/
namespace Language.Derived
open Lean Meta Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000

deriving instance ToExpr for Ty
deriving instance ToExpr for Kind
deriving instance ToExpr for Signature

/-! ### Steps the proofs take -/

theorem all_none {α : Type} {holds : α → Prop} : ∀ one ∈ ([] : List α), holds one := by simp
theorem all_one {α : Type} {holds : α → Prop} {first : α} {rest : List α} (h : holds first) (more : ∀ one ∈ rest, holds one) : ∀ one ∈ first :: rest, holds one := by simpa using ⟨h, more⟩
theorem all_both {α : Type} {holds : α → Prop} {first rest : List α} (h : ∀ one ∈ first, holds one) (more : ∀ one ∈ rest, holds one) : ∀ one ∈ first ++ rest, holds one := by
  intro one among; exact (List.mem_append.mp among).elim (h one) (more one)
theorem here {α : Type} {one : α} {rest : List α} : one ∈ one :: rest := .head _
theorem further {α : Type} {one first : α} {rest : List α} (h : one ∈ rest) : one ∈ first :: rest := .tail _ h
/-- A case without parts that a pattern asks for. -/
theorem case_covered {L : Lexicon} {patterns : List Pattern} {name word : String} (among : .case word [] ∈ patterns) (splits : L.splits name word []) :
    ∃ parts types, .case word parts ∈ patterns ∧ L.splits name word types ∧ parts.length = types.length ∧ ∀ part ∈ parts, part.open := ⟨[], [], among, splits, rfl, by simp⟩
theorem adds_so {program : Program} {key xs item : String} (apart : xs ≠ item) (is : program.function key = some ⟨key, [xs, item], .prim "list_add" [.name xs, .name item]⟩) : Adds program key := ⟨xs, item, apart, is⟩
/-- What is shown of each function: it is there, and typed or a door. -/
def Entry {World : Type} {L : Lexicon} (G : Ground L World) (program : Program) (key : String) (signature : Signature) : Prop :=
  ∃ function, program.function key = some function ∧ function.parameters.length = signature.given.length ∧
    ((∀ depth, Answers G program depth function signature) ∨ ∃ variables, (variables.map (·.1)).Nodup ∧ (∀ one ∈ signature.held ++ function.parameters.zip signature.given, (one.1, .plain one.2) ∈ variables) ∧ Body L program variables signature.gives function.body)
theorem entry_typed {World : Type} {L : Lexicon} {G : Ground L World} {program : Program} {key : String} {signature : Signature} (function : Function) (variables : List (String × Kind)) (is : program.function key = some function) (fits : function.parameters.length = signature.given.length)
    (single : (variables.map (·.1)).Nodup) (within : ∀ one ∈ signature.held ++ function.parameters.zip signature.given, (one.1, .plain one.2) ∈ variables) (body : Body L program variables signature.gives function.body) : Entry G program key signature :=
  ⟨function, is, fits, .inr ⟨variables, single, within, body⟩⟩
theorem entry_door {World : Type} {L : Lexicon} {G : Ground L World} {program : Program} {key : String} {given : List Ty} {gives : Kind}
    (door : ∃ function, program.function key = some function ∧ function.parameters.length = given.length ∧ ∀ depth, Answers G program depth function ⟨[], given, gives⟩) : Entry G program key ⟨[], given, gives⟩ :=
  let ⟨function, is, fits, answers⟩ := door; ⟨function, is, fits, .inl answers⟩

/-! ### The writer -/

/-- What stays the same in one function. -/
structure In where
  lexicon : Expr
  program : Expr
  variables : List (String × Kind)
  variablesIs : Expr
  gives : Kind
  signed : String → MetaM Expr
  kept : List (String × Ty)
  keptIs : Expr
abbrev W := ReaderT In MetaM
def pair (α β : Expr) (a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) α β a b
def tyIs : Expr := mkConst ``Ty
def kindIs : Expr := mkConst ``Kind
def textIs : Expr := mkConst ``String
def heldIs : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) textIs tyIs
def listIs (α : Expr) (all : List Expr) : Expr := all.foldr (fun one rest => mkApp3 (mkConst ``List.cons [Level.zero]) α one rest) (mkApp (mkConst ``List.nil [Level.zero]) α)
def rule (name : Name) (given : Array Expr) : W Expr := do
  let i ← read
  return mkAppN (mkConst name) (#[i.lexicon, i.program, i.variablesIs, toExpr i.gives] ++ given)
/-- That one stands at this place of a list. -/
def standsAt (α : Expr) (all : List Expr) (place : Nat) : MetaM Expr := match all, place with
  | one :: rest, 0 => return mkApp3 (mkConst ``here) α one (listIs α rest)
  | first :: rest, place + 1 => do
    let some one := rest[place]? | throwError "not among them"
    return mkApp5 (mkConst ``further) α one first (listIs α rest) (← standsAt α rest place)
  | [], _ => throwError "not among them"
def heldPair (one : String × Ty) : Expr := pair textIs tyIs (toExpr one.1) (toExpr one.2)
def kindPair (one : String × Kind) : Expr := pair textIs kindIs (toExpr one.1) (toExpr one.2)
def variableIs : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) textIs kindIs
def variableOf (key : String) (kind : Kind) : W Expr := do
  let all := (← read).variables
  let some place := all.findIdx? (·.1 == key) | throwError "{key} is no variable"
  let some (_, is) := all[place]? | throwError "none"
  unless is == kind do throwError "{key} is {repr (Infer.Ty.show (Infer.plain is))}, not {Infer.Ty.show (Infer.plain kind)}"
  standsAt variableIs (all.map kindPair) place
def decided (claim : Expr) : MetaM Expr := mkDecideProof claim
def among (name : String) (names : List String) : MetaM Expr := do
  let some place := names.idxOf? name | throwError "{name} is not among {names}"
  standsAt textIs (names.map toExpr) place

/-- That the one type is within the other. -/
partial def within (one two : Ty) : MetaM (Option Expr) := do match one, two with
  | _, .any => return some (mkApp (mkConst ``Sub.any) (toExpr one))
  | .never, _ => return some (mkApp (mkConst ``Sub.never) (toExpr two))
  | .natural, .int => return some (mkConst ``Sub.natural)
  | .optional a, .optional b => return (← within a b).map fun h => mkApp3 (mkConst ``Sub.within) (toExpr a) (toExpr b) h
  | a, .optional b => return if a == b then some (mkApp (mkConst ``Sub.optional) (toExpr a)) else none
  | _, _ => return none
/-- The form's proof, for a type the found one is within. -/
partial def into (form : Expr) (found : Kind) (proof : Expr) (want : Kind) : W Expr := do
  if found == want then return proof
  match found, want with
  | .filling of, .plain _ => into form (.plain (.list of)) (← rule ``Types.closes #[form, toExpr of, proof]) want
  | .plain one, .plain two =>
    match ← within one two with
    | some sub => rule ``Types.widens #[form, toExpr one, toExpr two, proof, sub]
    | none => match two with
      | .optional of => into form (.plain of) (← into form found proof (.plain of)) want
      | _ => throwError "{Infer.Ty.show one} is not {Infer.Ty.show two}"
  | _, .filling of => throwError "no list of {Infer.Ty.show of} to be filled"
def formIs : Expr := mkConst ``Form
def patternIs : Expr := mkConst ``Pattern
/-- What the world's words say of an atom's part, a case made and a case asked for. -/
def partSaid (name field : String) : MetaM Expr := do
  let plain := [("Term", "shape", ``Kernel.PartOf.shape), ("Term", "loose", ``Kernel.PartOf.loose), ("Term", "hash", ``Kernel.PartOf.hash), ("Term", "holds_free", ``Kernel.PartOf.free), ("Term", "holds_parameter", ``Kernel.PartOf.open_),
    ("Local", "binder", ``Kernel.PartOf.binder), ("Local", "domain", ``Kernel.PartOf.domain), ("Local", "variable", ``Kernel.PartOf.variable_), ("Environment", "literals", ``Kernel.PartOf.literals), ("Environment", "numbers", ``Kernel.PartOf.numbers),
    ("Environment", "integers", ``Kernel.PartOf.integers), ("Environment", "given", ``Kernel.PartOf.given), ("Environment", "core", ``Kernel.PartOf.core), ("Checker", "environment", ``Kernel.PartOf.environment), ("Checker", "levels", ``Kernel.PartOf.levels)]
  match plain.find? fun one => one.1 == name && one.2.1 == field with
  | some one => return mkConst one.2.2
  | none => match name with
    | "Literals" => return mkApp2 (mkConst ``Kernel.PartOf.literal) (toExpr field) (← among field ["number", "text", "truth", "yes_case", "no_case"])
    | "Numbers" => return mkApp2 (mkConst ``Kernel.PartOf.number) (toExpr field) (← among field ["number", "zero", "successor", "truth", "yes_case", "no_case", "equality"])
    | _ => throwError "no part {field} of {name}"
def shortcuts : List (String × Name) := [("Add", ``Kernel.Shortcut.add), ("Subtract", ``Kernel.Shortcut.subtract), ("Multiply", ``Kernel.Shortcut.multiply), ("Power", ``Kernel.Shortcut.power), ("Equal", ``Kernel.Shortcut.equal), ("AtMost", ``Kernel.Shortcut.atMost),
  ("Divide", ``Kernel.Shortcut.divide), ("Remainder", ``Kernel.Shortcut.remainder), ("Difference", ``Kernel.Shortcut.difference)]
def buildSaid (word : String) : MetaM Expr := do
  let word := withoutPlaces word
  match [("Parameter", ``Kernel.BuildsOf.parameter), ("Zero", ``Kernel.BuildsOf.zero), ("Successor", ``Kernel.BuildsOf.successor), ("Defined", ``Kernel.BuildsOf.defined), ("Theorem", ``Kernel.BuildsOf.theorem_)].lookup word with
  | some name => return mkConst name
  | none => match shortcuts.lookup word with
    | some name => return mkApp (mkConst ``Kernel.BuildsOf.shortcut) (mkConst name)
    | none => throwError "no case {word} is made"
def splitSaid (word : String) : MetaM Expr := do
  let word := withoutPlaces word
  match [("Constant", ``Kernel.SplitsOf.constant), ("Pi", ``Kernel.SplitsOf.pi), ("Lambda", ``Kernel.SplitsOf.lambda), ("LetIn", ``Kernel.SplitsOf.letIn), ("Apply", ``Kernel.SplitsOf.apply), ("Free", ``Kernel.SplitsOf.free), ("Projection", ``Kernel.SplitsOf.projection)].lookup word with
  | some name => return mkConst name
  | none => match shortcuts.lookup word with
    | some name => return mkApp (mkConst ``Kernel.SplitsOf.shortcut) (mkConst name)
    | none => throwError "no case {word} is asked for"
/-- What a pattern's names hold: the pattern, what they are, the proof, and that they are the function's variables. -/
structure Asked where
  pattern : Expr
  holds : Expr
  proof : Expr
  inside : Expr
/-- The claim of a held name: it is a variable. -/
def claimed : W Expr := do
  let i ← read
  withLocalDeclD `one heldIs fun one => do
    mkLambdaFVars #[one] (← mkAppM ``Membership.mem #[i.variablesIs, pair textIs kindIs (← mkAppM ``Prod.fst #[one]) (mkApp (mkConst ``Kind.plain) (← mkAppM ``Prod.snd #[one]))])
mutual
partial def asks (pattern : Pattern) (of : Ty) : W Asked := do
  let i ← read
  let none_ := listIs heldIs []
  let nothing := mkApp2 (mkConst ``all_none) heldIs (← claimed)
  let closed (name : Name) (given : Array Expr) : Asked := ⟨toExpr pattern, none_, mkAppN (mkConst name) (#[i.lexicon] ++ given), nothing⟩
  match pattern, of with
  | .any, _ => return closed ``Asks.any #[toExpr of]
  | .number n, _ => return closed ``Asks.number #[toExpr n, toExpr of]
  | .truth t, _ => return closed ``Asks.truth #[toExpr t, toExpr of]
  | .text t, _ => return closed ``Asks.text #[toExpr t, toExpr of]
  | .name key, _ =>
    let one := heldPair (key, of)
    return ⟨toExpr pattern, listIs heldIs [one], mkApp3 (mkConst ``Asks.name) i.lexicon (toExpr key) (toExpr of), mkAppN (mkConst ``all_one) #[heldIs, ← claimed, one, none_, ← variableOf key (.plain of), nothing]⟩
  | .case _ _, .optional inner =>
    let .case word parts := pattern | throwError "no case"
    let asked ← asks pattern inner
    return { asked with proof := mkAppN (mkConst ``Asks.optional) #[i.lexicon, toExpr word, toExpr parts, toExpr inner, asked.holds, asked.proof] }
  | .case word parts, .atom name =>
    let some (_, types) := Infer.cases.lookup (withoutPlaces word) | throwError "no case {word}"
    let all ← asksAll parts types
    return { all with pattern := toExpr pattern, proof := mkAppN (mkConst ``Asks.case) #[i.lexicon, toExpr word, toExpr name, toExpr parts, toExpr types, all.holds, ← splitSaid word, all.proof] }
  | _, _ => throwError "a pattern of {Infer.Ty.show of}"
partial def asksAll (patterns : List Pattern) (types : List Ty) : W Asked := do
  let i ← read
  match patterns, types with
  | [], [] => return ⟨listIs patternIs [], listIs heldIs [], mkApp (mkConst ``AllAsk.nil) i.lexicon, mkApp2 (mkConst ``all_none) heldIs (← claimed)⟩
  | pattern :: patterns, of :: types =>
    let first ← asks pattern of
    let more ← asksAll patterns types
    let holds := mkAppN (mkConst ``HAppend.hAppend [Level.zero, Level.zero, Level.zero]) #[mkApp (mkConst ``List [Level.zero]) heldIs, mkApp (mkConst ``List [Level.zero]) heldIs, mkApp (mkConst ``List [Level.zero]) heldIs,
      mkApp2 (mkConst ``instHAppendOfAppend [Level.zero]) (mkApp (mkConst ``List [Level.zero]) heldIs) (mkApp (mkConst ``List.instAppend [Level.zero]) heldIs), first.holds, more.holds]
    return ⟨mkApp3 (mkConst ``List.cons [Level.zero]) patternIs first.pattern more.pattern, holds, mkAppN (mkConst ``AllAsk.cons) #[i.lexicon, first.pattern, more.pattern, toExpr of, toExpr types, first.holds, more.holds, first.proof, more.proof],
      mkAppN (mkConst ``all_both) #[heldIs, ← claimed, first.holds, more.holds, first.inside, more.inside]⟩
  | _, _ => throwError "other parts"
end
/-- That the patterns leave no value out, or the result may be missing. -/
def covers (patterns : List Pattern) (of : Ty) (kind : Kind) : W Expr := do
  let i ← read
  let all := patterns.map toExpr
  let said (name : Name) (given : Array Expr) : Expr := mkAppN (mkConst name) (#[i.lexicon, listIs patternIs all] ++ given)
  if let some place := patterns.findIdx? Infer.isOpen then
    let some pattern := patterns[place]? | throwError "none"
    return said ``Covers.any #[toExpr of, toExpr kind, toExpr pattern, ← standsAt patternIs all place, mkConst ``True.intro]
  match of, kind with
  | .atom "Shortcut", _ =>
    let words := shortcuts.map fun one => mkApp (mkConst ``Kernel.Shortcut.named) (mkConst one.2)
    let claim ← withLocalDeclD `word textIs fun word => do
      mkLambdaFVars #[word] (← instantiateForall (← inferType (mkAppN (mkConst ``case_covered) #[i.lexicon, listIs patternIs all, toExpr "Shortcut", word])) #[] |> fun claim => do
        let mut claim ← claim
        for _ in [0, 1] do claim := claim.bindingBody!
        return claim)
    let mut proof := mkApp2 (mkConst ``all_none) textIs claim
    let mut rest := listIs textIs []
    for (one, word) in (shortcuts.zip words).reverse do
      let some place := patterns.findIdx? (fun | .case word [] => withoutPlaces word == one.1 | _ => false) | throwError "{one.1} is not asked for"
      let covered := mkAppN (mkConst ``case_covered) #[i.lexicon, listIs patternIs all, toExpr "Shortcut", word, ← standsAt patternIs all place, mkApp (mkConst ``Kernel.SplitsOf.shortcut) (mkConst one.2)]
      proof := mkAppN (mkConst ``all_one) #[textIs, claim, word, rest, covered, proof]
      rest := mkApp3 (mkConst ``List.cons [Level.zero]) textIs word rest
    return said ``Covers.words #[toExpr "Shortcut", rest, toExpr kind, mkConst ``Kernel.WordsOf.shortcuts, proof]
  | _, .plain (.optional other) => return said ``Covers.missing #[toExpr of, toExpr other]
  | _, .plain .any => return said ``Covers.unasked #[toExpr of]
  | _, _ => throwError "a value of {Infer.Ty.show of} fits no pattern"
def ints := ["int.add", "int.sub", "int.mul", "int.div", "int.rem", "int.and", "int.or", "int.xor", "int.shl", "int.shr"]
def tests := ["int.lt", "int.le", "int.gt", "int.ge", "i64.eq", "i64.ne"]
def primSaid (name : String) (types : List Ty) : MetaM Expr := do match name, types with
  | "ref.is_null", [t] => return mkApp (mkConst ``Prim.missing) (toExpr t)
  | "text.equal", _ => return mkConst ``Prim.same_text
  | "text.join", _ => return mkConst ``Prim.join
  | "tag_equal", [a, b] => return mkApp2 (mkConst ``Prim.same_tag) (toExpr a) (toExpr b)
  | "optional_value", [.optional t] => return mkApp (mkConst ``Prim.taken) (toExpr t)
  | "box", [t] => return mkApp (mkConst ``Prim.box) (toExpr t)
  | "raise_text", [t] => return mkApp (mkConst ``Prim.raise) (toExpr t)
  | "i32.eqz", _ => return mkConst ``Prim.opposite
  | "array.len", _ => return mkConst ``Prim.bytes
  | "array.get_u", _ => return mkConst ``Prim.byte
  | "int.text", _ => return mkConst ``Prim.digits
  | "list_count", [.list t] => return mkApp (mkConst ``Prim.count) (toExpr t)
  | "list_item", [.list t, _] => return mkApp (mkConst ``Prim.item) (toExpr t)
  | "list_slice", [.list t, _, _] => return mkApp (mkConst ``Prim.slice) (toExpr t)
  | _, _ => do
    if ints.contains name then return mkApp2 (mkConst ``Prim.int) (toExpr name) (← among name ints)
    if tests.contains name then return mkApp2 (mkConst ``Prim.test) (toExpr name) (← among name tests)
    return mkApp3 (mkConst ``Prim.stuck) (toExpr name) (toExpr types) (← among name ["array.new_default", "array.copy", "text.view"])
/-- That a call of the program's function finds it. -/
def foundIn (key : String) : MetaM (Function × Expr) := do
  let functions := exported.functions
  let some place := functions.findIdx? (·.key == key) | throwError "no function {key}"
  let some function := functions[place]? | throwError "no function {key}"
  let is := toExpr function
  return (function, mkAppN (mkConst ``found_at) #[is, toExpr place, ← mkEqRefl (← mkSome (mkConst ``Function) is)])
/-- What a function takes and gives. -/
def signatureOf (key : String) : List Ty × Kind :=
  let (given, gives) := Infer.signature key
  (if (withoutPlaces key).startsWith "λ" then given.drop 1 else given, if Infer.filling key then (match gives with | .list of => .filling of | of => .plain of) else .plain gives)
/-- Forms already typed, each brought to its type. -/
def allOf (made : List (Expr × Kind × Expr)) (types : List Ty) : W (Expr × Expr) := do match made, types with
  | [], [] => return (listIs formIs [], ← rule ``AllTypes.nil #[])
  | (form, found, proof) :: made, of :: types =>
    let proof ← into form found proof (.plain of)
    let (all, more) ← allOf made types
    return (mkApp3 (mkConst ``List.cons [Level.zero]) formIs form all, ← rule ``AllTypes.cons #[form, all, toExpr of, toExpr types, proof, more])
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
    return (mkApp3 (mkConst ``List.cons [Level.zero]) patternIs asked.pattern all, mkApp3 (mkConst ``List.cons [Level.zero]) formIs result given,
      ← rule ``Arms.cons #[toExpr of, asked.pattern, all, result, given, asked.holds, toExpr want, asked.proof, asked.inside, proof, more])
  | _, _ => throwError "as many patterns as results"
/-- A match on a typed subject. -/
def matched (subject : Expr × Kind × Expr) (patterns : List Pattern) (results : List (Expr × Expr)) (want : Kind) : W (Expr × Expr) := do
  let (is, .plain of, proof) := subject | throwError "a list being filled fits no pattern"
  let (all, given, arms) ← armsOf of want patterns results
  return (mkApp3 (mkConst ``Form.fits) is all given, ← rule ``Types.fits #[is, toExpr of, all, given, toExpr want, proof, arms, ← covers patterns of want])
mutual
/-- A form's proof for the kind wanted. -/
partial def check (form : Form) (want : Kind) : W (Expr × Expr) := do match form, want with
  | .number n, .plain .natural => 
    if n < 0 then throwError "{n} is below nothing"
    return (toExpr form, ← rule ``Types.natural #[toExpr n.toNat])
  | .nothing, .plain (.optional of) => return (toExpr form, ← rule ``Types.nothing #[toExpr of])
  | .listed items, .plain (.list of) =>
    let (is, proof) ← check form (.filling of)
    return (is, ← rule ``Types.closes #[is, toExpr of, proof])
  | .listed items, .filling of =>
    let (all, proof) ← checkAll items (items.map fun _ => of)
    listOf all proof of items.length
  | .choose condition yes no, _ =>
    let (c, hc) ← check condition (.plain .truth)
    let (a, ha) ← check yes want
    let (b, hb) ← check no want
    return (mkApp3 (mkConst ``Form.choose) c a b, ← rule ``Types.choose #[c, a, b, toExpr want, hc, ha, hb])
  | .fits subject patterns results, _ =>
    matched (← synth subject) patterns (← results.mapM (check · want)) want
  | .give inner, .plain of =>
    let (is, proof) ← check inner (← read).gives
    return (mkApp (mkConst ``Form.give) is, ← rule ``Types.give #[is, toExpr of, proof])
  | .leave, .plain of => return (toExpr form, ← rule ``Types.leave #[toExpr of])
  | .again, .plain of => return (toExpr form, ← rule ``Types.again #[toExpr of])
  | .block forms, .plain of =>
    if forms.isEmpty then let (is, found, proof) ← synth form; return (is, ← into is found proof want)
    let types := forms.dropLast.map (fun _ => Ty.any) ++ [of]
    let (all, proof) ← checkAll forms types
    return (mkApp (mkConst ``Form.block) all, ← rule ``Types.block #[all, toExpr types, proof])
  | _, _ =>
    let (is, found, proof) ← synth form
    return (is, ← into is found proof want)
partial def checkAll (forms : List Form) (types : List Ty) : W (Expr × Expr) := do match forms, types with
  | [], [] => return (listIs formIs [], ← rule ``AllTypes.nil #[])
  | form :: forms, of :: types =>
    let (is, proof) ← check form (.plain of)
    let (all, more) ← checkAll forms types
    return (mkApp3 (mkConst ``List.cons [Level.zero]) formIs is all, ← rule ``AllTypes.cons #[is, all, toExpr of, toExpr types, proof, more])
  | _, _ => throwError "{forms.length} forms for {types.length} types"
/-- A form's kind and its proof. -/
partial def synth (form : Form) : W (Expr × Kind × Expr) := do match form with
  | .number n => return (toExpr form, .plain .int, ← rule ``Types.number #[toExpr n])
  | .truth t => return (toExpr form, .plain .truth, ← rule ``Types.truth #[toExpr t])
  | .text t => return (toExpr form, .plain .text, ← rule ``Types.text #[toExpr t])
  | .nothing => return (toExpr form, .plain (.optional .never), ← rule ``Types.nothing #[toExpr Ty.never])
  | .name key =>
    let some (.plain of) := (← read).variables.lookup key | throwError "{key} is read while it is filled"
    return (toExpr form, .plain of, ← rule ``Types.name #[toExpr key, toExpr of, ← variableOf key (.plain of)])
  | .block [] => return (mkApp (mkConst ``Form.block) (listIs formIs []), .plain .any, ← rule ``Types.block #[listIs formIs [], toExpr ([] : List Ty), ← rule ``AllTypes.nil #[]])
  | .block forms =>
    let some last := forms.getLast? | throwError "none"
    let last ← synth last
    let of := Infer.plain last.2.1
    let before ← forms.dropLast.mapM fun form => do let (is, proof) ← check form (.plain .any); return (is, Kind.plain .any, proof)
    let types := forms.dropLast.map (fun _ => Ty.any) ++ [of]
    let (all, proof) ← allOf (before ++ [last]) types
    return (mkApp (mkConst ``Form.block) all, .plain of, ← rule ``Types.block #[all, toExpr types, proof])
  | .set key inner =>
    let some kind := (← read).variables.lookup key | throwError "{key} is no variable"
    let (is, proof) ← check inner kind
    return (mkApp2 (mkConst ``Form.set) (toExpr key) is, .plain .any, ← rule ``Types.set #[toExpr key, is, toExpr kind, ← variableOf key kind, proof])
  | .call key arguments =>
    if Infer.addsTo key then
      let [.name list, item] := arguments | throwError "{key} adds to no name"
      let some (.filling of) := (← read).variables.lookup list | throwError "{list} is not filled"
      let (is, proof) ← check item (.plain of)
      let (function, found) ← foundIn key
      let [xs, x] := function.parameters | throwError "{key} adds nothing"
      let adds := mkAppN (mkConst ``adds_so) #[(← read).program, toExpr key, toExpr xs, toExpr x, ← decided (← mkAppM ``Ne #[toExpr xs, toExpr x]), found]
      return (mkApp2 (mkConst ``Form.call) (toExpr key) (listIs formIs [toExpr (Form.name list), is]), .plain .any, ← rule ``Types.adds #[toExpr key, toExpr list, toExpr of, is, adds, ← variableOf list (.filling of), proof])
    let (given, gives) := signatureOf key
    let (all, proof) ← checkAll arguments given
    return (mkApp2 (mkConst ``Form.call) (toExpr key) all, gives, ← rule ``Types.call #[toExpr key, toExpr given, toExpr gives, all, ← (← read).signed key, proof])
  | .choose condition yes no =>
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
  | .loop condition body =>
    let (c, hc) ← check condition (.plain .truth)
    let (b, hb) ← check body (.plain .any)
    return (mkApp2 (mkConst ``Form.loop) c b, .plain .any, ← rule ``Types.loop #[c, b, toExpr Ty.any, hc, hb])
  | .count key limit body =>
    let (l, hl) ← check limit (.plain .int)
    let (b, hb) ← check body (.plain .any)
    return (mkApp3 (mkConst ``Form.count) (toExpr key) l b, .plain .any, ← rule ``Types.count #[toExpr key, l, b, toExpr Ty.any, ← variableOf key (.plain .int), ← variableOf (limitOf key) (.plain .int), hl, hb])
  | .give _ | .leave | .again =>
    let (is, proof) ← check form (.plain .never)
    return (is, .plain .never, proof)
  | .prim name arguments =>
    let made ← arguments.mapM synth
    let types := if ints.contains name || tests.contains name then arguments.map fun _ => Ty.int else made.map (Infer.plain ·.2.1)
    let some gives := Infer.primOf name types | throwError "{name} of {types.map Infer.Ty.show}"
    let (all, proof) ← allOf made types
    return (mkApp2 (mkConst ``Form.prim) (toExpr name) all, gives, ← rule ``Types.prim #[toExpr name, toExpr types, toExpr gives, all, ← primSaid name types, proof])
  | .case word parts =>
    let some (name, types) := Infer.cases.lookup (withoutPlaces word) | throwError "no case {word}"
    let (all, proof) ← checkAll parts types
    return (mkApp2 (mkConst ``Form.case) (toExpr word) all, .plain (.atom name), ← rule ``Types.case #[toExpr word, toExpr name, toExpr types, all, ← buildSaid word, proof])
  | .record word fields parts =>
    let some (.record _ held) := Infer.records.lookup word | throwError "no record {word}"
    let types := held.map (·.2)
    let (all, proof) ← checkAll parts types
    return (mkApp3 (mkConst ``Form.record) (toExpr word) (toExpr fields) all, .plain (.record word held), ← rule ``Types.record #[toExpr word, toExpr fields, toExpr types, all, ← decided (← mkAppM ``List.Nodup #[toExpr fields]), proof])
  | .get subject field =>
    let (is, found, proof) ← synth subject
    let made := mkApp2 (mkConst ``Form.get) is (toExpr field)
    match found with
    | .plain (.record word fields) =>
      let some place := fields.findIdx? (·.1 == field) | throwError "no field {field} of {word}"
      let some (_, of) := fields[place]? | throwError "none"
      return (made, .plain of, ← rule ``Types.get #[is, toExpr field, toExpr word, toExpr fields, toExpr of, proof, ← standsAt heldIs (fields.map heldPair) place])
    | .plain (.atom name) =>
      let some (_, _, of) := Infer.parts.find? fun one => one.1 == name && one.2.1 == field | throwError "no part {field} of {name}"
      return (made, .plain of, ← rule ``Types.part #[is, toExpr field, toExpr name, toExpr of, proof, ← partSaid name field])
    | kind => throwError "a part of {Infer.Ty.show (Infer.plain kind)}"
  | .listed items =>
    let made ← items.mapM synth
    let of := made.foldl (fun of item => (Infer.join of (Infer.plain item.2.1)).getD .any) Ty.never
    let (all, proof) ← allOf made (items.map fun _ => of)
    let (is, proof) ← listOf all proof of items.length
    return (is, .filling of, proof)
  | .function key captured =>
    let held ← captured.mapM fun name => do
      let some (.plain of) := (← read).variables.lookup name | throwError "{key} holds {name}"
      return (name, of)
    let (given, gives) := signatureOf key
    let .plain gives := gives | throwError "{key} fills a list"
    let inside ← held.foldrM (init := ([], mkApp2 (mkConst ``all_none) heldIs (← claimed))) fun one (rest, proof) => do
      return (one :: rest, mkAppN (mkConst ``all_one) #[heldIs, ← claimed, heldPair one, toExpr rest, ← variableOf one.1 (.plain one.2), proof])
    return (toExpr form, .plain (.function given gives), ← rule ``Types.function #[toExpr key, toExpr held, toExpr given, toExpr gives, ← (← read).signed key, inside.2])
  | .apply function arguments =>
    let (is, found, proof) ← synth function
    let .plain (.function given gives) := found | throwError "no function is applied"
    let (all, more) ← checkAll arguments given
    return (mkApp2 (mkConst ``Form.apply) is all, .plain gives, ← rule ``Types.apply #[is, all, toExpr given, toExpr gives, proof, more])
  | .kept key inner =>
    let kept := (← read).kept
    let some place := kept.findIdx? (·.1 == key) | throwError "{key} is not kept"
    let some (_, of) := kept[place]? | throwError "none"
    let (is, proof) ← check inner (.plain of)
    return (mkApp2 (mkConst ``Form.kept) (toExpr key) is, .plain of, ← rule ``Types.kept #[toExpr key, is, toExpr of, ← standsAt heldIs (kept.map heldPair) place, proof])
  | _ => throwError "no rule for this form"
end
/-- A function's body typed. -/
def bodied (body : Form) : W Expr := do
  let i ← read
  let whole : W Expr := do
    let (is, proof) ← check body i.gives
    return mkAppN (mkConst ``Body.whole) #[i.lexicon, i.program, i.variablesIs, toExpr i.gives, is, proof]
  if let .block forms := body then
    if let some (.name name) := forms.getLast? then
      if let some (.filling of) := i.variables.lookup name then
        let before := forms.dropLast
        let types := before.map fun _ => Ty.any
        let (all, proof) ← checkAll before types
        return mkAppN (mkConst ``Body.filled) #[i.lexicon, i.program, i.variablesIs, toExpr i.gives, all, toExpr types, toExpr name, toExpr of, proof, ← variableOf name (.filling of), ← mkEqRefl (toExpr i.gives)]
  whole

/-! ### All of them -/

/-- The constants a form keeps. -/
partial def keptIn : Form → List String
  | .kept key a => key :: keptIn a
  | .block xs | .prim _ xs | .case _ xs | .record _ _ xs | .listed xs | .call _ xs => xs.flatMap keptIn
  | .set _ a | .give a | .get a _ | .share _ a => keptIn a
  | .choose a b c => keptIn a ++ keptIn b ++ keptIn c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => keptIn a ++ keptIn b
  | .fits a _ xs | .apply a xs => keptIn a ++ xs.flatMap keptIn
  | _ => []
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
  return ⟨typed, (forms.flatMap (callees ·.body)).eraseDups.filter fun key => Infer.isDoor key, ((forms.flatMap (keptIn ·.body)).eraseDups).map fun key => (key, (Infer.signature key).2)⟩
def signatureIs (key : String) (held : List (String × Ty)) : Signature := let (given, gives) := signatureOf key; ⟨held, given, gives⟩
def Table.rows (table : Table) : List (String × Signature) := table.typed.map (fun one => (one.key, signatureIs one.key one.held)) ++ table.doors.map fun key => (key, signatureIs key [])
def rowName (place : Nat) : Name := (`Language.Kernel.Signed).str s!"row{place}"
def signedType : Expr := mkConst `Language.Kernel.Signed
/-- The functions typed by the rules and the doors they call, each with what it takes and gives; and the constants they keep. -/
elab "signed_functions" : command => Elab.Command.liftTermElabM do
  let table ← table
  let type ← mkArrow textIs (← mkArrow (mkConst ``Signature) (mkSort Level.zero))
  let rows := table.rows.zipIdx.map fun ((key, signature), place) => { name := rowName place, type := mkApp2 signedType (toExpr key) (toExpr signature) : Constructor }
  addDecl (.inductDecl [] 0 [{ name := `Language.Kernel.Signed, type, ctors := rows }] false)
  let keptType := mkApp (mkConst ``List [Level.zero]) heldIs
  addDecl (.defnDecl { name := `Language.Kernel.kept_types, levelParams := [], type := keptType, value := listIs heldIs (table.kept.map heldPair), hints := .abbrev, safety := .safe })
  logInfo m!"{table.typed.length} functions typed, {table.doors.length} doors, {table.kept.length} constants kept"
/-- Each function's entry, over this ground, by the rules or by its door. -/
elab "typed_functions" ground:ident " doors " doors:ident* : command => Elab.Command.liftTermElabM do
  let table ← table
  let rows := table.rows
  let ground := mkConst (← realizeGlobalConstNoOverload ground.raw)
  let doors ← doors.toList.mapM fun door => realizeGlobalConstNoOverload door.raw
  let world := mkConst ``Kernel.Setting
  let keptIs := mkConst `Language.Kernel.kept_types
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
            return (mkApp3 (mkConst ``List.cons [Level.zero]) heldIs (heldPair one) rest, mkAppN (mkConst ``all_one) #[heldIs, ← claimed, heldPair one, rest, ← variableOf one.1 (.plain one.2), proof]) : W (Expr × Expr)).run given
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
