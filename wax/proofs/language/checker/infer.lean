/- Which functions the rules of typing.lean type: an inference nothing rests on, it only finds what the rules then check. -/
import typing
import keys
import terms_forms
namespace Language.Infer
open Language.Forms Language.Forms.Typing
instance : Inhabited Ty := ⟨.any⟩
instance : Inhabited Kind := ⟨.plain .any⟩
partial def Ty.show : Ty → String
  | .int => "int" | .natural => "natural" | .truth => "bool" | .text => "text" | .any => "any" | .never => "never" | .atom n => n
  | .optional t => Ty.show t ++ "?" | .list t => s!"list<{Ty.show t}>" | .record w _ => s!"[{w}]"
  | .function g r => s!"({", ".intercalate (g.map Ty.show)}) -> {Ty.show r}"
instance : BEq Ty := ⟨fun a b => Ty.show a == Ty.show b⟩
instance : BEq Kind := ⟨fun | .plain a, .plain b => a == b | .filling a, .filling b => a == b | _, _ => false⟩
/-- A function as the source names it, with its types. -/
def titleOf : String → String := titled exported_titles
def filling (key : String) : Bool := ["copy (list", "excerpt (list"].any (·.isPrefixOf (titleOf key))
def term : Ty := .atom "Term"
def written : Ty := .record "WrittenCase" [("name", .text), ("type", term)]
def blockType : Ty := .record "BlockType" [("name", .text), ("type", term), ("cases", .list written)]
def records : List (String × Ty) := ([
  ("WrittenCase", written), ("BlockType", blockType),
  ("InductiveBlock", .record "InductiveBlock" [("levels", .list .text), ("parameters", .natural), ("types", .list blockType)]),
  ("Building", .record "Building" [("e", .atom "Environment"), ("c", .atom "Checker")]),
  ("Declaration", .record "Declaration" [("name", .text), ("levels", .list .text), ("type", term), ("kind", .atom "DeclarationKind")]),
  ("Range", .record "Range" [("from", .int), ("last", .int)]),
  ("Quantified", .record "Quantified" [("id", .int), ("binder", .text)]),
  ("BoundFunction", .record "BoundFunction" [("function", term), ("kind", .atom "Shortcut"), ("statements", .list term)]),
  ("Bridge", .record "Bridge" [("type", term), ("equality", term), ("sound", .optional term), ("complete", .optional term)]),
  ("Integers", .record "Integers" [("type", term), ("natural", term), ("negative", term), ("sum", term), ("minus", term), ("not_above", term)])] : List (String × Ty))
def parts : List (String × String × Ty) := [
  ("Term", "shape", .atom "Shape"), ("Term", "loose", .int), ("Term", "hash", .int), ("Term", "holds_free", .truth), ("Term", "holds_parameter", .truth),
  ("Local", "binder", .text), ("Local", "domain", term), ("Local", "variable", term),
  ("Environment", "literals", .optional (.atom "Literals")), ("Environment", "numbers", .optional (.atom "Numbers")), ("Environment", "integers", .optional ((records.lookup "Integers").getD .any)),
  ("Checker", "environment", .atom "Environment"), ("Checker", "levels", .list .text), ("Environment", "given", .function [.text, term] .truth), ("Environment", "core", .atom "map"),
  ("Literals", "text", term), ("Literals", "truth", term), ("Literals", "split", term), ("Literals", "yes_case", term), ("Literals", "no_case", term),
  ("Numbers", "number", term), ("Numbers", "zero", term), ("Numbers", "successor", term), ("Numbers", "truth", term), ("Numbers", "yes_case", term), ("Numbers", "no_case", term), ("Numbers", "equality", term)]
def cases : List (String × String × List Ty) := [
  ("Parameter", "Level", [.text]), ("Zero", "Level", []), ("Successor", "Level", [.atom "Level"]),
  ("Defined", "DeclarationKind", [term]), ("Theorem", "DeclarationKind", [term]),
  ("Constant", "Shape", [.text, .list (.atom "Level"), .int]), ("Pi", "Shape", [.text, term, term]),
  ("Bound", "Shape", [.int]), ("Free", "Shape", [.int]), ("Sort", "Shape", [.atom "Level"]), ("Apply", "Shape", [term, term]), ("Lambda", "Shape", [.text, term, term]), ("LetIn", "Shape", [.text, term, term, term]),
  ("Numeral", "Shape", [.int]), ("Large", "Shape", [.atom "Magnitude"]), ("Quoted", "Shape", [.text]), ("Projection", "Shape", [.atom "Owner", .int, term])] ++
  ["Add", "Subtract", "Multiply", "Power", "Equal", "AtMost", "Divide", "Remainder", "Difference"].map fun w => (w, "Shortcut", [])

/-! types as a key writes them -/
mutual
partial def type : List Char → Ty × List Char
  | '(' :: s =>
    let (given, s) := types s
    match s with
    | ' ' :: '-' :: '>' :: ' ' :: s => let (r, s) := type s; (.function given r, s)
    | s => (.any, s)
  | 'ø' :: s => (.any, s)
  | s =>
    let name := s.takeWhile fun c => c.isAlphanum || c == '_' || c == 'λ' || c == ' '
    let s := s.drop name.length
    let name := String.ofList name
    let (t, s) := if name == "list" || name == "map" || name == "fn λ" then match s with
        | '<' :: s => let (inner, s) := types s; (if name == "list" then .list (inner.headD .any) else .atom name, s)
        | s => (.atom name, s)
      else (match name with | "int" => .int | "bool" => .truth | "text" => .text | "never" => .never | "any" => .any | n => (records.lookup n).getD (.atom n), s)
    marks t s
partial def marks (t : Ty) : List Char → Ty × List Char
  | '?' :: s => marks (.optional t) s
  | s => (t, s)
partial def types : List Char → List Ty × List Char
  | ')' :: s | '>' :: s => ([], s)
  | ',' :: ' ' :: s => types s
  | [] => ([], [])
  | s => let (t, s') := type s; if s'.length == s.length then ([t], []) else let (ts, s) := types s'; (t :: ts, s)
end
partial def given : List Char → List Char
  | ' ' :: '(' :: s => s
  | _ :: s => given s
  | [] => []
def signature (key : String) : List Ty × Ty :=
  let (g, s) := types (given ((titleOf key).toList.drop 1))
  let r := match s with | ' ' :: '-' :: '>' :: ' ' :: s => (type s).1 | _ => .any
  let is (name : String) := (name ++ " (").isPrefixOf (titleOf key)
  (if is "projection" then .atom "Owner" :: g.drop 1 else if is "bound" then [.natural] else if is "bound_from" then [term, .natural, .int, .truth] else if is "shortcut_fixed" then (g.set 1 (.atom "FixedShortcut")) else if is "InductiveBlock" then [.list .text, .natural, .list blockType] else g, if is "inductive_declared" then .any else r)

partial def sub : Ty → Ty → Bool
  | a, b => a == b || match a, b with
    | _, .any | .never, _ | .natural, .int => true
    | .optional a, .optional b => sub a b
    | a, .optional b => a == b
    | .list .never, .list _ => true
    | _, _ => false
def join (a b : Ty) : Option Ty :=
  if sub a b then some b else if sub b a then some a else match a, b with
    | .optional .never, b | b, .optional .never => some (.optional b)
    | _, _ => some .any
structure At where
  vars : List (String × Kind) := []
  errors : List String := []
  made : List (String × List (String × Ty)) := []
  filled : List String := []
abbrev M := StateM At
def bad (m : String) : M Unit := modify fun s => { s with errors := s.errors ++ [m] }
def addsTo (key : String) : Bool := match exported.function key with
  | some ⟨_, [xs, i], .prim "list_add" [.name xs', .name i']⟩ => xs == xs' && i == i'
  | _ => false
partial def fills : Form → List String
  | .block xs | .prim _ xs | .case _ xs | .record _ _ xs | .listed xs => xs.flatMap fills
  | .call k xs => (match xs with | .name l :: _ => if addsTo k then [l] else [] | _ => []) ++ xs.flatMap fills
  | .set _ a | .give a | .get a _ | .share _ a | .kept _ a => fills a
  | .choose a b c => fills a ++ fills b ++ fills c
  | .loop a b | .count _ a b | .put a _ b | .tried a _ b => fills a ++ fills b
  | .fits a _ xs | .sifts a _ xs => fills a ++ xs.flatMap fills
  | .apply a xs => fills a ++ xs.flatMap fills
  | _ => []
def hold (key : String) (k : Kind) : M Unit := do
  match (← get).vars.lookup key with
  | none => modify fun s => { s with vars := (key, k) :: s.vars }
  | some old => if old == k then return else
    let new := match old, k with | .plain a, .plain b => (join a b).map Kind.plain | .filling .never, .filling b => some (.filling b) | .filling a, .filling .never => some (.filling a) | _, _ => none
    match new with
    | some new => modify fun s => { s with vars := (key, new) :: s.vars.filter (·.1 != key) }
    | none => bad s!"{key} is of two kinds"
def word (w : String) : String := withoutPlaces w
partial def asks : Pattern → Ty → M Unit
  | .name k, t => hold k (.plain t)
  | .case w ps, .optional t => asks (.case w ps) t
  | .case w ps, .atom n => match cases.lookup (word w) with
    | some (n', ts) => if n == n' && ts.length == ps.length then discard ((ps.zip ts).mapM fun (p, t) => asks p t) else bad s!"pattern {w} of {n}"
    | none => bad s!"unknown pattern {w}"
  | .case w _, t => bad s!"pattern {w} of {Ty.show t}"
  | _, _ => return
def primOf (name : String) (ts : List Ty) : Option Kind := match name, ts with
  | "ref.is_null", [_] => some (.plain .truth) | "text.equal", [.text, .text] => some (.plain .truth) | "text.join", [.text, .text] => some (.plain .text)
  | "tag_equal", [_, _] | "same_object", [_, _] => some (.plain .truth) | "optional_value", [.optional t] => some (.plain t) | "box", [t] => some (.plain t) | "raise_text", [_] => some (.plain .never)
  | "i32.eqz", [.truth] => some (.plain .truth) | "array.len", [.text] => some (.plain .int) | "array.get_u", [.text, .int] => some (.plain .int) | "int.text", [.int] => some (.plain .text) | "text.view", [.text, .int, .int] => some (.plain .text)
  | "list_count", [.list _] => some (.plain .int) | "list_item", [.list t, .int] => some (.plain t) | "list_slice", [.list t, .int, .int] => some (.filling t)
  | n, [.int, .int] => if ["int.add", "int.sub", "int.mul", "int.div", "int.rem", "int.and", "int.or", "int.xor", "int.shl", "int.shr"].contains n then some (.plain .int) else if ["int.lt", "int.le", "int.gt", "int.ge", "i64.eq", "i64.ne"].contains n then some (.plain .truth) else none
  | n, _ => if ["array.new_default", "array.copy"].contains n then some (.plain .never) else none
def plain : Kind → Ty | .plain t => t | .filling t => .list t
def isOpen : Pattern → Bool | .any | .name _ => true | _ => false
mutual
partial def value (f : Form) (want : Ty := .any) : M Ty := do
  let k ← kind f want
  match f, k with
  | .name n, .filling _ => bad s!"{n} is read while it is filled"; return plain k
  | _, _ => return plain k
partial def fit (f : Form) (t : Ty) : M Unit := do
  -- all shortcuts but the remainder's are fixed of themselves
  if let .case w [] := f then if t == .atom "FixedShortcut" then if (cases.lookup (word w)).any (·.1 == "Shortcut") && word w != "Remainder" then return
  let t' ← value f t
  unless sub t' t do bad s!"{Ty.show t'} for {Ty.show t} in {((toString (repr f)).take 160)}"
partial def all (fs : List Form) (ts : List Ty) (what : String) : M Unit := do
  if fs.length != ts.length then bad s!"{what}: {fs.length} for {ts.length}" else discard ((fs.zip ts).mapM fun (f, t) => fit f t)
partial def kind (f : Form) (want : Ty := .any) : M Kind := do match f with
  | .number n => return .plain (if want == .natural && n ≥ 0 then .natural else .int) | .truth _ => return .plain .truth | .text _ => return .plain .text
  | .nothing => return .plain (match want with | .optional t => .optional t | _ => .optional .never)
  | .name k => match (← get).vars.lookup k with | some k => return k | none => bad s!"{k} has no type"; return .plain .never
  | .block fs => match fs.reverse with
    | [] => return .plain .any
    | last :: before => discard (before.reverse.mapM value); return .plain (← value last want)
  | .set k v =>
    let old := (← get).vars.lookup k
    let new ← kind v (old.map plain |>.getD .any)
    hold k (if (← get).filled.contains k then (match new with | .filling t => .filling t | .plain t => .plain t) else .plain (plain new)); return .plain .any
  | .call key fs =>
    if addsTo key then match fs with
      | [.name l, item] =>
        let t := match (signature key).1 with | [_, t] => t | _ => .any
        hold l (.filling t); fit item t; return .plain .any
      | _ => bad s!"{key} adds to no name"; return .plain .any
    else let (g, r) := signature key; all fs g key; return if filling key then (match r with | .list t => .filling t | r => .plain r) else .plain r
  | .choose c a b => fit c .truth; let a ← value a want; let b ← value b want; match join a b with | some t => return .plain t | none => return .plain .any
  | .loop c b => fit c .truth; discard (value b); return .plain .any
  | .count k l b => fit l .int; hold k (.plain .int); hold (limitOf k) (.plain .int); discard (value b); return .plain .any
  | .give a => discard (value a); return .plain .never
  | .leave | .again => return .plain .never
  | .prim n fs => let ts ← fs.mapM value; match primOf n ts with | some k => return k | none => bad s!"prim {n} of {ts.map Ty.show}"; return .plain .any
  | .case w ps => match cases.lookup (word w) with | some (n, ts) => all ps ts w; return .plain (.atom n) | none => bad s!"unknown case {w}"; return .plain .any
  | .record w fs ps => match records.lookup (word w) with
    | some (.record w' fields) => if fields.map (·.1) == fs then all ps (fields.map (·.2)) w; return .plain (.record w' fields) else bad s!"fields of {w}: {fs}"; return .plain (.record w' fields)
    | _ => bad s!"record {w}"; return .plain .any
  | .get a field =>
    let t ← value a
    match t with
    | .record w fs => match fs.lookup field with | some t => return .plain t | none => bad s!"no field {field} of {w}"; return .plain .any
    | .atom n => match parts.find? fun p => p.1 == n && p.2.1 == field with | some p => return .plain p.2.2 | none => bad s!"no part {field} of {n}"; return .plain .any
    | t => bad s!"part {field} of {Ty.show t}"; return .plain .any
  | .fits a ps rs =>
    let t ← value a
    let mut out : Ty := .never
    for (p, r) in ps.zip rs do
      asks p t; out := (join out (← value r want)).getD .any
    let whole := match t with | .atom n => (cases.filter (·.2.1 == n)).all fun c => ps.any (fun | .case w parts => word w == c.1 && parts.all isOpen | _ => false) | _ => false
    if ps.any isOpen || whole then return .plain out else return .plain ((join (.optional .never) out).getD .any)
  | .listed fs =>
    let hint := match want with | .list t => t | _ => .any
    let mut out : Ty := .never
    for f in fs do out := (join out (← value f hint)).getD .any
    return .filling out
  | .function key captured =>
    let held ← captured.mapM fun c => do match (← get).vars.lookup c with | some (.plain t) => return t | _ => bad s!"{key} holds {c}"; return .any
    modify fun s => { s with made := (key, captured.zip held) :: s.made }
    let (g, r) := signature key
    return .plain (.function (g.drop (if (titleOf key).startsWith "λ" then 1 else 0)) r)
  | .apply f fs => match (← value f) with
    | .function g r => all fs g "apply"; return .plain r
    | t => bad s!"apply of {Ty.show t}"; return .plain .any
  | .kept k v => let t := (signature k).2; fit v t; return .plain t
  | .put _ f _ => bad s!"PUT {f}"; return .plain .any
  | .shared k => bad s!"shared {k}"; return .plain .any
  | .share k _ => bad s!"share {k}"; return .plain .any
  | .tried _ _ _ => bad "tried"; return .plain .any
  | .sifts _ _ _ => bad "sifts"; return .plain .any
  | .other w => bad s!"other {w}"; return .plain .any
end
def doors : List String := ["declared (Environment, Declaration, bool)", "inductive_declared (", "quotients_declared (", "refused (", "apply (", "pi (", "lambda (", "let_in (", "projection (", "constant (", "free (", "bound (", "universe (", "checker (", "entered (", "hypothesis (", "arguments (", "bound_from (", "numeral (", "large (", "shortcut_fixed (", "named_id (", "PROP ()", "TYPE_LEVEL ()", "FOR_M ()", "FOR_N ()", "INT_CASES ()", "bound_function (", "Numbers (", "+= (list<Bridge>", "+= (list<BoundFunction>"]
def isDoor (k : String) : Bool := doors.any (·.isPrefixOf (titleOf k))
structure Found where
  key : String
  held : List (String × Ty)
  vars : List (String × Kind)
  errors : List String
def study (key : String) (held : List (String × Ty)) : Option (Found × List (String × List (String × Ty)) × List String) := do
  let f ← exported.function key
  let (g, r) := signature key
  let closure := (titleOf key).startsWith "λ"
  let g := if closure then g.drop 1 else g
  let names := (match f with | ⟨_, ps, _⟩ => ps)
  return ((fun (_, s) => (⟨key, held, s.vars, s.errors⟩, s.made, callees f.body)) <| ((do
    if names.length != g.length then bad s!"{names.length} parameters for {g.length}"
    let body := match f.body with | .block fs => (match fs.getLast? with | some (.name n) => if (fills f.body).contains n then .block fs.dropLast else f.body | _ => f.body) | b => b
    let whole := (toString (repr body)).length == (toString (repr f.body)).length
    -- twice, as a later statement may widen a variable
    let go : M Unit := if whole then (if filling key then do (match (← kind f.body r) with | .filling t => unless Ty.list t == r do bad "other items" | _ => bad "fills nothing") else fit f.body r) else discard (value body)
    go; modify fun s => { s with errors := [] }; go
    if !whole then do
      let last := match f.body with | .block fs => (match fs.getLast? with | some (.name n) => n | _ => "") | _ => ""
      match (← get).vars.lookup last with
        | some (.filling t) => unless (Ty.list t) == r do bad s!"gives list<{Ty.show t}>"
        | _ => bad "gives no list" : M Unit).run { vars := (names.zip g).map (fun (a, b) => (a, .plain b)) ++ held.map (fun (a, b) => (a, .plain b)), filled := fills f.body }))
partial def walk (seen : List Found) : List (String × List (String × Ty)) → List Found
  | [] => seen
  | (k, held) :: more => if isDoor k || addsTo k || seen.any (·.key == k) then walk seen more else match study k held with
    | none => walk seen more
    | some (one, made, called) => walk (one :: seen) (made ++ ((called.eraseDups.filter fun c => !(made.any (·.1 == c))).map (·, [])) ++ more)
def roots : List String := exported.functions.map (·.key) |>.filter fun k => ["λ (fn λ, text, Term) -> bool", "equality_declared (Environment)", "false_elim_declared (Environment)", "no_is_not_yes_declared (Environment)", "bool_cases_declared (Environment)", "negated_declared (Environment)", "count_declared (Environment)", "int_declared (Environment)", "fixing_proof (Building"].any (·.isPrefixOf (titleOf k))
def found : List Found := walk [] (roots.map (·, []))
/-- The parts of a function that are typed by the rules, where others of it are not: which of its forms, from one to before another, and what its variables hold where they begin. -/
structure Stretches where
  function : String
  ranges : List (Nat × Nat)
  held : List (String × Ty)
def building : Ty := (records.lookup "Building").getD .any
def stretches : List Stretches := [
  ⟨"count_declared (Environment", [(10, 100)], [("e", .atom "Environment"), ("header", term), ("zero_case", written), ("successor_case", written), ("facts", .any), ("b", building), ("count", term), ("zero", term), ("truths", .atom "Literals")]⟩,
  ⟨"int_declared (Environment", [(8, 38), (40, 100)], [("e", .atom "Environment"), ("header", term), ("count", term), ("cases", .list written), ("facts", .any), ("b", building), ("int", term), ("truth", term), ("zero", term)]⟩,
  ⟨"logic_declared (Environment", [(0, 7)], [("e", .atom "Environment")]⟩]
def setIn (forms : List Form) : List String := forms.filterMap fun | .set name _ => some name | _ => none
/-- The function these are of, their forms, and what is held where they begin, by the variables' whole names. -/
def Stretches.found (one : Stretches) : Option (Function × List (List Form) × List (String × Ty)) := do
  let function ← exported.functions.find? fun f => one.function.isPrefixOf (titleOf f.key)
  let .block forms := function.body | none
  let names := function.parameters ++ setIn forms
  return (function, one.ranges.map fun (start, stop) => (forms.take stop).drop start, one.held.filterMap fun (name, of) => (names.find? (withoutPlaces · == name)).map (·, of))
def Stretches.study (one : Stretches) : Option (List (String × Kind) × List String) := do
  let (_, parts, held) ← one.found
  let state := (do
    let go : M Unit := discard ((parts.flatten).mapM (value ·))
    go; modify (fun s => { s with errors := [] }); go : M Unit).run { vars := held.map fun (name, of) => (name, .plain of), filled := parts.flatten.flatMap fills }
  return (state.2.vars, state.2.errors)
def report : IO Unit := do
  for one in stretches do
    IO.println s!"{one.function}: {(one.found.map fun found => (found.2.1.map List.length, found.2.2.length)).getD default}"
    if let some (_, errors) := one.study then for error in errors do IO.println ("    " ++ error)
  let all := found
  IO.println s!"{all.length} functions, {(all.filter (·.errors.isEmpty)).length} typed"
  for f in all do unless f.errors.isEmpty do IO.println (titleOf f.key ++ "\n    " ++ "\n    ".intercalate (f.errors.eraseDups.map fun e => String.ofList (e.toList.take 260)))
end Language.Infer
