from edit import edits
import re
p="wasm/decoded.lean"
s=open(p).read()
a=s.index("def inForms (key"); b=s.index("/-- What a list's name says")
s=s[:a]+'''def inForms (key : String) : String := match headed (withoutPlaces key) with
  | some (word, takes, gives) => shared word takes gives
  | none => withoutPlaces key
def inModule (name : String) : String := match headed (withoutPlaces name) with
  | some (word, takes, gives) => shared word (takes.map fun p => ((parted " = " ((parted ": " p).getLast!)).head!)) gives
  | none => match (withoutPlaces name).splitOn ": " with
    | [word, gives] => shared word [] gives
    | _ => name

'''+s[b:]
s=s.replace('''/-- A function's name with its parameters' types''','''/-- A text parted where this stands outside all brackets; an arrow's `>` closes none. -/
def parted (between text : String) : List String :=
  let rec go (fuel depth : Nat) (part : List Char) (left : List Char) : List String := match fuel, left with
    | 0, _ | _, [] => [String.ofList part.reverse]
    | fuel + 1, c :: rest =>
      if depth = 0 ∧ between.toList.isPrefixOf left then String.ofList part.reverse :: go fuel 0 [] (left.drop between.length)
      else if c = '-' ∧ rest.head? = some '>' then go fuel depth ('>' :: '-' :: part) rest.tail
      else go fuel (if c = '(' ∨ c = '<' then depth + 1 else if c = ')' ∨ c = '>' then depth - 1 else depth) (c :: part) rest
  go (text.length + 1) 0 [] text.toList
/-- A function's word, its parameters and what it gives, `ø` for nothing. The word ends where the first parenthesis starts. -/
def headed (name : String) : Option (String × List String × String) := match name.splitOn "(" with
  | word :: (_ :: _) =>
    let rest := name.toList.drop word.length
    match parted " → " ((String.ofList rest).replace " -> " " → ") with
    | [_] => some (word.trimAscii.toString, inner rest, "ø")
    | takes :: _ => some (word.trimAscii.toString, inner (rest.take takes.length), String.ofList (rest.drop (takes.length + (if (rest.drop takes.length).take 4 = " -> ".toList then 4 else 3))))
    | [] => none
  | _ => none
where inner (all : List Char) : List String := let inside := String.ofList (all.drop 1).dropLast; if inside.isEmpty then [] else parted ", " inside
/-- A function's name as both spell it. -/
def shared (word : String) (takes : List String) (gives : String) : String := s!"{word}({", ".intercalate takes}){if gives = "ø" then "" else s!" → {gives}"}"
/-- A function's name with its parameters' types''',1)
open(p,"w").write(s)
edits(p,
('''  | name => match itemsNamed name with
    | some item => (typeNamed''','''  | name => if name.startsWith "(" then some (.function name) else match itemsNamed name with
    | some item => (typeNamed'''),
('''def typesNamed (shared : String) : List String := match shared.splitOn "(" with
  | [_, rest] => match rest.splitOn ")" with
    | [inside, gives] => (if inside.isEmpty then [] else inside.splitOn ", ") ++ [(gives.dropPrefix " → ").toString]
    | _ => []
  | _ => match''','''def typesNamed (shared : String) : List String := match headed shared with
  | some (_, takes, gives) => takes ++ [gives]
  | none => match'''),
('''  let [_, rest] := shared.splitOn "(" | none
  let [inside, gives] := rest.splitOn ")" | none
  let takes ← if inside.isEmpty then some [] else (inside.splitOn ", ").mapM named
  let gives ← named ((gives.dropPrefix " → ").toString)
''','''  let (_, takes, gives) ← headed shared
  let takes ← takes.mapM named
  let gives ← named gives
'''),
('''| "" => some .nothing''','''| "ø" => some .nothing'''),
('''partial def accepted (program : Program) (places : Places) (entries : List Entry) : List Entry :=
  let kept := entries.filter (Entry.right program places entries)
  if kept.length = entries.length then entries else accepted program places kept
''','''partial def accepted (program : Program) (places : Places) (entries : List Entry) : Places × List Entry :=
  let kept := entries.filter (Entry.right program places entries)
  let closures := places.closures.filter fun (key, made) => made.right program places entries key
  if kept.length = entries.length ∧ closures.length = places.closures.length then (places, entries) else accepted program { places with closures } kept

/-- The first of this in some code or in the code inside it. -/
partial def seek (found : List instr → Option α) : List instr → Option α
  | [] => none
  | i :: rest => found (i :: rest) <|> (match i with | .IF _ one other => seek found one <|> seek found other | .BLOCK _ inside | .LOOP _ inside => seek found inside | _ => none) <|> seek found rest
/-- The global that says where a module's functions start in the table. -/
def baseOfTable (m : module_) : Option globalidx := m.funcs.findSome? fun f => seek (fun | .GLOBAL_GET x :: .CONST (.I32 _) :: .BINOP (.inn .I32) (.int .ADD) :: _ => some x | _ => none) f.body
/-- What a module puts into its table. -/
def tabledOf (m : module_) : List funcidx := (m.elems.flatMap (·.init)).filterMap fun | [.REF_FUNC x] => some x | _ => none
/-- The struct a function's value is: its place in the table and what it keeps. -/
def closingOf (m : module_) : Option typeidx := (m.types.flatMap fun ⟨.REC members⟩ => members).findIdx? (fun
  | .SUB _ _ (.STRUCT [.mk _ (.valtype (.numtype (.inn .I32))), .mk _ (.valtype (.reftype (.REF _ .ANY)))]) => true | _ => false) |>.map UInt32.ofNat
'''),
('''    | none => if cases.any (·.enum = name) then (rootOf''','''    | none => if name.startsWith "(" then (closingOf m).map fun place => (.function name, struct place) else if cases.any (·.enum = name) then (rootOf'''),
)
