/- The functions of a real module as Lean definitions: WasmPi's reader decodes the bytes, and each function whose code the
   checker reads as its forms' is quoted as a term the kernel checks. -/
import WasmPi.Binary.Modules
import WasmPi.Execution.Configurations
import computed
import keys
import modules_joined
open Lean Wasm
syntax "quotes " ident* : command
macro_rules | `(quotes $names*) => do
  let all ← names.mapM fun name => `(deriving instance ToExpr for $name)
  return mkNullNode all
instance : ToExpr ByteArray where
  toTypeExpr := mkConst ``ByteArray
  toExpr bytes := mkApp (mkConst ``ByteArray.mk) (toExpr bytes.data)
quotes Inn Fnn Null Mut Final numtype vectype consttype absheaptype packtype lanetype typevar Jnn numval
deriving instance ToExpr for typeuse, deftype, rectype, subtype, comptype, fieldtype, storagetype, valtype, reftype, heaptype
quotes sz sx iunop funop unop ibinop fbinop binop itestop irelop frelop relop cvtop zero half memarg blocktype catch_ limits
/- a pair with a word goes by the word -/
instance (priority := low) : Hashable (String × α) := ⟨(hash ·.1)⟩
/-- The items of a list, each once, where it first stands. -/
def once_each [BEq α] [Hashable α] (items : List α) : List α :=
  (items.foldl (init := (({} : Std.HashSet α), [])) fun (seen, kept) one => if seen.contains one then (seen, kept) else (seen.insert one, one :: kept)).2.reverse
/-- A proof of a decidable fact, for the kernel to decide. -/
def decided (statement : Expr) (instance_ : Expr) : Expr := mkApp3 (mkConst ``of_decide_eq_true) statement instance_ (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
def smaller (size : sz) (i : Inn) : Expr :=
  let one := mkApp (mkConst ``sz.toNat) (toExpr size)
  let whole := mkApp (mkConst ``size_) (mkApp (mkConst ``numtype.inn) (toExpr i))
  decided (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) one whole) (mkApp2 (mkConst ``Nat.decLt) one whole)
instance {nt} : ToExpr (loadop nt) where
  toTypeExpr := mkApp (mkConst ``loadop) (toExpr nt)
  toExpr | .mk (i := i) size sign _ => mkApp4 (mkConst ``loadop.mk) (toExpr i) (toExpr size) (toExpr sign) (smaller size i)
instance {nt} : ToExpr (storeop nt) where
  toTypeExpr := mkApp (mkConst ``storeop) (toExpr nt)
  toExpr | .mk (i := i) size _ => mkApp3 (mkConst ``storeop.mk) (toExpr i) (toExpr size) (smaller size i)
def syntactic (type test : Name) (value : Expr) : Expr :=
  let predicate := .lam `x (mkConst type) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst test) (.bvar 0)) (mkConst ``true)) .default
  mkApp4 (mkConst ``Subtype.mk [1]) (mkConst type) predicate value (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
instance : ToExpr synreftype := { toTypeExpr := mkConst ``synreftype, toExpr x := syntactic ``reftype ``reftype.isSyntactic (toExpr x.1) }
instance : ToExpr syntypeuse := { toTypeExpr := mkConst ``syntypeuse, toExpr x := syntactic ``typeuse ``typeuse.isSyntactic (toExpr x.1) }
/- vectors and what stands only in a running program are never written: a term of a missing name, which the kernel refuses -/
syntax "missing " ident* : command
macro_rules | `(missing $names*) => do
  let all ← names.mapM fun (name : Ident) => `(instance : ToExpr $name := { toTypeExpr := mkConst $(quote (`Wasm ++ name.getId)), toExpr _ := mkConst `not_written })
  return mkNullNode all
missing vloadop shape frame vvunop vvbinop vvternop vvtestop vunop vbinop vternop vtestop vrelop vshiftop vswizzlop vextunop vextbinop vextternop vcvtop ref_
/- an instruction quoted constructor by constructor; `deriving` stops at the proof `VEXTRACT_LANE` holds -/
open Elab Command in
elab "quote_instructions" : command => do
  let .inductInfo info ← getConstInfo ``instr | return
  let cases ← (info.ctors.filter (· != ``instr.VEXTRACT_LANE)).toArray.mapM fun constructor => do
    let .ctorInfo c ← getConstInfo constructor | unreachable!
    let fields := (Array.range c.numFields).map fun i => mkIdent (.mkSimple s!"field{i}")
    `(Parser.Term.matchAltExpr| | $(mkIdent constructor) $fields* => mkAppN (mkConst $(quote constructor)) #[$[toExpr $fields],*])
  elabCommand (← `(partial def $(mkIdent `quoted) (instruction : instr) : Expr :=
    haveI : ToExpr instr := { toTypeExpr := mkConst ``instr, toExpr := $(mkIdent `quoted) }
    match instruction with $cases:matchAlt* | _ => mkConst `not_written))
quote_instructions
instance : ToExpr instr := { toTypeExpr := mkConst ``instr, toExpr := quoted }
quotes local_ func


quotes Language.Wasm.Ty Language.Wasm.Signature Language.Wasm.Shape Language.Wasm.Class Language.Wasm.Literal Language.Wasm.Prebuilt Language.Wasm.Listing Language.Wasm.Closure Language.Wasm.Kind

namespace Language.Wasm
open Language.Forms (Program Case)

/-- The names a module gives its functions, by their places: the custom section "name", its part 1. -/
partial def functionNames (bytes : ByteArray) : List (Nat × String) :=
  let rec leb (at_ : Nat) (shift value : Nat := 0) : Nat × Nat :=
    let byte := bytes[at_]!.toNat
    if byte < 128 then (value + byte <<< shift, at_ + 1) else leb (at_ + 1) (shift + 7) (value + (byte - 128) <<< shift)
  let text (at_ : Nat) : String × Nat := let (size, at_) := leb at_; (String.fromUTF8! (bytes.extract at_ (at_ + size)), at_ + size)
  let rec named (count at_ : Nat) : List (Nat × String) :=
    if count = 0 then [] else let (place, at_) := leb at_; let (name, at_) := text at_; (place, name) :: named (count - 1) at_
  let rec parts (at_ stop : Nat) : List (Nat × String) :=
    if at_ ≥ stop then [] else let (size, inside) := leb (at_ + 1)
      if bytes[at_]! = 1 then let (count, first) := leb inside; named count first else parts (inside + size) stop
  let rec sections (at_ : Nat) : List (Nat × String) :=
    if at_ ≥ bytes.size then [] else let (size, inside) := leb (at_ + 1)
      let custom := bytes[at_]! = 0 && (text inside).1 = "name"
      if custom then parts (text inside).2 (inside + size) else sections (inside + size)
  sections 8

/-- A text parted where this stands outside all brackets; an arrow's `>` closes none. -/
def parted (between text : String) : List String :=
  let rec go (fuel depth : Nat) (part : List Char) (left : List Char) : List String := match fuel, left with
    | 0, _ | _, [] => [String.ofList part.reverse]
    | fuel + 1, c :: rest =>
      if depth = 0 ∧ between.toList.isPrefixOf left then String.ofList part.reverse :: go fuel 0 [] (left.drop between.length)
      else if c = '-' ∧ rest.head? = some '>' then go fuel depth ('>' :: '-' :: part) rest.tail
      else go fuel (if c = '(' ∨ c = '<' then depth + 1 else if c = ')' ∨ c = '>' then depth - 1 else depth) (c :: part) rest
  go (text.length + 1) 0 [] text.toList
/-- A text before its last parenthesis and what stands in that: the parameters of `narrowed(char: text where #it == 1)(text, text)`. -/
def lastOf (text : String) : String × String :=
  let rec go (depth : Nat) (inside : List Char) : List Char → List Char × List Char
    | ')' :: rest => go (depth + 1) (')' :: inside) rest
    | '(' :: rest => if depth ≤ 1 then (rest.reverse, inside.dropLast) else go (depth - 1) ('(' :: inside) rest
    | c :: rest => go depth (c :: inside) rest
    | [] => ([], inside)
  let (before, inside) := go 0 [] text.trimAscii.toString.toList.reverse
  (String.ofList before, String.ofList inside)
/-- A function's word, its parameters and what it gives, `ø` for nothing; `TERMS: map<text, (Node) -> Term>` is no function but a variable, `char: text where #it == 1 holds(text)` one. -/
def headed (name : String) : Option (String × List String × String) := if ¬ ((parted ": " name).head!.contains '(' || (name.splitOn "(").head!.trimAscii.toString.endsWith " holds") then none else match (name.replace " → " " -> ").splitOn "(" with
  | word :: first :: more =>
    let rest := "(" ++ "(".intercalate (first :: more)
    match parted " -> " rest with
    | takes :: gives =>
      let (before, inside) := lastOf takes
      some ((word ++ before).trimAscii.toString, if inside.isEmpty then [] else parted ", " inside, if gives.isEmpty then "ø" else " -> ".intercalate gives)
    | [] => none
  | _ => none
/-- A function's name as both spell it. -/
def shared (word : String) (takes : List String) (gives : String) : String := s!"{word}({", ".intercalate takes}){if gives = "ø" then "" else s!" → {gives}"}"
/-- What a list's name says of its items: `list<int>` is a list of `int`. -/
def itemsNamed (name : String) : Option String := if name.startsWith "list<" && name.endsWith ">" then some ((name.drop 5).dropEnd 1).toString else none
/-- The type a value of which may be missing: `((Node) -> text)?` is `(Node) -> text`, while `(Node) -> text?` is a function. -/
def optionalNamed (name : String) : Option String := if name.endsWith "?" && (parted " -> " (name.replace " → " " -> ")).length = 1 then
    let held := (name.dropEnd 1).toString
    some (if held.startsWith "(" then ((held.drop 1).dropEnd 1).toString else held)
  else none
/-- The type whose values a condition picks: `char: text where #it == 1` is a `text`. -/
def pickedFrom (name : String) : Option String := if name.startsWith "(" then none else match parted " where " name with
  | held :: _ :: _ => (parted ": " held).getLast?
  | _ => none
/-- A name without the lines that tell types of one name apart: `list<Own>` for `list<Own (line 26 of lean.wax)>`. -/
def withoutLines (name : String) : String := match name.splitOn " (line " with
  | first :: others => first ++ String.join (others.map fun one => (one.dropWhile (· != ')')).toString.drop 1 |>.toString)
  | [] => name
/-- A name without the conditions and lines in it, which the forms and the module spell in ways of their own: `char: text where` for `char: text where #it == 1`. -/
def unconditioned (name : String) : String :=
  let rec skipped (depth : Nat) : List Char → List Char
    | [] => []
    | c :: rest => if depth = 0 ∧ (c = ')' ∨ c = '>' ∨ c = ',' ∨ c = '-' ∧ rest.head? = some '>') then c :: rest
      else skipped (if c = '(' ∨ c = '<' then depth + 1 else if c = ')' ∨ c = '>' then depth - 1 else depth) rest
  match (withoutLines name).splitOn " where " with
  | first :: conditions => first ++ String.join (conditions.map fun one => " where " ++ String.ofList (skipped 0 one.toList))
  | [] => name
/-- The same type as the module's names have it: `list<char>` for `list<char: text where #it == 1>`, `function` for that of one function, `fn λ<int>`. -/
partial def classNamed (name : String) : String := if name.startsWith "fn " then "function" else if (name.splitOn " where ").length = 1 && (name.splitOn "fn ").length = 1 then name else match itemsNamed name with
  | some item => s!"list<{classNamed item}>"
  | none => if name.startsWith "(" then match headed name with
      | some (_, takes, gives) => s!"({", ".intercalate (takes.map classNamed)}) -> {classNamed gives}"
      | none => name
    else if (pickedFrom name).isSome then (parted ": " name).head! else name
/-- A function's name with its parameters' types and its result's, as both spellings share it: the forms' `50#1 factorial
    (int) -> int` and the module's `factorial(n: int) → int`. -/
def inForms (key : String) : String := match headed (withoutPlaces key) with
  | some ("λ", _, _) => withoutPlaces key
  | some (word, takes, gives) => shared word (takes.map classNamed) (classNamed gives)
  | none => withoutPlaces key
/-- A list that is only read as one that is written as well. -/
def Ty.owned : Ty → Ty | .seen item => .list (.optional item) | type => type
/-- A kind of function by the types it takes and gives. -/
def kindNamed (name : String) : String := classNamed (withoutPlaces name)
/-- A function's name in a module as the forms write one, its types with their places. -/
def placedInModule (name : String) : String := match headed name with
  | some (word, takes, gives) => shared word (takes.map fun p => ((parted " = " ((parted ": " p).getLast!)).head!)) gives
  | none => match parted ": " name with
    | [word, gives] => shared word [] gives
    | _ => name
def inModule (name : String) : String := withoutPlaces (placedInModule name)

/-- Whether a type's name may be a pattern's, a form such as `Call`: what it names is a Node. The `words` are the program's own types', of which none is one. -/
def namesPattern (words : List String) (cases : List α) (enum : α → String) (name : String) : Bool := !words.contains (withoutPlaces name) && name.front.isUpper && (withoutPlaces name).all (fun c => c.isAlphanum || c == '_') && cases.any (enum · = "Node")
/-- Of several types of one word all but the first say in their own words where they stand: `Bound (line 67 of linear.wax)` is what other names call
    `Bound 185 67:7`. Whether this word is that of the type a name names. -/
def wordNames (name : String) : String → Bool := match name.splitOn " " with
  | [plain, _, place] => let standing := s!"{plain} (line {(place.splitOn ":").head!} of "; fun word => word = name || word.startsWith standing
  | _ => (· = name)
/-- A name with the types that say in their own words where they stand named so: `list<Bound (line 67 of linear.wax)>` for `list<Bound 185 67:7>`. -/
def asWorded (words : List String) : String → String :=
  let standing : Std.HashMap String String := .ofList <| words.filterMap fun word => match word.splitOn " (line " with
    | [plain, place] => some (s!"{plain} {(place.splitOn " ").head!}", s!" (line {place}")
    | _ => none
  let rec told : List String → List String
    | name :: file :: place :: rest => match place.splitOn ":" with
      | line :: column :: more => match if file.isNat && more.isEmpty then standing[s!"{name.takeEndWhile fun c => c.isAlphanum || c = '_'} {line}"]? else none with
        | some words => (name ++ words ++ (column.dropWhile Char.isDigit).toString) :: told rest
        | none => name :: told (file :: place :: rest)
      | _ => name :: told (file :: place :: rest)
    | rest => rest
  fun name => if standing.isEmpty then name else " ".intercalate (told (name.splitOn " "))
/-- A name with only the line of each type that says where it stands: `list<Given 366>` for `list<Given 53 366:7>` and for `list<Given (line 366 of laws.wax)>`. -/
def lined (name : String) : String :=
  let rec told : List String → List String
    | "(line" :: line :: "of" :: file :: rest => (line ++ (file.dropWhile (· != ')')).toString.drop 1) :: told rest
    | file :: place :: rest => match place.splitOn ":" with
      | line :: column :: more => if file.isNat && line.isNat && more.isEmpty then (line ++ (column.dropWhile Char.isDigit).toString) :: told rest else file :: told (place :: rest)
      | _ => file :: told (place :: rest)
    | rest => rest
  " ".intercalate (told (name.splitOn " "))
/-- The cases and classes with their parts' types named so. -/
def parts_worded (cases : List Case) (classes : List Language.Forms.Class) : List Case × List Language.Forms.Class :=
  let worded := asWorded (cases.map (·.enum) ++ classes.map (·.word))
  (cases.map fun one => { one with parts := one.parts.map worded }, classes.map fun one => { one with parts := one.parts.map worded })
/-- Whether several types have this word. -/
def severalOf (words : List String) (word : String) : Bool := words.any (·.startsWith s!"{word} (line ")
/-- The enum or the class of this name, by the cases' names and enums and the classes' own words: with its place where the tables have it so; else, of an
    enum and a class of one name, the enum where its cases stand in the file the place says. -/
def declaredNamed (cases : List α) (case : α → String × String) (class_of : (String → Bool) → Option String) (name : String) : Option Ty :=
  let plain := withoutPlaces name
  let file := ((name.drop plain.length).trimAscii.toString.splitOn " ").head!
  let enum (name inside : String) := let names := wordNames name; (cases.find? fun one => names (case one).2 ∧ (case one).1.startsWith inside).map fun one => Ty.enum (case one).2
  let record (name : String) := (class_of (wordNames name)).map Ty.record
  let within := if (name.splitOn "(line ").length = 1 then none else let one := lined name; (class_of (lined · = one)).map Ty.record
  enum name "" <|> record name <|> within <|> if plain = name then none else enum plain s!"{file}#" <|> record plain <|> enum plain ""
/-- A type by its name, an enum's or a class's where the module's tables have it: with its place where they do, else without; `fn 56#631 λ<int>` the one of the program's `functions`
    whose key begins with `56#631 λ`. The checker reads every use of what is guessed here. -/
partial def typeNamed (functions words : List String) (cases : List (String × Shape)) (classes : List (String × Class)) : String → Option Ty
  | "int" | "nat" | "i64" => some .int | "codepoint" | "i32" => some .narrow | "bool" => some .truth | "text" | "char" => some .text | "ø" => some .nothing | "never" => some .never
  | "any" => some .any | "number" => some .any | "float" => some .unsaid
  | name => if let some whole := pickedFrom name then typeNamed functions words cases classes whole else if let some held := optionalNamed name then (typeNamed functions words cases classes held).map Ty.maybe else if name.startsWith "(" then some (.function (kindNamed name)) else match itemsNamed name with
    | some item => (typeNamed functions words cases classes item).map (Ty.list · |>.viewed)
    | none => match name.dropPrefix? "fn " with
      | some one => (functions.find? (·.startsWith s!"{(one.toString.splitOn "<").head!} (")).map .inner
      | none => (if ["index", "position"].contains (withoutPlaces name) then some .int else declaredNamed cases (fun one => (one.1, one.2.enum)) (fun names => (classes.find? (names ·.1)).map (·.1)) name) <|> if namesPattern words cases (·.2.enum) name then some (.enum "Node") else none
/-- The types in a function's name, its result's last. -/
def typesNamed (shared : String) : List String := match headed shared with
  | some (_, takes, gives) => takes ++ [gives]
  | none => match shared.splitOn " " with | [_, list] => [list] | _ => []
def signatureNamed (named : String → Option Ty) (place : Nat) (key : String) (written : String → Bool := fun _ => false) (parameters : List String := []) : Option Signature := do
  let (_, takes, gives) ← headed key
  let takes := (← takes.mapM named).mapIdx fun i type => if written (parameters.getD i "") then type.owned else type
  let gives := (← named gives)
  let gives := if written key then gives.owned else gives
  return ⟨UInt32.ofNat place, takes, gives⟩

def Row.word : Row → String
  | .below => "carried_below(int, int) → bool" | .not_above => "carried_not_above(int, int) → bool" | .above => "carried_above(int, int) → bool"
  | .not_below => "carried_not_below(int, int) → bool" | .sum => "carried_sum(int, int) → int" | .difference => "carried_difference(int, int) → int"
  | .product => "carried_product(int, int) → int" | .quotient => "carried_quotient(int, int) → int" | .remainder => "carried_remainder(int, int) → int"
  | .both => "carried_and(int, int) → int" | .either => "carried_or(int, int) → int" | .differing => "carried_xor(int, int) → int"
  | .shift_left => "carried_shifted(int, int) → int" | .shift_right => "carried_shifted_right(int, int) → int"

/-- A program's functions by their keys, and with some entries what the reader looks up: as `looked`, through tables. -/
def tables (program : Program) : List Entry → Looked :=
  let functions : Std.HashMap String Language.Forms.Function := program.functions.foldl (init := {}) fun there f => there.insertIfNew f.key f
  let grouped {κ : Type} [BEq κ] [Hashable κ] (key_of : Entry → κ) (entries : List Entry) : Std.HashMap κ (List Entry) :=
    entries.foldr (init := {}) fun one there => there.insert (key_of one) (one :: there.getD (key_of one) [])
  fun entries =>
    let named := grouped (·.1) entries
    let handed := grouped Entry.place_number (named.getD handing [])
    ⟨(functions[·]?), (named.getD · []), (handed.getD · [])⟩
/-- The functions the checker accepts, each calling only ones it accepts. -/
partial def accepted (tables : List Entry → Looked) (places : Places) (entries : List Entry) : Places × List Entry :=
  let look := tables entries
  let kept := entries.filter (look.entry_right places)
  let closures := places.closures.filter fun (key, made) => look.closure_right places key made
  if kept.length = entries.length ∧ closures.items.length = places.closures.items.length then
    ({ places with built := places.built.filter fun | (.function key, _) => (closures.lookup key).isSome | _ => true }, entries)
  else accepted tables { places with closures } kept

/-- What is found from each place on in some code and in the code inside it. -/
partial def everywhere (found : List instr → Option α) : List instr → List α
  | [] => []
  | i :: rest => (found (i :: rest)).toList ++ (match i with
    | .IF _ one other => everywhere found one ++ everywhere found other
    | .BLOCK _ inside | .LOOP _ inside | .TRY_TABLE _ _ inside => everywhere found inside
    | _ => []) ++ everywhere found rest
/-- The place in the one table of what stands so far on from where this global says a part of it begins. -/
def placeFrom (bases : List (globalidx × Nat)) (start : globalidx) (n : u32) : Nat := (bases.lookup start).getD 0 + n.toBitVec.toNat
/-- The globals a module's start fills with functions that keep nothing, each with its place in the table. -/
def functionsBuilt (bases : List (globalidx × Nat)) (m : module_) : List (Nat × globalidx) := m.funcs.flatMap fun f => everywhere
  (fun | .GLOBAL_GET start :: .CONST (.I32 n) :: .BINOP (.inn .I32) (.int .ADD) :: .REF_NULL _ :: .STRUCT_NEW _ :: .GLOBAL_SET x :: _ => some (placeFrom bases start n, x) | _ => none) f.body
/-- The place in the table that a function's value is made of, here or by the start. -/
def slotMade (bases : List (globalidx × Nat)) (built : List (Nat × globalidx)) : List instr → Option Nat
  | .GLOBAL_GET start :: .CONST (.I32 n) :: .BINOP (.inn .I32) (.int .ADD) :: _ => some (placeFrom bases start n)
  | .GLOBAL_GET x :: _ => (built.find? (·.2 = x)).map (·.1)
  | _ => none
/-- The functions that may run where these are called: those their code calls by name, and those it makes a value of, by what stands in the table. -/
partial def reached (body : funcidx → Option func) (slot : List instr → Option Nat) (tabled : List funcidx) (there : List funcidx) : List funcidx → List funcidx
  | [] => there
  | x :: rest => if there.contains x then reached body slot tabled there rest else
    let code := ((body x).map (·.body)).getD []
    reached body slot tabled (x :: there) (everywhere (fun | .CALL x :: _ | .RETURN_CALL x :: _ => some x | code => (slot code).bind (tabled[·]?)) code ++ rest)
/-- The ones among all that are marked so. -/
def standing (among : List Bool) (entries : List α) : List α := (among.zip entries).filterMap fun (stands, entry) => if stands then some entry else none

/-- The first of this in some code or in the code inside it. -/
partial def seek (found : List instr → Option α) : List instr → Option α
  | [] => none
  | i :: rest => found (i :: rest) <|> (match i with | .IF _ one other => seek found one <|> seek found other | .BLOCK _ inside | .LOOP _ inside | .TRY_TABLE _ _ inside => seek found inside | _ => none) <|> seek found rest
/-- The global that says where a module's functions start in the table. -/
def baseOfTable (m : module_) : Option globalidx := m.funcs.findSome? fun f => seek (fun | .GLOBAL_GET x :: .CONST (.I32 _) :: .BINOP (.inn .I32) (.int .ADD) :: _ => some x | _ => none) f.body
/-- The texts the module's code makes where it reads them, each the whole of a data segment, with the struct a text is, its bytes' array and that segment. -/
partial def literalsOf (m : module_) : List (String × Listing × dataidx) := (m.funcs.flatMap fun f => made f.body).eraseDups
where made : List instr → List (String × Listing × dataidx)
  | [] => []
  | i :: rest => (match i :: rest with
    | .ARRAY_NEW_DATA items data :: .CONST _ :: .CONST (.I32 size) :: .CONST _ :: .STRUCT_NEW place :: _ => match (m.datas[data.toNat]?).bind fun d => if d.bytes.length = size.toNat then String.fromUTF8? ⟨d.bytes.toArray⟩ else none with | some t => [(t, ⟨place, items⟩, data)] | none => []
    | .IF _ one other :: _ => made one ++ made other
    | .BLOCK _ inside :: _ | .LOOP _ inside :: _ | .TRY_TABLE _ _ inside :: _ => made inside
    | _ => []) ++ made rest
/-- Every form inside a form, then the form itself: in the order they run. -/
partial def formsIn (form : Language.Forms.Form) : List Language.Forms.Form := List.flatMap formsIn (match form with
  | .block forms | .call _ forms | .prim _ forms | .case _ forms | .record _ _ forms | .listed forms => forms
  | .choose condition yes no => [condition, yes, no]
  | .loop condition body | .count _ condition body => [condition, body]
  | .fits subject _ results | .sifts subject _ results => subject :: results
  | .apply function arguments => function :: arguments
  | .set _ value | .give value | .get value _ | .share _ value | .kept _ value => [value]
  | .put subject _ value => [subject, value]
  | .tried body _ handler => [body, handler]
  | _ => []) ++ [form]
/-- Where a program writes anything: its own statements, then each function's body. -/
def bodiesOf (program : Program) : List Language.Forms.Form := program.statements ++ program.functions.map (·.body)
/-- All a program writes, its own statements and in its functions. -/
def writtenOf (program : Program) : List Language.Forms.Form := (bodiesOf program).flatMap formsIn
/-- What names say of types, as the program spells them: of parameters, of fields by their class, and what is first written to each variable. -/
structure TypesTold where
  given : Std.HashMap String String
  fields : Std.HashMap String (List (String × String))
  first : Std.HashMap String Language.Forms.Form
def spelledIn (program : Program) (classes : List Language.Forms.Class) (forms : List Language.Forms.Form) : TypesTold where
  given := .ofList (program.functions.flatMap fun f => match headed f.key with | some (_, takes, _) => f.parameters.zip takes | none => [])
  fields := .ofList (classes.map fun one => (withoutPlaces one.word, one.fields.zip one.parts))
  first := .ofList (forms.filterMap fun | .set key value | .share key value => some (key, value) | _ => none).reverse
/-- A class by a type of its instances, or of none. -/
def presentNamed (type : String) : String := withoutPlaces ((optionalNamed type).getD type)
/-- The type a form is of, where names say it. -/
def TypesTold.type (told : TypesTold) : Nat → Language.Forms.Form → Option String
  | 0, _ => none
  | depth + 1, form => match form with
    | .name key | .shared key => told.given[key]? <|> (told.first[key]?).bind (told.type depth)
    | .call key _ => (headed key).map (·.2.2)
    | .record word _ _ => some word
    | .get subject field => do (← told.fields[presentNamed (← told.type depth subject)]?).lookup field
    | .choose _ yes _ | .give yes | .kept _ yes | .set _ yes => told.type depth yes
    | .prim "optional_value" [value] => (told.type depth value).map fun type => (optionalNamed type).getD type
    | .prim operation (subject :: _) => if operation = itemRead ∨ operation = itemPopped then (told.type depth subject).bind itemsNamed else none
    | .block forms => forms.getLast?.bind (told.type depth)
    | _ => none
/-- The names whose lists the program writes: of variables, of fields after their class, or after a dot alone where the class is not known, and of functions for what they give; every other list is only read. -/
partial def writtenLists (program : Program) (classes : List Language.Forms.Class) : Std.HashSet String :=
  let bodies := bodiesOf program
  let told := spelledIn program classes (bodies.flatMap formsIn)
  let field_of (subject : Language.Forms.Form) (field : String) : String := dotted ((told.type 12 subject).map presentNamed) field
  let mark := mark field_of
  let forms := (bodies.flatMap formsIn).filter fun | .prim operation _ => writing.contains operation | .call .. | .set .. | .share .. | .record .. | .put .. => true | _ => false
  let parameters := Std.HashMap.ofList (program.functions.map fun f => (f.key, f.parameters))
  let step (written : Std.HashSet String) : Std.HashSet String :=
    let through := forms.foldl (init := written) fun there form => match form with
      | .prim _ (subject :: _) => mark there subject
      | .call key forms => (((parameters[key]?).getD []).zip forms).foldl (init := there) fun there (name, form) => if there.contains name then mark there form else there
      | .set key value | .share key value => if there.contains key then mark there value else there
      | .record word fields forms => (fields.zip forms).foldl (init := there) fun there (field, form) => if there.contains (dotted word field) then mark there form else there
      | .put subject field value => if there.contains (field_of subject field) then mark there value else there
      | _ => there
    program.functions.foldl (init := through) fun there f => if there.contains f.key then
        (formsIn f.body).foldl (init := mark there f.body) fun there form => match form with | .give value => mark there value | _ => there
      else there
  let rec whole (written : Std.HashSet String) : Std.HashSet String := let more := step written; if more.size = written.size then written else whole more
  whole {}
where
  writing : List String := [itemAdded, itemSet, itemPopped]
  dotted (word : Option String) (field : String) : String := s!"{withoutPlaces (word.getD "")}.{field}"
  mark (field_of : Language.Forms.Form → String → String) (there : Std.HashSet String) : Language.Forms.Form → Std.HashSet String
    | .name key | .shared key => there.insert key
    | .call key _ => there.insert key
    | .get subject field => there.insert (field_of subject field)
    | .choose _ yes no => mark field_of (mark field_of there yes) no
    | .give value | .kept _ value | .set _ value | .prim "optional_value" [value] => mark field_of there value
    | .block forms => (forms.getLast?.map (mark field_of there)).getD there
    | .fits _ _ results | .sifts _ _ results => results.foldl (mark field_of) there
    | .tried body _ handler => mark field_of (mark field_of there body) handler
    | _ => there
/-- The functions a form makes values of, each with the variables it keeps. -/
def closedIn (form : Language.Forms.Form) : List (String × List String) := (formsIn form).flatMap fun
  | .function key names => [(key, names)]
  | _ => []
/-- The functions a form calls, by their keys. -/
def calledIn (form : Language.Forms.Form) : List String := (formsIn form).flatMap fun
  | .call key _ => [key]
  | _ => []
/-- The variables and constants a form reads or writes that every function shares. -/
def sharedIn (form : Language.Forms.Form) : List String := (formsIn form).flatMap fun
  | .shared key | .share key _ | .kept key _ => [key]
  | _ => []
/-- What a function's name says of it as a value: what it is given, what it gives and the types of what it keeps, `λ (fn λ<int>, text) -> bool` a `(text) -> bool` that keeps an int. -/
def closureNamed (key : String) : Option (List String × String × List String) := do
  let (_, takes, gives) ← headed key
  let (own, kept) := match takes with
    | first :: rest => match first.dropPrefix? "fn " with
      | some type => (rest, match type.toString.splitOn "<" with | _ :: kept@(_ :: _) => parted ", " (("<".intercalate kept).dropEnd 1).toString | _ => [])
      | none => (takes, [])
    | [] => ([], [])
  return (own, gives, kept)
/-- The struct that holds one value of a type where it may be missing: one the code both makes and opens. -/
def boxesOf (m : module_) : List (Ty × typeidx) := [(Ty.int, numtype.inn .I64), (.truth, .inn .I32)].filterMap fun (item, held) =>
  let boxes := (m.types.flatMap fun ⟨.REC members⟩ => members).zipIdx.filterMap fun
    | (.SUB _ _ (.STRUCT [.mk _ (.valtype one)]), place) => if one = .numtype held then some (UInt32.ofNat place) else none | _ => none
  let somewhere (here : List instr → Bool) := m.funcs.any fun f => (seek (fun code => if here code then some () else none) f.body).isSome
  (boxes.find? fun box => somewhere (fun | .REF_AS_NON_NULL :: .STRUCT_GET none x 0 :: _ => x = box | _ => false) && somewhere (fun | .STRUCT_NEW x :: _ => x = box | _ => false)).map (item, ·)
/-- What a module puts into its table. -/
def tabledOf (m : module_) : List funcidx := (m.elems.flatMap (·.init)).filterMap fun | [.REF_FUNC x] => some x | _ => none
/-- The struct a function's value is: its place in the table and what it keeps. -/
def closingOf (m : module_) : Option typeidx := (m.types.flatMap fun ⟨.REC members⟩ => members).findIdx? (fun
  | .SUB _ _ (.STRUCT [.mk _ (.valtype (.numtype (.inn .I32))), .mk _ (.valtype (.reftype (.REF _ (.abs .ANY))))]) => true | _ => false) |>.map UInt32.ofNat

/-- How many functions a module is given. -/
def givenTo (m : module_) : Nat := m.imports.countP fun i => match i.externtype_ with | .FUNC _ => true | _ => false
/-- The functions that fill a module's constants before anything else of it runs: its start. One without a start is begun by a function it exports, which may be any. -/
def startsOf (m : module_) : List func := match m.start_ with
  | some start => m.funcs[start.funcidx_.toNat - givenTo m]?.toList
  | none => m.funcs

/-- The globals a module's start fills with its texts: each a stretch of a data segment put into an array and that into a text. One written
    again somewhere is a variable, which only starts as that text. -/
def textsOf (m : module_) : List (String × globalidx) :=
  let datas := (m.datas.map fun data => ByteArray.mk data.bytes.toArray).toArray
  let written := (m.funcs.flatMap fun f => everywhere (fun | .GLOBAL_SET x :: _ => some x | _ => none) f.body).foldl (init := (∅ : Std.HashMap globalidx Nat)) fun counts x => counts.insert x (counts.getD x 0 + 1)
  ((startsOf m).flatMap fun f => stored datas f.body).filter fun (_, x) => written.getD x 0 = 1
where stored (datas : Array ByteArray) : List instr → List (String × globalidx)
  | .CONST (.I32 start) :: .CONST (.I32 size) :: .ARRAY_NEW_DATA _ data :: .CONST _ :: .CONST _ :: .CONST _ :: .STRUCT_NEW _ :: .GLOBAL_SET x :: rest =>
    match datas[data.toNat]?.bind fun bytes => String.fromUTF8? (bytes.extract start.toNat (start.toNat + size.toNat)) with
      | some t => (t, x) :: stored datas rest
      | none => stored datas rest
  | _ :: rest => stored datas rest
  | [] => []

/-- A module's types by their places. -/
def typesOf (m : module_) : List subtype := m.types.flatMap fun ⟨.REC members⟩ => members
/-- The type every enum's struct is below, a struct of a tag alone, and the one an enum's own cases are below. -/
def rootOf (types : List subtype) : Option (typeidx × typeidx) := do
  let tag := comptype.STRUCT [.mk none (.valtype (.numtype (.inn .I32)))]
  let root := UInt32.ofNat (← types.findIdx? (· = .SUB none [] tag))
  return (root, UInt32.ofNat (← types.findIdx? (· = .SUB none [._IDX root] tag)))
/-- The type of a text: what a stretch of data becomes. -/
def textType (m : module_) : Option typeidx := m.funcs.findSome? fun f => stored f.body
where stored : List instr → Option typeidx
  | .ARRAY_NEW_DATA .. :: .CONST _ :: .CONST _ :: .CONST _ :: .STRUCT_NEW x :: _ => some x
  | _ :: rest => stored rest
  | [] => none
/-- A map as a class whose instances have no tag: the types of its lists, by its type's name. -/
def mapNamed (name : String) : Option Language.Forms.Class := if name.startsWith "map<" && name.endsWith ">" then
    match parted ", " ((name.drop 4).dropEnd 1).toString with
    | [key, value] => some ⟨name, ["keys", "values", "slots"], 0, [s!"list<{key}>", s!"list<{value}>", "list<int>"]⟩
    | _ => none
  else none
/-- The maps among the structs by their types' names. Of one struct's two names, with its types' places and without, it has the short one, its lists are of the
    placed types: two types may share a name. -/
def mapsNamed (structs : List (String × typeidx)) : List Language.Forms.Class := structs.filterMap fun (name, place) =>
  let plain := withoutPlaces name
  if name = plain then (if structs.any fun (other, held) => held = place ∧ other ≠ name ∧ withoutPlaces other = name then none else mapNamed name)
  else (mapNamed name).map fun one => if structs.lookup plain = some place then { one with word := plain } else one
/-- What a table by the module's names holds for a type as the forms name it: with its place, where two of the program's classes share a name. -/
def standsFor (table : List (String × α)) (name : String) : Option α := table.lookup name <|> table.lookup (withoutPlaces name) <|> table.lookup (classNamed name)
/-- The struct of the type of this word, one of `words`; where several have it, the first of them is the one whose place none of the others says. -/
def structOf (words : List String) (structs : List (String × typeidx)) (word : String) : Option typeidx :=
  let others := words.filter (·.startsWith s!"{word} (line ")
  ((structs.find? fun (name, _) => name ≠ word ∧ (wordNames name word || !others.isEmpty && name ≠ withoutPlaces name && withoutPlaces name = word && !others.any (wordNames name))).map (·.2)) <|>
    standsFor structs word
/-- The struct each named type stands in: as functions take or give one, and as the structs and arrays these are hold it. -/
partial def structsOf (m : module_) (named : List (String × func)) (enums : List String) (classes : List Language.Forms.Class) : List (String × typeidx) :=
  let types := typesOf m
  let paired (names : List String) (held : List valtype) : List (String × typeidx) := (names.zip held).filterMap fun
    | (name, .reftype (.REF _ (.typeuse (._IDX place)))) => some ((optionalNamed name).getD name, place)
    | _ => none
  let values (fields : List fieldtype) : List valtype := fields.filterMap fun field => match field.zt with | .valtype held => some held | _ => none
  let words := enums ++ classes.map (·.word)
  let class_of (name : String) : Option Language.Forms.Class := (classes.find? (wordNames name ·.word)) <|>
    if severalOf words name ∨ enums.any (fun word => wordNames name word ∨ word = withoutPlaces name) then none else classes.find? fun one => one.word = withoutPlaces name ∨ withoutPlaces one.word = name
  let inside (name : String) (place : typeidx) : List (String × typeidx) := match types[place.toNat]?, itemsNamed name with
    | some (.SUB _ _ (.STRUCT (_ :: .mk _ (.valtype (.reftype (.REF _ (.typeuse (._IDX items))))) :: _))), some item => match types[items.toNat]? with
      | some (.SUB _ _ (.ARRAY field)) => paired [item] (values [field])
      | _ => []
    | some (.SUB _ _ (.STRUCT fields)), none => match mapNamed name, class_of name with
      | some map, _ => paired map.parts (values fields)
      | none, some one => paired one.parts (values (fields.drop 1))
      | none, none => []
    | _, _ => []
  let rec grown (known : List (String × typeidx)) (todo : List (String × typeidx)) : List (String × typeidx) := match todo with
    | [] => known
    | (name, place) :: rest => if (known.lookup name).isSome then grown known rest else grown ((name, place) :: known) (inside name place ++ rest)
  grown [] (named.flatMap fun (name, f) => match types[f.typeidx_.toNat]? with
    | some (.SUB _ _ (.FUNC takes gives)) =>
      let names := typesNamed name
      /- one used as a value is given itself first, of which its name says nothing -/
      paired names ((if (headed name).isSome then takes.drop (takes.length + 1 - names.length) else takes) ++ gives)
    | _ => [])
/-- The struct of each type of list and its items' array, by the list's name. -/
def listsOf (m : module_) (structs : List (String × typeidx)) : List (String × Listing) := structs.filterMap fun (name, place) => match itemsNamed name, (typesOf m)[place.toNat]? with
  | some _, some (.SUB _ _ (.STRUCT (_ :: .mk _ (.valtype (.reftype (.REF _ (.typeuse (._IDX items))))) :: _))) => some (name, ⟨place, items⟩)
  | _, _ => none
/-- The lists of structs a module has a type for: the items' struct, the list's own and its items' array. -/
def heldLists (m : module_) : List (typeidx × Listing) :=
  let types := (typesOf m).toArray
  types.toList.zipIdx.filterMap fun
    | (.SUB _ _ (.STRUCT [_, .mk _ (.valtype (.reftype (.REF _ (.typeuse (._IDX items))))), _, _]), place) => match types[items.toNat]? with
      | some (.SUB _ _ (.ARRAY (.mk _ (.valtype (.reftype (.REF _ (.typeuse (._IDX held)))))))) => some (held, ⟨UInt32.ofNat place, items⟩)
      | _ => none
    | _ => none
/-- The module's own functions for lists of one type, as their names say: `list_item list<int>`. -/
def helperNamed (named : String → Option Ty) (place : Nat) (name : String) : Option (String × Signature) := do
  let name := name.replace " → " " -> "
  if name = memoryHeld then return (memoryHeld, ⟨UInt32.ofNat place, [.int], .nothing⟩)
  let operation :: list := name.splitOn " " | none
  let .list item ← (named (" ".intercalate list)).map Ty.owned | none
  let signature := Signature.mk (UInt32.ofNat place)
  match operation with
  | "list_item" => some (itemRead, signature [.list item, .int] item)
  | "list_add" => some (itemAdded, signature [.list item, item] .nothing)
  | "list_set" => some (itemSet, signature [.list item, .int, item] .nothing)
  | "list_slice" => some (itemsSliced, signature [.list item, .int, .int] (.list item))
  | "list_pop" => some (itemPopped, signature [.list item] item)
  | "list_owned" => some (listOwned, signature [.list item] .nothing)
  | _ => none

/-- What a field of a struct holds, by its type's name. -/
partial def heldNamed (m : module_) (words : List String) (cases : List Case) (classes : List (String × typeidx)) (lists : List (String × Listing)) (name : String) : Option (Ty × valtype) :=
  let struct (place : typeidx) := valtype.reftype (.REF (some .NULL) (.typeuse (._IDX place)))
  match name with
  | "int" | "nat" | "i64" => some (.int, .numtype (.inn .I64)) | "codepoint" | "i32" => some (.narrow, .numtype (.inn .I32)) | "bool" => some (.truth, .numtype (.inn .I32))
  | "text" | "char" => (textType m).map fun place => (.text, struct place)
  | "any" => some (.any, .reftype (.REF (some .NULL) (.abs .ANY))) | "number" => some (.any, .reftype (.REF (some .NULL) (.abs .ANY)))
  | "float" => some (.unsaid, .numtype .F64)
  | name => if let some whole := pickedFrom name then heldNamed m words cases classes lists whole
    else if let some item := optionalNamed name then do
      let (item, held) ← heldNamed m words cases classes lists item
      return (item.maybe, ← match held with | .reftype _ => some held | _ => ((boxesOf m).lookup item).map struct)
    else if name.startsWith "(" then (closingOf m).map fun place => (.function (kindNamed name), struct place)
    else match itemsNamed name with
    | some item => do return ((Ty.list (← heldNamed m words cases classes lists item).1).viewed, struct (← standsFor lists name).place)
    | none =>
      let one_of (name : String) := (rootOf (typesOf m)).map fun (_, base) => (Ty.enum name, struct base)
      let known := (declaredNamed cases (fun one => (one.key, one.enum)) (fun names => (classes.find? (names ·.1)).map (·.1)) name).bind fun
        | .record name => (classes.lookup name).map fun place => (.record name, struct place)
        | .enum name => one_of name
        | _ => none
      known <|> if namesPattern words cases (·.enum) name then one_of "Node" else none
/-- Parts as a struct holds them. -/
def partsHeld (parts : List (Ty × valtype)) : List fieldtype := parts.map fun (_, held) => .mk (some .MUT) (.valtype held)
/-- A tag and the parts. -/
def fieldsHeld (parts : List (Ty × valtype)) : List fieldtype := .mk none (.valtype (.numtype (.inn .I32))) :: partsHeld parts
/-- The program's classes as its module holds them, its maps among them: those of a name of their own whose fields are all of types known here. -/
partial def classesOf (m : module_) (cases : List Case) (structs : List (String × typeidx)) (lists : List (String × Listing)) (words : List String) (classes : List Language.Forms.Class) : List (String × Class) :=
  let places := classes.filterMap fun one => (structOf words structs one.word).map (one.word, ·)
  let shaped (one : Language.Forms.Class) : Option (String × Class) := do
    if (classes.filter (·.word = one.word)).length ≠ 1 then none
    let place ← places.lookup one.word
    let parts ← one.parts.mapM (heldNamed m words cases places lists)
    let .SUB _ _ (.STRUCT fields) ← (typesOf m)[place.toNat]? | none
    let tagged := (mapNamed one.word).isNone
    if fields = (if tagged then fieldsHeld parts else partsHeld parts) then some (one.word, ⟨⟨one.word, UInt32.ofNat one.tag, place, parts.map (·.1)⟩, one.fields, tagged⟩) else none
  let known := classes.filter fun one => (shaped one).isSome
  if known.length = classes.length then classes.filterMap shaped else classesOf m cases structs lists words known
/-- The program's cases as its module holds them, of each enum whose cases are all of types known here. A case the module has no struct for is
    never made there: it is left out, and no value of its stands for one. -/
def casesOf (m : module_) (words : List String) (cases : List Case) (lists : List (String × Listing)) (classes : List (String × Class)) : List (String × Shape) :=
  let types := typesOf m
  let held := heldNamed m words cases (classes.map fun (word, one) => (word, one.place)) lists
  let shaped (case : Case) : Option (String × Shape) := do
    let (_, base) ← rootOf types
    let parts ← case.parts.mapM held
    let place ← if parts.isEmpty then some base else (types.findIdx? (· = .SUB (some .FINAL) [._IDX base] (.STRUCT (fieldsHeld parts)))).map UInt32.ofNat
    return (case.key, ⟨case.enum, UInt32.ofNat case.tag, place, parts.map (·.1)⟩)
  /- a part of no known type may be any but, where it is a list, a case -/
  let fits (base : typeidx) (part : String) (field : fieldtype) : Bool := match held part with
    | some one => partsHeld [one] = [field]
    | none => (itemsNamed part).isNone || field ≠ .mk (some .MUT) (.valtype (.reftype (.REF (some .NULL) (.typeuse (._IDX base)))))
  let made (case : Case) : Bool := (rootOf types).any fun (_, base) => types.any fun
    | .SUB _ [._IDX above] (.STRUCT (_ :: fields)) => above = base && fields.length = case.parts.length && (case.parts.zip fields).all fun (part, field) => fits base part field
    | _ => false
  let whole (enum : String) : Bool := (cases.filter (·.enum = enum)).all fun case => (shaped case).isSome || !made case
  (cases.filter fun case => whole case.enum).filterMap shaped

/-- The globals a module's start fills with cases of written parts: each a tag, its parts and the struct made of them. A part is a word, a
    text of its own or a text made in place. -/
def builtOf (m : module_) (texts : List (String × globalidx)) (cases : List (String × Shape)) : List (Prebuilt × globalidx) := (m.funcs.map fun f => stored f.body).flatten
where
  written : List Ty → List instr → Option (List Literal × List instr)
    | [], rest => some ([], rest)
    | .truth :: types, .CONST (.I32 word) :: rest => (written types rest).map fun (parts, rest) => (.truth (word != 0) :: parts, rest)
    | .text :: types, .GLOBAL_GET x :: rest => do
      let (t, _) ← texts.find? (·.2 = x)
      (written types rest).map fun (parts, rest) => (.text t :: parts, rest)
    | .text :: types, .CONST _ :: .CONST _ :: .ARRAY_NEW_DATA _ data :: .CONST _ :: .CONST _ :: .CONST _ :: .STRUCT_NEW _ :: rest => do
      let t ← String.fromUTF8? ⟨(← m.datas[data.toNat]?).bytes.toArray⟩
      (written types rest).map fun (parts, rest) => (.text t :: parts, rest)
    | _, _ => none
  stored : List instr → List (Prebuilt × globalidx)
    | .CONST (.I32 tag) :: rest => (match cases.find? (·.2.tag = tag) with
      | some (word, made) => match written made.parts rest with
        | some (parts, .STRUCT_NEW place :: .GLOBAL_SET x :: _) => if place = made.place then [(.case word parts, x)] else []
        | _ => []
      | none => []) ++ stored rest
    | _ :: rest => stored rest
    | [] => []

/-- Each variable a form writes, with what is written there or the limit it counts to. -/
def writtenIn (form : Language.Forms.Form) : List (String × Language.Forms.Form) := (formsIn form).flatMap fun
  | .set key value | .count key value _ => [(key, value)]
  | _ => []
/-- How many bits each variable of the program needs at most, as its writes show it. No proof trusts this: the checker looks
    whether every write keeps to it. -/
def boundsOf (program : Program) : List (String × Nat) :=
  let parameters := program.functions.flatMap (·.parameters)
  let written := (program.functions.flatMap fun f => writtenIn f.body).filter fun (key, _) => !parameters.contains key
  (written.map (·.1)).eraseDups.filterMap fun key => (needs written 40 (.name key)).map (key, ·)
where
  needs (written : List (String × Language.Forms.Form)) : Nat → Language.Forms.Form → Option Nat
    | 0, _ => none
    | depth + 1, form => match form with
      | .number n => some (bitsOf n)
      | .name key => match (written.filter (·.1 = key)).map (·.2) with
        | [] => none
        | values => (values.mapM (needs written depth)).map (·.foldl max 0)
      | .call key forms => match operatorOf (program.function key) forms, constantOf (program.function key) with
        | some form, _ => needs written depth form
        | _, some form => needs written depth form
        | _, _ => none
      | .prim "list_count" _ => some 32
      | .prim operation [one, other] => match rowOf operation, needs written depth one, needs written depth other with
        | some row, some one, some other => match row.bare one other with | some (.small bits) => some bits | _ => none
        | _, _, _ => none
      | _ => none

/-- The type of what a form gives, where the form says it itself; `cased` is the enum of a case, `shared` the type of a variable every function shares. -/
partial def madeBy (named cased : String → Option Ty) (shared : String → Option Ty := fun _ => none) : Language.Forms.Form → Option Ty
  | .shared key => shared key
  | .listed forms => (forms.findSome? (madeBy named cased shared)).map .list
  | .call key _ => (headed key).bind fun (_, _, gives) => named gives
  | .record word _ _ => some (.record word)
  | .case word _ => cased word
  | .number _ => some .int
  | .truth _ => some .truth
  | .text _ => some .text
  | _ => none
/-- The types a function's forms name, each with those inside it: what its parameters are and what it gives, then what the functions, classes and cases it
    names take, keep and give; a function that makes no list and nothing missing wants none. -/
partial def wantedIn (program : Program) (places : Places) (named : String → Option Ty) (f : Language.Forms.Function) : List Ty :=
  let signed (key : String) : List Ty := match headed key with
    | some (_, takes, gives) => (gives :: takes).filterMap named
    | none => []
  let kept (key : String) : List Ty := match closureNamed key with
    | some (takes, gives, held) => (gives :: takes ++ held).filterMap named
    | none => []
  let rec parts : Ty → List Ty
    | .list item => .list item :: parts item
    | .optional item => .optional item :: parts item
    | type => [type]
  let made := madeBy named (fun word => (places.cases.lookup word).map fun made => .enum made.enum) fun key => (places.shared.lookup key).map (·.type)
  let rec there : Language.Forms.Form → List Ty
    | .set _ value | .give value | .get value _ | .share _ value | .kept _ value => there value
    | .count _ limit body => there limit ++ there body
    | .tried body _ handler => there body ++ there handler
    | .call key forms => signed key ++ forms.flatMap there
    | .case word forms => ((places.cases.lookup word).map (·.parts)).getD [] ++ forms.flatMap there
    | .record word _ forms => .record word :: ((places.classes.lookup word).map (·.parts)).getD [] ++ forms.flatMap there
    | .listed forms => (made (.listed forms)).toList ++ forms.flatMap there
    | .block forms | .prim _ forms => forms.flatMap there
    | .choose condition yes no => [condition, yes, no].flatMap there
    | .loop condition body => there condition ++ there body
    | .fits subject _ results | .sifts subject _ results => (subject :: results).flatMap there
    | .apply function arguments => (function :: arguments).flatMap there
    | .put subject _ value => there subject ++ there value
    | .function key _ => kept key
    | _ => []
  let rec makes : Language.Forms.Form → Bool
    | .nothing | .listed _ => true
    | .set _ value | .give value | .get value _ | .share _ value | .kept _ value => makes value
    | .count _ limit body => makes limit || makes body
    | .tried body _ handler => makes body || makes handler
    | .block forms | .call _ forms | .prim _ forms | .case _ forms | .record _ _ forms => forms.any makes
    | .choose condition yes no => [condition, yes, no].any makes
    | .loop condition body => makes condition || makes body
    | .fits subject _ results | .sifts subject _ results => (subject :: results).any makes
    | .apply function arguments => (function :: arguments).any makes
    | .put subject _ value => makes subject || makes value
    | _ => false
  if !makes f.body then [] else
  /- first what it gives; items that may be missing are guessed last: a list of what is there is one of that -/
  let (loose, strict) := ((signed f.key ++ there f.body).flatMap parts).partition (· matches .list (.optional _) | .seen _ | .optional (.seen _))
  (((signed f.key).take 1).flatMap parts ++ strict ++ loose).eraseDups

/-- The variables a form fills that every function shares, in order, each with what fills it. -/
def filledIn (form : Language.Forms.Form) : List (String × Language.Forms.Form) := (formsIn form).flatMap fun
  | .share key value => [(key, value)]
  | _ => []
/-- The globals code fills with a program's variables, in order, each read back at once and left, with the function that gives the value where one is called for it. -/
partial def fillsOf : List instr → List (globalidx × Option funcidx)
  | .CALL f :: .GLOBAL_SET x :: .GLOBAL_GET y :: .DROP :: rest => if x = y then (x, some f) :: fillsOf rest else fillsOf rest
  | .GLOBAL_SET x :: .GLOBAL_GET y :: .DROP :: rest => if x = y then (x, none) :: fillsOf rest else fillsOf rest
  | .IF _ one other :: rest => fillsOf one ++ fillsOf other ++ fillsOf rest
  | .BLOCK _ inside :: rest | .LOOP _ inside :: rest | .TRY_TABLE _ _ inside :: rest => fillsOf inside ++ fillsOf rest
  | _ :: rest => fillsOf rest
  | [] => []
/-- Two lists side by side in their order, either with gaps: the pairs of most weight, a pair of none left out, with their weight. -/
def sideBySide (weight : α → β → Nat) (ones : List α) (others : List β) : Nat × List (α × β) :=
  let better (a b : Nat × List (α × β)) := if b.1 > a.1 then b else a
  let start := (0, []) :: others.map fun _ => (0, [])
  /- a row holds, for each place in the second list, the best of what follows it there -/
  let row := ones.foldr (init := start) fun one below =>
    ((others.zip (below.zip below.tail)).foldr (init := [(0, [])]) fun (other, skipped, after) row =>
      let paired := match weight one other with | 0 => (0, []) | n => (n + after.1, (one, other) :: after.2)
      better (better paired skipped) (row.headD (0, [])) :: row)
  row.headD (0, [])
/-- What a global holds, by its type. -/
def globalHolds (m : module_) (struct : typeidx → Option Ty) (x : globalidx) : Option Ty := match m.globals[x.toNat]? with
  | some (.mk (.mk _ (.reftype (.REF _ (.typeuse (._IDX place))))) _) => struct place
  | some (.mk (.mk _ (.numtype (.inn .I64))) _) => some .int
  | some (.mk (.mk _ (.numtype (.inn .I32))) _) => some .truth
  | _ => none
/-- The global of a variable, by a function that reads it: its code reads as many globals of no other use as its forms read variables, in their order. -/
def readShare (functions : List Language.Forms.Function) (codes : String → List func) (used : globalidx → Bool) (key : String) : Option globalidx :=
  functions.findSome? fun f => do
    let wanted := (formsIn f.body).filterMap fun | .shared key => some key | _ => none
    guard (wanted.contains key)
    (codes (inForms f.key)).findSome? fun code => do
      let reads := (everywhere (fun | .GLOBAL_GET x :: _ => some x | _ => none) code.body).filter fun x => !used x
      guard (reads.length = wanted.length ∧ reads.eraseDups.length = wanted.eraseDups.length)
      (wanted.zip reads).lookup key
/-- The variables no export names, each with its global and type: the program's statements and its functions fill them in the order the emitted code does, but for those the code
    keeps elsewhere, and a value a function gives comes from that function. A wrong guess compiles nothing, for the checker reads every use of them. -/
def hiddenShares (m : module_) (program : Program) (exported : List (String × globalidx)) (codes : String → List func) (called : String → List funcidx) (made : Language.Forms.Form → Option Ty) (struct : typeidx → Option Ty) : List (String × globalidx × Ty) :=
  let kept := globalHolds m struct
  let agreed (filled : String × Language.Forms.Form) (place : globalidx × Option funcidx) : Nat :=
    let by_type := match filled.2, made filled.2, kept place.1 with
      | .listed _, _, some kept => if kept matches .list _ then 2 else 0
      | _, some made, some kept => if made = kept then 2 else 0
      | _, _, _ => 1
    match by_type, filled.2, place.2 with
    | 0, _, _ => 0
    | n, .call key _, some f => if (called key).contains f then n + 4 else n
    | n, _, _ => n
  let hidden (forms : List Language.Forms.Form) (codes : List func) : List (String × globalidx × Ty) :=
    match (forms.flatMap filledIn).filter fun (key, _) => (exported.lookup (withoutPlaces key)).isNone with
    | [] => []
    | filled =>
      let found := codes.map fun f => sideBySide agreed filled ((fillsOf f.body).filter fun (x, _) => !exported.any (·.2 = x))
      let best := found.foldl (init := (0, [])) fun best one => if one.1 > best.1 then one else best
      best.2.filterMap fun ((key, value), x, _) => (made value <|> kept x).map (key, x, ·)
  hidden program.statements m.funcs ++ program.functions.flatMap fun f => hidden [f.body] (codes (inForms f.key))

/-- A constant's value as a term: only words and texts are kept so. -/
instance : ToExpr Language.Forms.Value where
  toTypeExpr := mkConst ``Language.Forms.Value
  toExpr
    | .int n => mkApp (mkConst ``Language.Forms.Value.int) (toExpr n)
    | .bare n => mkApp (mkConst ``Language.Forms.Value.bare) (toExpr n)
    | .text t => mkApp (mkConst ``Language.Forms.Value.text) (toExpr t)
    | _ => mkConst ``Language.Forms.Value.nothing
deriving instance ToExpr for Keep
deriving instance ToExpr for Sharing

/-- The variables of a function whose code is not read as its forms' are ints of any size: their bounds were guessed from the forms, and
    the emitter may have known less. -/
def loosened (tables : List Entry → Looked) (places : Places) (entries : List Entry) : Places :=
  let look := tables entries
  let wrong := (entries.filter (!look.entry_right places ·)).flatMap fun (key, _) => match look.function key with
    | some f => (writtenIn f.body).map (·.1)
    | none => []
  let wrong := Std.HashSet.ofList wrong
  { places with bounds := places.bounds.filter fun (key, _) => !wrong.contains key }

/-- The program with other keys for its functions. -/
partial def rekeyed (named : String → String) (program : Program) : Program :=
  { program with functions := program.functions.map fun f => ⟨named f.key, f.parameters, form f.body⟩, statements := program.statements.map form }
where form : Language.Forms.Form → Language.Forms.Form
  | .block forms => .block (forms.map form)
  | .set key value => .set key (form value)
  | .call key forms => .call (named key) (forms.map form)
  | .choose condition yes no => .choose (form condition) (form yes) (form no)
  | .loop condition body => .loop (form condition) (form body)
  | .count key limit body => .count key (form limit) (form body)
  | .give value => .give (form value)
  | .prim operation forms => .prim operation (forms.map form)
  | .case word forms => .case word (forms.map form)
  | .fits subject patterns results => .fits (form subject) patterns (results.map form)
  | .sifts subject sieves results => .sifts (form subject) sieves (results.map form)
  | .record word fields forms => .record word fields (forms.map form)
  | .get subject field => .get (form subject) field
  | .put subject field value => .put (form subject) field (form value)
  | .listed forms => .listed (forms.map form)
  | .function key captured => .function (named key) captured
  | .apply function forms => .apply (form function) (forms.map form)
  | .shared key => .shared (named key)
  | .share key value => .share (named key) (form value)
  | .kept key value => .kept (named key) (form value)
  | .tried body key handler => .tried (form body) key (form handler)
  | same => same
/-- A term with other texts. -/
def retold (named : String → String) (term : Expr) : Expr := term.replace fun
  | .lit (.strVal text) => if named text == text then none else some (toExpr (named text))
  | _ => none

/-- A key without its file's number, which another program gives the same file otherwise. -/
def withoutFile (key : String) : String := "#".intercalate (key.splitOn "#").tail
/-- Cases with the tags another program that has them too gives them, and classes likewise: a tag is a program's own. Those it has not are left out. -/
def tagged_as (cases others : List Case) : List Case := cases.filterMap fun one =>
  (others.find? fun other => withoutFile other.key = withoutFile one.key ∧ withoutPlaces other.enum = withoutPlaces one.enum).map fun other => { one with tag := other.tag }
def classed_as (classes others : List Language.Forms.Class) : List Language.Forms.Class := classes.filterMap fun one =>
  (others.find? fun other => withoutPlaces other.word = withoutPlaces one.word ∧ other.fields = one.fields ∧ other.parts.map withoutPlaces = one.parts.map withoutPlaces).map fun other => { one with tag := other.tag }

/-- The functions' names with their types named as these `types` are. Where a name says which of several types of one name is meant, `Own 374 26:7`, the numbers of the files are those of the program these
    `types` are named by: the word and the place in the file say which it is. -/
partial def placed_as (types : List String) (names : List (Nat × String)) : List (Nat × String) :=
  let word (text : String) : String := ((text.splitOn "(").getLast!.splitOn "<").getLast!
  let place (text : String) : String := (text.takeWhile fun c => c.isDigit ∨ c = ':').toString
  let of_file (file at_ : String) : Bool := file.isNat && (place at_).contains ':'
  let rec placed (found : Std.HashMap String String) : List String → Std.HashMap String String
    | name :: file :: at_ :: rest => placed (if of_file file at_ then found.insert s!"{word name} {place at_}" file else found) (file :: at_ :: rest)
    | _ => found
  let numbers := types.foldl (init := (∅ : Std.HashMap String String)) fun found name => placed found (name.splitOn " ")
  let rec told : List String → List String
    | name :: file :: at_ :: rest => name :: told ((if of_file file at_ then numbers[s!"{word name} {place at_}"]?.getD file else file) :: at_ :: rest)
    | rest => rest
  names.map fun (at_, name) => (at_, " ".intercalate (told (name.splitOn " ")))

/-- The texts an int is spelled by. -/
def intDigits : String := "0123456789"
def intMinus : String := "-"
/-- The texts a form writes itself, its patterns' among them, and the digits of an int past a word. -/
partial def textsIn : Language.Forms.Form → List String
  | .text t => [t]
  | .number n => if Language.Words.Small n then [] else [toString n]
  | .fits _ patterns _ => patterns.flatMap inside
  | .sifts _ sieves _ => sieves.flatMap sieved
  | _ => []
where
  sieved : Language.Forms.Sieve → List String
    | .whole pattern => inside pattern
    | .case _ _ parts => parts.flatMap sieved
    | .list before _ after => (before ++ after).flatMap sieved
  inside : Language.Forms.Pattern → List String
    | .text t => [t]
    | .case _ parts => parts.flatMap inside
    | _ => []

/-- A module as its file holds it, with its functions' names. -/
def read_module (path : String) : Elab.Command.CommandElabM (module_ × List (Nat × String)) := do
  let bytes ← IO.FS.readBinFile path
  let .ok m := Binary.parseModule bytes | throwError "no module in {path}"
  return (m, functionNames bytes)
/-- `compiled_functions name "file.wasm"`: `name.entries`, the functions of the module whose code the checker reads as what
    the forms in `Language.Forms.exported` compile to, its cases `exported_cases`, `name.places`, where it has what they share, and `name.raising`,
    the function that raises a text. With `with "library.wasm"` the module is read beside the library it imports, both as one (`linked`). With `of Other`, the module is that of another program holding the same functions, whose own tags are
    `Other.exported_cases` and `Other.exported_classes`. -/
syntax "compiled_functions " ident str (" with " str)? (&" of " ident)? : command
elab_rules : command | `(compiled_functions $name $file $[with $library]? $[of $other]?) => do
  let (m, spelled) ← read_module file.getString
  let (m, spelled, bases) ← match library.map (·.getString) with
    | none => pure (m, spelled, ((baseOfTable m).map (·, 0)).toList)
    | some path => do
      let (library, names) ← read_module path
      pure (linked ((System.FilePath.mk path).fileName.getD path) library m names spelled (baseOfTable library) (baseOfTable m))
  let cases ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr (List Case) (mkApp (mkConst ``List [0]) (mkConst ``Case)) (mkConst `Language.Forms.exported_cases)
  let classes ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr (List Language.Forms.Class) (mkApp (mkConst ``List [0]) (mkConst ``Language.Forms.Class)) (mkConst `Language.Forms.exported_classes)
  /- the module names its functions by their whole names: those stand for the keys until something is defined -/
  let worded := asWorded (cases.map (·.enum) ++ classes.map (·.word))
  let titles := (← Elab.Command.liftTermElabM Language.Forms.exportedTitles).map fun (key, title) => (key, worded title)
  let spelled := placed_as (classes.flatMap (fun one => one.word :: one.parts) ++ (cases.map (·.enum)).eraseDups ++ titles.map (·.2)) spelled
  let names := spelled.map fun (place, name) => (inModule name, place)
  /- a module may hold thousands of functions: each is found by its name and by its place at once -/
  let spelled_at := Std.HashMap.ofList spelled
  let placed_at := names.foldr (init := (∅ : Std.HashMap String (List Nat))) fun (name, place) found => found.insert name (place :: found.getD name [])
  let named_so (name : String) : List Nat := placed_at.getD name []
  /- of several of one name the program's own, which stands after the library's -/
  /- the functions of this name, the program's own first -/
  let all_of (name : String) : List funcidx := (named_so name).reverse.map UInt32.ofNat
  let funcs := m.funcs.toArray
  let taken := givenTo m
  let program ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst `Language.Forms.exported)
  let whole := Std.HashMap.ofList titles
  let short := Std.HashMap.ofList (titles.map Prod.swap)
  let program := rekeyed (fun key => whole.getD key key) program
  let (cases, classes) ← match other.map (·.getId) with
    | none => pure (cases, classes)
    | some other => do
      let others ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr (List Case) (mkApp (mkConst ``List [0]) (mkConst ``Case)) (mkConst (other ++ `exported_cases))
      let other_classes ← Elab.Command.liftTermElabM do unsafe Meta.evalExpr (List Language.Forms.Class) (mkApp (mkConst ``List [0]) (mkConst ``Language.Forms.Class)) (mkConst (other ++ `exported_classes))
      pure (tagged_as cases others, classed_as classes other_classes)
  let (cases, classes) := parts_worded cases classes
  let slow (row : Row) : List funcidx := all_of row.word
  /- of the module's texts those the program writes, the two its helpers refuse with and the two an int is spelled by: the library has tables of thousands of characters, which the kernel would number for nothing -/
  let written := Std.HashSet.ofList (noSuchItem :: noItemLeft :: intDigits :: intMinus :: (writtenOf program).flatMap textsIn)
  let own {α : Type} (among : List (String × α)) := among.filter fun (t, _) => written.contains t
  let texts := own (textsOf m).reverse
  let coded := names.filterMap fun (name, place) => if place < taken then none else (funcs[place - taken]?).map (name, place, ·)
  let parts_named := classes.flatMap (·.parts)
  let enums := (cases.map (·.enum)).eraseDups
  let words := enums ++ classes.map (·.word)
  let structs := structsOf m ((spelled.filterMap fun (place, name) => if place < taken then none else (funcs[place - taken]?).map (placedInModule name, ·)) ++ coded.map fun (name, _, f) => (name, f)) enums classes
  let lists := listsOf m structs
  let declared := classes
  let classes := classesOf m cases structs lists words (classes ++ mapsNamed structs)
  let written_lists := writtenLists program declared
  let classes := classes.map fun (word, made) => (word, { made with parts := made.parts.mapIdx fun i type => if ["", withoutPlaces word].any fun of_ => written_lists.contains s!"{of_}.{made.fields.getD i ""}" then type.owned else type })
  let shapes := casesOf m words cases lists classes
  let lists_named := lists
  let named := typeNamed (program.functions.map (·.key)) words shapes classes
  let helpers : List Entry := spelled.filterMap fun (place, name) => do
    guard (taken ≤ place)
    let (operation, signature) ← helperNamed named place name
    return (operation, signature, ← funcs[place - taken]?)
  /- what reads a list whose items may be missing reads it where they may not -/
  let helpers := helpers ++ helpers.filterMap fun (operation, signature, f) => match signature.takes with
    | .list (.optional item) :: more => if item.refers ∧ (operation = itemRead ∨ operation = itemsSliced) then
        some (operation, { signature with takes := .list item :: more, gives := if operation = itemRead then item else signature.gives }, f) else none
    | _ => none
  /- what compares two cases has no name: it goes by its code -/
  let helpers := helpers ++ (m.funcs.zipIdx.filter fun (f, _) => ((tags_read (baseOf f.body) f.body).any (!·.isEmpty))).flatMap fun (f, at_) =>
    (((shapes.map (·.2)).filter fun shape => shapes.all fun (_, other) => other.enum ≠ shape.enum ∨ other.parts.isEmpty).map (·.enum)).eraseDups.map fun enum => (tagEqual, ⟨UInt32.ofNat (at_ + taken), [.enum enum, .enum enum], .truth⟩, f)
  /- what takes a value out of a case around it goes by its code as well -/
  let helpers := helpers ++ (rootOf (typesOf m)).toList.flatMap fun (root, _) => shapes.flatMap fun (_, made) =>
    (m.funcs.zipIdx.filter fun (f, _) => all_alike (unwrapped_code root made) f.body).map fun (f, at_) => (caseUnwrapped, ⟨UInt32.ofNat (at_ + taken), [.enum made.enum], .enum made.enum⟩, f)
  /- a list of numbers of any kind is read as one of ints that may be missing, and has a struct of its own -/
  let lists := (lists.filter fun (name, _) => itemsNamed name ≠ some "number").filterMap fun (name, made) => (named name).bind fun type => match type.owned with | .list item => some (item, made) | _ => none
  /- the cases of all enums stand in lists of one struct, one no name says as well -/
  let lists := lists ++ (lists.find? (·.1 matches .enum _)).toList.flatMap fun (_, made) => (enums.filter fun enum => lists.all (·.1 ≠ .enum enum)).map (.enum ·, made)
  /- a list only a variable holds is in no function's name either: it holds what its items' struct is -/
  let lists := lists ++ (heldLists m).filterMap fun (held, made) => ((classes.find? (·.2.place = held)).map (Ty.record ·.1)).bind fun item => if lists.any (·.1 = item) then none else some (item, made)
  let refusals := [(itemRead, noSuchItem), (itemPopped, noItemLeft)].flatMap fun (wanted, said) => ((helpers.reverse.filterMap fun (operation, _, f) => if operation = wanted then f.body.findSome? fun | .IF _ code _ => some code | _ => none else none).eraseDupsBy all_alike).map (said, ·)
  let literals := own (literalsOf m).reverse
  let large := once_each ((writtenOf program).filterMap fun | .number n => if Language.Words.Small n then none else some n | _ => none)
  let catching := m.funcs.findSome? fun f => seek (fun | .BLOCK (._IDX caught) (.TRY_TABLE _ (.CATCH x _ :: _) _ :: _) :: _ => some (x, caught) | _ => none) f.body
  let places : Places := ⟨slow, .of texts, builtOf m texts shapes, (literals.head?).map (·.2.1), .of (literals.map fun (t, _, data) => (t, data)), (m.imports.filter fun i => match i.externtype_ with | .FUNC _ => true | _ => false).zipIdx.map fun (i, place) => (i.name_, UInt32.ofNat place), all_of "raise_text", catching, all_of "int_of_digits(text) → int", large, all_of "equal(text, text) → bool", all_of "joined(text, text) → text", all_of "text(int) → text", .of shapes, .of classes, lists, refusals, .of (boundsOf program), default, [], default, default, closingOf m, bases, .of (tabledOf m), default, boxesOf m, ((rootOf (typesOf m)).map (·.1)).getD 0⟩
  /- the constants computed once: a function of no parameters that asks a global whether another holds its number -/
  let tables := tables program
  let known := (tables []).module places
  let places : Places := { places with kept := program.functions.flatMap fun f => match numbered known true 100 [] f.body with
    | some (.truth _) => []
    | some value => (named_so (inForms f.key)).filterMap fun place => do
      match (← funcs[place - taken]?).body with
      | [.GLOBAL_GET filled, .IF _ [.GLOBAL_GET held] (.CONST (.I64 word) :: .GLOBAL_SET _ :: _)] => if value matches .int _ && value.inside == some word.toBitVec.toInt then some ⟨held, filled, value⟩ else none
      | [.GLOBAL_GET filled, .IF _ [.GLOBAL_GET held] (.CONST _ :: .CONST _ :: .ARRAY_NEW_DATA _ x :: _)] => if match value with | .text t => (places.literals.under t).contains x | _ => true then some ⟨held, filled, value⟩ else none
      | [.GLOBAL_GET filled, .IF _ [.GLOBAL_GET held] _] => some ⟨held, filled, value⟩
      | _ => none
    | none => [] }
  /- the program's variables go by the names they are exported with, its constants by the functions that keep them -/
  let exported : List (String × globalidx × String) := m.exports.filterMap fun e => match e.externidx_, e.name_.splitOn ": " with
    | .GLOBAL x, word :: type => some (word, x, ": ".intercalate type)
    | _, _ => none
  let a_text := texts.head?.bind fun (_, x) => match m.globals[x.toNat]? with | some (.mk (.mk _ (.reftype (.REF _ (.typeuse (._IDX place))))) _) => some place | _ => none
  let codes (shared : String) := (named_so shared).filterMap fun place => funcs[place - taken]?
  let struct_of (place : typeidx) : Option Ty :=
    if a_text = some place then some .text else ((classes.find? (·.2.place = place)).map fun (word, _) => Ty.record word) <|> (lists.find? (·.2.place = place)).map fun (item, _) => Ty.list item
  let made := madeBy named fun word => (shapes.lookup word).map fun made => Ty.enum made.enum
  let hidden := hiddenShares m program (exported.map fun (word, x, _) => (word, x)) codes (all_of ∘ inForms) made struct_of
  let otherwise := Std.HashSet.ofList (places.texts.items.map (·.2) ++ places.built.map (·.2) ++ exported.map (·.2.1) ++ bases.map (·.1))
  /- two types may have one struct: what fills a variable and what it is given to say which it is; one given where nothing may be missing is always there -/
  let filled : Std.HashMap String Ty := .ofList <| (bodiesOf program).flatMap fun form => (filledIn form).filterMap fun (key, value) => (made value).map (key, ·)
  let given : Std.HashMap String Ty := (writtenOf program).foldl (init := filled) fun there form => match form with
    | .call word forms => match headed word with
      | some (_, takes, _) => (takes.zip forms).foldl (init := there) fun there (type, form) => match form with
        | .shared key => if (there[key]?.map Ty.sure).getD false then there else match named type with | some type => if type.sure || !there.contains key then there.insert key type else there | none => there
        | _ => there
      | none => there
    | _ => there
  let shared (key : String) : Option (String × Sharing) := match exported.lookup (withoutPlaces key) with
    | some (held, type) => (named type).map fun type => (key, ⟨held, none, type⟩)
    | none => ((readShare program.functions codes otherwise.contains key).bind fun held => (globalHolds m struct_of held).map fun type => (key, ⟨held, none, given.getD key type⟩)) <|> (hidden.lookup key).map (fun (held, type) => (key, ⟨held, none, given.getD key type⟩)) <|> do
      let place ← (named_so (inForms key)).head?
      let (_, _, gives) ← headed key
      match (← funcs[place - taken]?).body with
      | [.GLOBAL_GET filled, .IF _ [.GLOBAL_GET held] _] => return (key, ⟨held, some filled, ← named gives⟩)
      | _ => none
  let places : Places := { places with shared := .of ((once_each ((bodiesOf program).flatMap sharedIn)).filterMap shared) }
  /- a function may stand there several times, each copy an entry of its own -/
  let all := (program.functions.map fun f =>
    let shared := inForms f.key
    (named_so shared).filterMap fun place => do
      let signature ← signatureNamed named place f.key written_lists.contains f.parameters
      let code ← funcs[place - taken]?
      return (f.key, signature, code)).flatten
  /- what gives each case of an enum its name is one function for all enums, and goes by its code -/
  let telling := (rootOf (typesOf m)).toList.flatMap fun (root, _) => m.funcs.zipIdx.filter fun (f, _) => let (blocks, left) := tag_blocks 0 root f.body; !blocks.isEmpty && left matches [.UNREACHABLE]
  let there := Std.HashSet.ofList (all.map (·.1))
  let all := all ++ program.functions.flatMap fun f => match f.parameters, f.body with
    | [key], .fits (.name subject) (.case word _ :: _) (.text _ :: _) => if subject = key ∧ !there.contains f.key then (shapes.lookup word).toList.flatMap fun made =>
        telling.map fun (code, at_) => (f.key, ⟨UInt32.ofNat (at_ + taken), [.enum made.enum], .text⟩, code) else []
    | _, _ => []
  let places : Places := { places with wants := .of <| program.functions.filterMap fun f => match wantedIn program places named f with | [] => none | types => some (f.key, types) }
  /- a function made for several types is there under one word; as a value it goes by the first type alone, whose copies the calls in it stand for as well -/
  let made_word (key : String) : String := (key.splitOn " (").headD key
  let family : Std.HashMap String (List String) := program.functions.foldr (init := {}) fun f there => let word := made_word f.key; there.insert word (f.key :: there.getD word [])
  let made_for : Std.HashMap String (List String) := program.functions.foldr (init := {}) fun f there => let word := made_word f.key; if word.endsWith "λ" then there.insert word (f.key :: there.getD word []) else there
  /- a function's types without what is known of the functions it is given; none where it is given none -/
  let generic (key : String) : Option (List String × String) := do
    let (_, takes, gives) ← headed key
    guard (takes.any (·.startsWith "fn "))
    return (takes.map fun type => if type.startsWith "fn " then "fn" else type, gives)
  let called_inside := (once_each (program.functions.flatMap fun f => if (made_for.getD (made_word f.key) []).length > 1 then calledIn f.body else [])).filter fun key => (generic key).isSome
  let all := all ++ called_inside.flatMap fun key => (family.getD (made_word key) []).filter (fun other => other ≠ key ∧ generic other = generic key) |>.flatMap fun other =>
    (all.filter (·.1 = other)).map fun (_, signature, code) => (key, signature, code)
  /- the functions used as values: what stands in the table for one says in its name for which; of several of one name the first that is right -/
  let tabled := tabledOf m
  let functions_built := functionsBuilt bases m
  let body (x : funcidx) : Option func := funcs[x.toNat - taken]?
  let adapters := tabled.zipIdx.filterMap fun (x, slot) => do return (unconditioned (withoutPlaces (← spelled_at[x.toNat]?)), slot, x, ← body x)
  let used := once_each ((bodiesOf program).flatMap closedIn)
  let handed_on := adapters.filterMap fun (_, _, _, f) => f.body.findSome? fun | .CALL own => some own | _ => none
  let adapters_named : Std.HashMap String (List (Nat × funcidx × func)) := adapters.foldr (init := {}) fun (word, one) there => there.insert word (one :: there.getD word [])
  /- how many functions of its name stand before each -/
  let namesakes : Std.HashMap String Nat := (program.functions.foldl (init := ({}, {})) fun ((counts, before) : Std.HashMap String Nat × Std.HashMap String Nat) f =>
    let word := withoutPlaces f.key
    let count := counts.getD word 0
    (counts.insert word (count + 1), before.insertIfNew f.key count)).2
  let keeping : Std.HashMap String (List String) := program.functions.foldr (init := {}) fun f there => (once_each ((closedIn f.body).map (·.1))).foldl (init := there) fun there key => there.insert key (inForms f.key :: there.getD key [])
  let slots_made : Std.HashMap String (List Nat) := .ofList <| (once_each (keeping.toList.flatMap (·.2))).map fun word =>
    (word, (named_so word).flatMap fun place => ((funcs[place - taken]?).map (everywhere (slotMade bases functions_built) ·.body)).getD [])
  let types_there := (typesOf m).toArray
  /- the struct of a function that keeps nothing: of the empty ones the one the code makes -/
  let nothing_kept := m.funcs.findSome? fun f => seek (fun | .STRUCT_NEW x :: _ => if types_there[x.toNat]? matches some (.SUB _ _ (.STRUCT [])) then some x else none | _ => none) f.body
  let held := heldNamed m words cases (classes.map fun (word, one) => (word, one.place)) lists_named
  let Found := (String × Closure) × List (String × Kind) × List Entry
  let first_own (one : Found) : Nat := (one.1.2.owns.head?.map (·.place.toNat)).getD 0
  /- `named_as` is the name of the function in the emitted code: of a function made for several types each has one, and all are the one value -/
  let known (key : String) (names_kept : List String) (named_as : String := key) : List Found := ((do
    let (takes, gives, held) ← closureNamed named_as
    let spelled := withoutPlaces s!"({", ".intercalate takes}) -> {gives}"
    let kind := kindNamed spelled
    let own_name := Language.Wasm.shared "λ" ("function" :: takes.map kindNamed) (kindNamed gives)
    let takes ← takes.mapM named
    let gives ← named gives
    let held ← held.mapM named
    if held.length ≠ names_kept.length then none
    let made (slots : List (Nat × String)) (inner : Option typeidx) (own : Signature) : String × Closure := (key, ⟨slots, names_kept.zip held, inner, [own]⟩)
    let placed := (adapters_named.getD (unconditioned s!"adapter {withoutPlaces named_as} {spelled}") []).filterMap fun (slot, x, f) => (do
      let inner := f.body.findSome? fun | .REF_CAST ⟨.REF _ (.typeuse (._IDX inner)), _⟩ => some inner | _ => none
      let own ← f.body.findSome? fun | .CALL own => some own | _ => none
      let more : List Entry ← match inner with
        | none => if (named_so (inForms key)).contains own.toNat then some [] else (body own).map fun g => [(key, ⟨own, takes, gives⟩, g)]
        | some _ => (body own).map fun g => [(key, ⟨own, .inner key :: takes, gives⟩, g)]
      return (made [(slot, kind)] inner ⟨own, if inner.isSome then .inner key :: takes else takes, gives⟩, [(kind, ⟨takes, gives, f.typeidx_⟩)], (handing, ⟨x, .function kind :: takes, gives⟩, f) :: more) : Option Found)
    /- one that is only called by its own name has no place in the table -/
    let near := (named_so own_name).filterMap fun place => (do
      let own := UInt32.ofNat place
      if handed_on.contains own then none
      let g ← body own
      let inner ← if held.isEmpty then nothing_kept else g.body.findSome? fun | .STRUCT_GET none x _ => some x | _ => none
      return (made [] (some inner) ⟨own, .inner key :: takes, gives⟩, [], [(key, ⟨own, .inner key :: takes, gives⟩, g)]) : Option Found)
    /- of several of one name the emitted code has them in the program's order -/
    let before := namesakes.getD key 0
    let placed := placed.mergeSort fun one other => first_own one ≤ first_own other
    let placed := placed.drop before ++ placed.take before
    /- and the code around it, where that has a name of its own, says its place in the table -/
    let placing (one : Found) : Bool := (keeping.getD key []).any fun word => one.1.2.slots.any ((slots_made.getD word []).contains ·.1)
    return placed.filter placing ++ placed.filter (!placing ·) ++ near) : Option (List Found)).getD []
  /- the kinds only a parameter or a field names: their function's type is the one that takes and gives the same after the function itself -/
  let same_type (one other : valtype) : Bool := match one, other with
    | .reftype (.REF _ one), .reftype (.REF _ other) => one == other
    | _, _ => one == other
  let types_named := once_each ((((once_each (program.functions.map (·.key) ++ (bodiesOf program).flatMap calledIn)).flatMap typesNamed ++ parts_named).map kindNamed).filter (·.startsWith "("))
  let kinds_named : List (String × Kind) := types_named.filterMap fun kind => do
    let (_, takes, gives) ← headed kind
    let takes ← takes.mapM held
    let gives ← if gives = "ø" then some (Ty.nothing, []) else (held gives).map fun (type, one) => (type, [one])
    let place ← (typesOf m).findIdx? fun
      | .SUB _ _ (.FUNC (own :: given) given_back) => own matches .reftype (.REF _ (.abs .ANY)) && given.length = takes.length && (given.zip takes).all (fun (one, other) => same_type one other.2) &&
          given_back.length = gives.2.length && (given_back.zip gives.2).all fun (one, other) => same_type one other
      | _ => false
    return (kind, ⟨takes.map (·.1), gives.1, UInt32.ofNat place⟩)
  let candidates := (used.map fun (key, names) => known key names).filter (!·.isEmpty)
  let slots := Std.HashSet.ofList (candidates.flatMap fun several => several.flatMap fun one => one.1.2.slots.map (·.1))
  let built_there := functions_built.filter fun (slot, _) => slots.contains slot
  /- the functions as values, each with the code and the places that are right for it beside these entries -/
  let chosen_among (all : List Entry) : List Found × Places × List Entry :=
    let closed (chosen : List Found) : Places × List Entry :=
      let standing : Std.HashMap Nat (List String) := chosen.foldr (init := {}) fun one there => if one.1.2.captured.isEmpty then one.1.2.slots.foldl (init := there) fun there (slot, _) => there.insert slot (one.1.1 :: there.getD slot []) else there
      ({ places with closures := .of (chosen.map (·.1)), built := places.built ++ built_there.flatMap fun (slot, x) => (standing.getD slot []).map (.function ·, x), kinds := .of (once_each (chosen.flatMap (·.2.1) ++ kinds_named)) }, all ++ helpers ++ chosen.flatMap (·.2.2))
    let seen (chosen : List Found) : Places × Looked := let (places, entries) := closed chosen; (places, tables entries)
    let right (there : Places × Looked) (one : Found) : Bool := there.2.closure_right there.1 one.1.1 one.1.2
    /- the same without one of them -/
    let without (there : Places × Looked) (gone : Found) : Places × Looked :=
      ({ there.1 with
          closures := there.1.closures.without gone.1.1
          built := there.1.built.filter fun (made, _) => match made with | .function key => key ≠ gone.1.1 | _ => true },
        { there.2 with named := fun key => (there.2.named key).filter fun entry => !gone.2.2.any fun old => old.1 = entry.1 && old.2.1.place = entry.2.1.place })
    /- and with one more -/
    let beside (there : Places × Looked) (one : Found) : Places × Looked :=
      ({ there.1 with
          closures := there.1.closures.put one.1.1 one.1.2
          built := (if one.1.2.captured.isEmpty then (built_there.filter fun (slot, _) => one.1.2.slots.any (·.1 = slot)).map fun (_, x) => (.function one.1.1, x) else []) ++ there.1.built
          kinds := one.2.1.foldr (init := there.1.kinds) fun (word, kind) kinds => kinds.put word kind },
        let named := fun key => there.2.named key ++ one.2.2.filter (·.1 = key)
        { there.2 with named, handed := fun number => (named handing).filter (·.place_number == number) })
    /- one that keeps another is right only beside the right one of that: as many rounds as change something -/
    let rec settled (fuel : Nat) (chosen : List Found) : List Found := match fuel with
      | 0 => chosen
      | fuel + 1 =>
        let there := seen chosen
        let right_now := right there
        let (next, changed) := (candidates.zip chosen).foldl (init := ([], false)) fun (next, changed) (several, one) =>
          let others := Thunk.mk fun _ => without there one
          if right_now one then (next.concat one, changed) else match several.find? fun other => right (beside others.get other) other with
            | some better => (next.concat better, true)
            | none => (next.concat one, changed)
        if changed then settled fuel next else next
    /- one may stand in the table again for a copy of its function, and be there once for each of several types: every place that is right is one of its -/
    let widened (chosen : List Found) : List Found :=
      let there := seen chosen
      (candidates.zip chosen).map fun ((several, one) : List Found × Found) =>
        let others : List Found := (made_for.getD (made_word one.1.1) []).filter (· ≠ one.1.1) |>.flatMap fun other => known one.1.1 (one.1.2.captured.map (·.1)) other
        let others_there := Thunk.mk fun _ => without there one
        (several ++ others).foldl (init := one) fun (one other : Found) =>
          if other.1.2.kept ≠ one.1.2.kept ∨ other.1.2.slots.all one.1.2.slots.contains ∧ other.1.2.owns.all one.1.2.owns.contains then one else
            let both : Found := ((one.1.1, { one.1.2 with slots := one.1.2.slots ++ other.1.2.slots, owns := (one.1.2.owns ++ other.1.2.owns).eraseDups }), one.2.1 ++ other.2.1, one.2.2 ++ other.2.2)
            let (places, look) := beside others_there.get both
            if look.closure_right places both.1.1 both.1.2 ∧ ((look.named one.1.1).filter fun (_, own, _) => own ∈ other.1.2.owns).all (look.entry_right places) then both else one
    /- one that keeps another in a place of its copy is right only beside all places of that; what is right in none goes -/
    let chosen := (widened ∘ settled 10 ∘ widened ∘ settled 10) (candidates.filterMap List.head?)
    let there := seen chosen
    let chosen := (candidates.zip chosen).filterMap fun (several, one) => if several.length = 1 ∨ right there one then some one else none
    (chosen, closed chosen)
  /- of several of one name one is another's: chosen again without the copies refused beside a right one -/
  let (_, places_first, first) := chosen_among all
  let look := tables first
  let right := Std.HashSet.ofList ((first.filter (look.entry_right places_first)).map (·.1))
  let (chosen, places, entries) := chosen_among (all.filter fun entry => !right.contains entry.1 || look.entry_right places_first entry)
  /- refused for its own code, not for a function it calls: no copy of it in the module is what its forms say -/
  let look := tables entries
  let (right, other) := entries.partition (look.entry_right places)
  let right := Std.HashSet.ofList (right.map (·.1))
  let own := Std.HashSet.ofList ((other.map (·.1)).filter (!right.contains ·) ++ (places.closures.items.filter fun (key, made) => !look.closure_right places key made).map (·.1))
  let (places, entries) := accepted tables (loosened tables places entries) entries
  let known_here := Std.HashSet.ofList (all.map (·.1))
  let all := all ++ (chosen.flatMap (·.2.2)).filter fun (key, _) => key ≠ handing ∧ !known_here.contains key
  let known_here := Std.HashSet.ofList (all.map (·.1))
  let read_right := Std.HashSet.ofList (entries.map (·.1))
  logInfo m!"compiled right: {(program.functions.filter fun f => read_right.contains f.key).length} of the program's {program.functions.length} functions, {(program.functions.filter fun f => known_here.contains f.key).length} of them over types known here{"".intercalate (all.map fun (key, _) => if read_right.contains key then s!"\n  {inForms key}" else s!"\n  not {inForms key}{if own.contains key then ": its own code" else ""}")}"
  let short_of (key : String) := short.getD key key
  let written (name : Name) (type value : Expr) := defined name type (retold short_of value)
  Elab.Command.liftTermElabM do
    /- each function has a name of its own, for whatever finds it -/
    let all ← entries.zipIdx.mapM fun (entry, at_) => do
      let own := name.getId ++ .mkSimple s!"entry_{at_}"
      written own (toTypeExpr Entry) (toExpr entry)
      return mkConst own
    let listed (among : List Expr) := among.foldr (mkApp3 (mkConst ``List.cons [0]) (toTypeExpr Entry)) (mkApp (mkConst ``List.nil [0]) (toTypeExpr Entry))
    written (name.getId ++ `entries) (toTypeExpr (List Entry)) (listed all)
    let by_row := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder].map places.slow
    let slows := by_row.flatten ++ places.digits
    let halved := by_row.all (!·.isEmpty) && slows.all fun x => entries.any fun (_, signature, _) => signature.place = x
    /- a table is written with the tree that finds what stands under a key; the whole module's, of whose halves each has its own, is only a list -/
    let table {α : Type} [ToExpr α] (part : Name) (table : Table α) : MetaM Expr := do
      if part.getPrefix = name.getId ∧ halved then return mkApp2 (mkConst ``Table.of) (toTypeExpr α) (toExpr table.items)
      let entry := toTypeExpr (String × α)
      let (list, tree) := (part.appendAfter "_items", part.appendAfter "_index")
      written list (toTypeExpr (List (String × α))) (toExpr table.items)
      let (type, items) := (toTypeExpr α, mkConst list)
      indexed_by_key tree entry (.lam `one entry (mkApp3 (mkConst ``Prod.fst [0, 0]) (mkConst ``String) type (.bvar 0)) .default) items
      return mkApp4 (mkConst ``Table.mk) type items (mkApp2 (mkConst ``Table.indexed) type (mkConst tree)) (mkApp5 (mkConst ``Table.indexed_is) type items (mkConst tree) (mkRawNatLit (bits_for table.items.length)) (mkConst (tree.appendAfter "_is")))
    let shelf (part : Name) (shelf : Shelf funcidx) : MetaM Expr := do
      let type := toTypeExpr funcidx
      if part.getPrefix = name.getId ∧ halved then return mkApp2 (mkConst ``Shelf.of) type (toExpr shelf.items)
      let (list, tree) := (part.appendAfter "_items", part.appendAfter "_index")
      written list (toTypeExpr (List funcidx)) (toExpr shelf.items)
      let (items, index) := (mkConst list, mkConst tree)
      indexed_by_place tree type items
      return mkApp4 (mkConst ``Shelf.mk) type items (mkApp2 (mkConst ``Index.at_) type index) (mkApp5 (mkConst ``Shelf.indexed_is) type items index (mkRawNatLit (bits_for shelf.items.length)) (mkConst (tree.appendAfter "_is")))
    let row := mkConst ``Row
    let cases := [Row.below, .not_above, .above, .not_below, .sum, .difference, .product, .quotient, .remainder, .both, .either, .differing, .shift_left, .shift_right].map fun r => toExpr (slow r)
    let slow := Expr.lam `row row (mkAppN (mkConst ``Row.rec [1]) (#[.lam `row row (toTypeExpr (List funcidx)) .default] ++ cases.toArray ++ #[.bvar 0])) .default
    let write (part : Name) (places : Places) := do written (part ++ `places) (mkConst ``Places) (mkAppN (mkConst ``Places.mk) #[slow, ← table (part ++ `texts) places.texts, toExpr places.built, toExpr places.spelling, ← table (part ++ `literals) places.literals, toExpr places.outward, toExpr places.raise, toExpr places.catching, toExpr places.digits, toExpr places.large, toExpr places.equal, toExpr places.join, toExpr places.tells, ← table (part ++ `cases) places.cases, ← table (part ++ `classes) places.classes, toExpr places.lists, toExpr places.refusals, ← table (part ++ `bounds) places.bounds, ← table (part ++ `wants) places.wants, toExpr places.kept, ← table (part ++ `shared) places.shared, ← table (part ++ `closures) places.closures, toExpr places.closing, toExpr places.bases, ← shelf (part ++ `table) places.table, ← table (part ++ `kinds) places.kinds, toExpr places.boxes, toExpr places.root])
    write name.getId places
    /- the two halves of a module that keeps big ints: the runtime, which is what its slow words and the reading of a number's digits call, with the variables and constants that code reads, and the program -/
    if halved then
      let runs := reached (fun x => funcs[x.toNat - taken]?) (slotMade bases functions_built) tabled [] slows
      let reads := (runs.filterMap fun x => funcs[x.toNat - taken]?).flatMap fun f => everywhere (fun | .GLOBAL_GET x :: _ => some x | _ => none) f.body
      let all_entries := entries
      let half (part : Name) (runtime : Bool) := do
        /- a function used as a value may stand in both halves: the runtime's has the places it reaches -/
        let reached_of (made : Closure) : Closure := { made with slots := made.slots.filter fun (slot, _) => (tabled[slot]?).any runs.contains, owns := made.owns.filter (runs.contains ·.place) }
        let (places, entries) := accepted tables { places with
          closures := if runtime then .of ((places.closures.items.map fun (key, made) => (key, reached_of made)).filter (!·.2.owns.isEmpty)) else places.closures
          kept := places.kept.filter fun one => reads.contains one.held == runtime
          shared := places.shared.filter fun (_, one) => reads.contains one.held == runtime
          equal := places.equal.filter fun x => !runtime || runs.contains x
          digits := places.digits.filter fun _ => !runtime
          join := places.join.filter fun x => !runtime || runs.contains x
          tells := places.tells.filter fun x => !runtime || runs.contains x } (entries.filter fun (_, signature, _) => !runtime || runs.contains signature.place)
        write (name.getId ++ part) places
        /- two functions of one code stand at one place, and only one of them may be right here -/
        let there := Std.HashSet.ofList (entries.map fun (key, signature, _) => (key, signature.place.toNat))
        let among := all_entries.map fun (key, signature, _) => there.contains (key, signature.place.toNat)
        written (name.getId ++ part ++ `entries) (toTypeExpr (List Entry)) (listed (standing among all))
        return Std.HashSet.ofList (entries.map (·.1))
      let in_runtime ← half `runtime true
      let in_program ← half `program false
      /- what reads the runtime's own variables, as the text of a big int does, and what calls it is right in the whole module and in neither half -/
      let in_neither := (once_each (all_entries.map (·.1))).filter fun key => !in_runtime.contains key && !in_program.contains key
      let apart := Std.HashSet.ofList in_neither
      let itself (key : String) : Bool := (look.function key).any fun f => (calledIn f.body ++ (closedIn f.body).map (·.1)).all (!apart.contains ·)
      logInfo m!"in neither half: {in_neither.length} of {(once_each (all_entries.map (·.1))).length} functions{"".intercalate (in_neither.map fun key => s!"\n  {inForms key}{if itself key then ": itself" else ""}")}"
    let raising := places.raise.head?.bind fun place => funcs[place.toNat - taken]?
    written (name.getId ++ `raising) (toTypeExpr (Option func)) (toExpr raising)
end Language.Wasm
