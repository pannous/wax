/- What the environment's log of declarations says of the world the rules speak of. -/
import heading
import turns
import limbs
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- These items are constants of these ids. -/
def AllNamed (objects : List Object) (ids : List Int) (items : List Value) : Prop := items.length = ids.length ∧ ∀ (place : Nat) id, ids[place]? = some id → ∃ item, items[place]? = some item ∧ Named objects id item
/-- What a recursor's record says. -/
def Recurs (objects : List Object) (value : Value) (facts : Recursor) : Prop := ∃ address of_ cases fields rules, ∃ parameters motives minors : Nat, value = .object address ∧
  objects[address]? = some (.record "RecursorFacts" [("of", of_), ("cases", .object cases), ("fields", .object fields), ("parameters", .int parameters), ("motives", .int motives), ("minors", .int minors), ("indices", .int facts.indices), ("rules", rules), ("k", .truth facts.k)]) ∧
  Named objects facts.of of_ ∧ (∃ items, objects[cases]? = some (.list items) ∧ AllNamed objects facts.cases items) ∧ objects[fields]? = some (.list (facts.fields.map fun (count : Nat) => .int count)) ∧ AllHeld objects facts.rules rules ∧
  facts.shared = parameters + motives + minors
/-- A list of these, one by one. -/
def Each (objects : List Object) {α : Type} (holds : α → Value → Prop) (all : List α) (value : Value) : Prop := ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧
  items.length = all.length ∧ ∀ (place : Nat) one, all[place]? = some one → ∃ item, items[place]? = some item ∧ holds one item
theorem Each.seen {objects others : List Object} {α : Type} {holds holds' : α → Value → Prop} {all : List α} {value : Value} (sees : Sees objects others) (each : ∀ one value, holds one value → holds' one value) (h : Each objects holds all value) : Each others holds' all value := by
  obtain ⟨address, items, rfl, there, long, all⟩ := h
  exact ⟨address, items, rfl, sees there (by nofun), long, fun place one is => let ⟨item, at_, held⟩ := all place one is; ⟨item, at_, each _ _ held⟩⟩
/-- A list that begins with these, one by one: what comes after them is of the types added for the containers the block nests in. -/
def Begins (objects : List Object) {α : Type} (holds : α → Value → Prop) (all : List α) (value : Value) : Prop := ∃ address items, value = .object address ∧ objects[address]? = some (.list items) ∧
  all.length ≤ items.length ∧ ∀ (place : Nat) one, all[place]? = some one → ∃ item, items[place]? = some item ∧ holds one item
theorem Begins.seen {objects others : List Object} {α : Type} {holds holds' : α → Value → Prop} {all : List α} {value : Value} (sees : Sees objects others) (each : ∀ one value, holds one value → holds' one value) (h : Begins objects holds all value) : Begins others holds' all value := by
  obtain ⟨address, items, rfl, there, long, all⟩ := h
  exact ⟨address, items, rfl, sees there (by nofun), long, fun place one is => let ⟨item, at_, held⟩ := all place one is; ⟨item, at_, each _ _ held⟩⟩
/-- A case as it is written in its type. -/
def Cased (objects : List Object) (case : Case) (value : Value) : Prop := ∃ address name type, value = .object address ∧ objects[address]? = some (.record "WrittenCase" [("name", .text name), ("type", type)]) ∧ Held objects case.type type
def Familied (objects : List Object) (family : Family) (value : Value) : Prop := ∃ address name type cases, value = .object address ∧
  objects[address]? = some (.record "BlockType" [("name", .text name), ("type", type), ("cases", cases)]) ∧ (∃ header, Held objects header type) ∧ Each objects (Cased objects) family.cases cases
/-- What the record of a block's facts says, each type's and case's own at its place. -/
def Blocks (objects : List Object) (block : Block) (value : Value) : Prop := ∃ address fields written levels families constants indices counts ids, value = .object address ∧ objects[address]? = some (.record "InductiveFacts" fields) ∧
  fields.lookup "block" = some (.object written) ∧ objects[written]? = some (.record "InductiveBlock" [("levels", levels), ("parameters", .int block.parameters), ("types", families)]) ∧ Items objects (block.levels.map .text) levels ∧
  Each objects (Familied objects) block.families families ∧
  fields.lookup "types" = some constants ∧ Each objects (fun family => Named objects family.id) block.families constants ∧
  fields.lookup "indices" = some indices ∧ Begins objects (fun family value => value = .int (family.indices : Nat)) block.families indices ∧
  fields.lookup "fields" = some counts ∧ Begins objects (fun family => Each objects (fun case value => value = .int (case.fields : Nat)) family.cases) block.families counts ∧
  fields.lookup "cases" = some ids ∧ Each objects (fun family => Each objects (fun case value => value = .int case.id) family.cases) block.families ids ∧
  fields.lookup "structure" = some (.truth block.plain)
theorem Cased.seen {objects others : List Object} {case : Case} {value : Value} (sees : Sees objects others) (h : Cased objects case value) : Cased others case value := by
  obtain ⟨address, name, type, rfl, there, held⟩ := h; exact ⟨address, name, type, rfl, sees there (by nofun), held.seen sees⟩
theorem Familied.seen {objects others : List Object} {family : Family} {value : Value} (sees : Sees objects others) (h : Familied objects family value) : Familied others family value := by
  obtain ⟨address, name, type, cases, rfl, there, ⟨header, held⟩, listed⟩ := h; exact ⟨address, name, type, cases, rfl, sees there (by nofun), ⟨header, held.seen sees⟩, listed.seen sees fun _ _ => Cased.seen sees⟩
theorem Blocks.seen {objects others : List Object} {block : Block} {value : Value} (sees : Sees objects others) (h : Blocks objects block value) : Blocks others block value := by
  obtain ⟨address, fields, written, levels, families, constants, indices, counts, ids, rfl, there, block_is, block_there, ⟨list, rfl, names⟩, a, b, c, d, e, f, g, h, i, j⟩ := h
  exact ⟨address, fields, written, _, _, constants, indices, counts, ids, rfl, sees there (by nofun), block_is, sees block_there (by nofun), ⟨list, rfl, sees names (by nofun)⟩, a.seen sees fun _ _ => Familied.seen sees,
    b, c.seen sees fun _ _ => Named.seen sees, d, e.seen sees fun _ _ h => h, f, g.seen sees fun _ _ h => h.seen sees fun _ _ h => h, h, i.seen sees fun _ _ h => h.seen sees fun _ _ h => h, j⟩
/-- What a declaration's kind says. A type, a case and an assumption compute by nothing. -/
inductive Kinded (objects : List Object) : Value → Kind → Prop
  | postulate : Kinded objects (.case (case% "Axiom") []) .postulate
  | definition : Held objects value x → Kinded objects (.case (case% "Defined") [x]) (.value value)
  | theorem_ : Held objects value x → Kinded objects (.case (case% "Theorem") [x]) (.value value)
  | opaque : Kinded objects (.case (case% "Opaque") [x]) .opaque
  | recursor : Recurs objects x facts → Kinded objects (.case (case% "Recursor") [x]) (.recursor facts)
  | type : Kinded objects (.case (case% "Inductive") [x]) .postulate
  | case {fields : Nat} : Named objects of x → Kinded objects (.case (case% "Constructor") [x, place, .int fields]) (.case of fields)
  | quotient (part : String) : part ≠ case% "Lift" → part ≠ case% "Induct" → Kinded objects (.case (case% "Quotient") [.case part []]) .postulate
  | lift : Kinded objects (.case (case% "Quotient") [.case (case% "Lift") []]) (.quotient .lift)
  | induct : Kinded objects (.case (case% "Quotient") [.case (case% "Induct") []]) (.quotient .induct)
  | joined : Kinded objects (.case (case% "Row") [.text "text.join"]) (.texts .joined)
  | compared : Kinded objects (.case (case% "Row") [.text "text.equal"]) (.texts .equal)
  | row (operation : String) : operation ≠ "text.join" → operation ≠ "text.equal" → Kinded objects (.case (case% "Row") [.text operation]) .postulate
/-- What the record of a declaration says. -/
def Declares (objects : List Object) (declared : Declared) (value : Value) : Prop := ∃ address name levels type kind, value = .object address ∧
  objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", levels), ("type", type), ("kind", kind)]) ∧ Items objects (declared.levels.map .text) levels ∧ Held objects declared.type type ∧ Kinded objects kind declared.kind
/-- The shared variables a form reads. -/
partial def _root_.Language.Forms.shares : Form → List String
  | .shared key => [key]
  | .count _ a b | .loop a b | .put a _ b | .tried a _ b => shares a ++ shares b
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => forms.flatMap shares
  | .set _ form | .give form | .get form _ | .share _ form => shares form
  | .kept key form => key :: shares form
  | .choose a b c => shares a ++ shares b ++ shares c
  | .apply form forms | .fits form _ forms | .sifts form _ forms => shares form ++ forms.flatMap shares
  | _ => []
open Lean Elab Term in
/-- The key of the shared variable of this name that a function of `exported` reads. -/
elab "shared% " name:str " ∈ " signature:str : term => do
  let exported ← exportedProgram
  let some function := (functionKey (← exportedTitles) exported signature.getString).bind exported.function | throwError "no one function {signature}"
  let titles ← exportedTitles
  match (shares function.body).eraseDups.filter (titled titles · == name.getString) with
  | [key] => return mkStrLit key
  | _ => throwError "no one shared variable {name}"
/-- The table of the operations on texts, which all share: each row's name and what it does. A map of so few keys has no slots. -/
def TextRows (objects : List Object) (value : Value) : Prop := ∃ map keys values slots, value = .object map ∧
  objects[map]? = some (.record "map<text, text>" [("keys", .object keys), ("values", .object values), ("slots", .object slots)]) ∧
  objects[keys]? = some (.list [.text "text.equal", .text "text.join"]) ∧ objects[values]? = some (.list [.text "equal(text, text)", .text "joined(text, text)"]) ∧ objects[slots]? = some (.list [])
theorem TextRows.seen {objects others : List Object} {value : Value} (sees : Sees objects others) (h : TextRows objects value) : TextRows others value := by
  obtain ⟨map, keys, values, slots, rfl, a, b, c, d⟩ := h
  exact ⟨map, keys, values, slots, rfl, sees a (by nofun), sees b (by nofun), sees c (by nofun), sees d (by nofun)⟩
theorem Whole.seen {objects others : List Object} {n : Nat} {value : Value} (h : Whole objects n value) (sees : Sees objects others) : Whole others n value := by
  obtain ⟨limbs, ⟨address, list, rfl, record, there, _⟩, is⟩ := h
  exact ⟨limbs, ⟨address, list, rfl, sees record (by nofun), sees there (by nofun), trivial⟩, is⟩
/-- A count an equation speaks of: which variable, and its name where it is bound. -/
def Quantifies (objects : List Object) (id : Int) (binder : String) (value : Value) : Prop := ∃ address, value = .object address ∧ objects[address]? = some (.record "Quantified" [("id", .int id), ("binder", .text binder)])
theorem Quantifies.seen {objects others : List Object} {id : Int} {binder : String} {value : Value} (h : Quantifies objects id binder value) (sees : Sees objects others) : Quantifies others id binder value :=
  let ⟨address, is, there⟩ := h; ⟨address, is, sees there (by nofun)⟩
/-- What each constant the checker keeps once is; a check begins when all of them are kept. -/
structure Constants (objects : List Object) (shared : List (String × Value)) : Prop where
  none : ∃ value, shared.lookup (shared% "ZERO () -> Magnitude" ∈ "ZERO () -> Magnitude") = some value ∧ Whole objects 0 value
  one : ∃ value, shared.lookup (shared% "ONE () -> Magnitude" ∈ "ONE () -> Magnitude") = some value ∧ Whole objects 1 value
  largest : ∃ value, shared.lookup (shared% "LARGEST_MAGNITUDE () -> Magnitude" ∈ "LARGEST_MAGNITUDE () -> Magnitude") = some value ∧ Whole objects 9223372036854775807 value
  power : ∃ value, shared.lookup (shared% "POWER_LARGEST () -> Magnitude" ∈ "POWER_LARGEST () -> Magnitude") = some value ∧ Whole objects 16777216 value
  prop : ∃ value, shared.lookup (shared% "PROP () -> Term" ∈ "PROP () -> Term") = some value ∧ Held objects (.sort .zero) value
  level : shared.lookup (shared% "TYPE_LEVEL () -> Level" ∈ "TYPE_LEVEL () -> Level") = some (Level.held (.successor .zero))
  first : ∃ value, shared.lookup (shared% "FOR_M () -> Quantified" ∈ "FOR_M () -> Quantified") = some value ∧ Quantifies objects 1 "m" value
  second : ∃ value, shared.lookup (shared% "FOR_N () -> Quantified" ∈ "FOR_N () -> Quantified") = some value ∧ Quantifies objects 2 "n" value
theorem Constants.seen {objects others : List Object} {shared : List (String × Value)} (h : Constants objects shared) (sees : Sees objects others) : Constants others shared :=
  ⟨h.none.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.one.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.largest.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.power.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.prop.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.level, h.first.imp fun _ is => ⟨is.1, is.2.seen sees⟩, h.second.imp fun _ is => ⟨is.1, is.2.seen sees⟩⟩
/-- The case of the enum that names a shortcut. -/
def Shortcut.named : Shortcut → String
  | .add => case% "Add" | .subtract => case% "Subtract" | .multiply => case% "Multiply" | .power => case% "Power" | .equal => case% "Equal"
  | .atMost => case% "AtMost" | .divide => case% "Divide" | .remainder => case% "Remainder" | .difference => case% "Difference"
/-- The objects seen are these, and those of the roll stand as it says. -/
structure Shows (roll : List (Nat × Object)) (seen objects : List Object) : Prop where
  sees : Sees seen objects
  roll : ∀ one ∈ roll, objects[one.1]? = some one.2
theorem Shows.before {roll : List (Nat × Object)} {seen others objects : List Object} (h : Shows roll others objects) (sees : Sees seen others) : Shows roll seen objects := ⟨sees.then h.sees, h.roll⟩
/-- A roll that has all of another shows what the other shows. -/
theorem Shows.fewer {roll others : List (Nat × Object)} {seen objects : List Object} (h : Shows others seen objects) (all : ∀ one ∈ roll, one ∈ others) : Shows roll seen objects := ⟨h.sees, fun one among => h.roll one (all one among)⟩
/-- An object that stands among the seen or on the roll. -/
def Stood (roll : List (Nat × Object)) (seen : List Object) (address : Nat) (object : Object) : Prop := ∀ objects, Shows roll seen objects → objects[address]? = some object
theorem Stood.seen {roll others : List (Nat × Object)} {seen seen' : List Object} {address : Nat} {object : Object} (h : Stood roll seen address object) (back : ∀ after, Shows others seen' after → Shows roll seen after) : Stood others seen' address object :=
  fun _ shows => h _ (back _ shows)
/-- The functions bound to shortcuts are the world's. -/
def Bounds (world : World) (roll : List (Nat × Object)) (objects : List Object) (value : Value) : Prop := ∃ address items, value = .object address ∧ Stood roll objects address (.list items) ∧
  ∀ item ∈ items, ∃ bound function statements id, ∃ shortcut : Shortcut, item = .object bound ∧ objects[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case shortcut.named []), ("statements", statements)]) ∧
    Named objects id function ∧ id ≠ 0 ∧ world.shortcut id shortcut ∧ ∃ terms, AllHeld objects terms statements
theorem Bounds.seen {world : World} {roll others' : List (Nat × Object)} {objects others : List Object} {value : Value} (h : Bounds world roll objects value) (sees : Sees objects others) (back : ∀ after, Shows others' others after → Shows roll objects after) : Bounds world others' others value := by
  obtain ⟨address, items, rfl, there, each⟩ := h
  exact ⟨address, items, rfl, there.seen back, fun item among => let ⟨bound, function, statements, id, shortcut, is, record, named, a, b, terms, held⟩ := each item among; ⟨bound, function, statements, id, shortcut, is, sees record (by nofun), named.seen sees, a, b, terms, held.seen sees⟩⟩
/-- The field holds the term. -/
def Reads (objects : List Object) (fields : List (String × Value)) (name : String) (term : Term) : Prop := ∃ value, fields.lookup name = some value ∧ Held objects term value
theorem Reads.seen {objects others : List Object} {fields : List (String × Value)} {name : String} {term : Term} (h : Reads objects fields name term) (sees : Sees objects others) : Reads others fields name term :=
  let ⟨value, is, held⟩ := h; ⟨value, is, held.seen sees⟩
/-- `(T: Sort(u)) -> (a: T) -> equality(T, a, a)`. -/
def Term.reflexive (level : Level) (equality : Term) : Term := .pi (.sort level) (.pi (.bound 0) (equality.applied [.bound 1, .bound 0, .bound 0]))
/-- The block's one type is an equality: what its one case makes is that a value is itself. -/
def Block.Equates (block : Block) (key : Int) : Prop := ∃ u family case, block.levels = [u] ∧ block.parameters = 2 ∧ block.families = [family] ∧ family.cases = [case] ∧ case.type = Term.reflexive (.parameter u) (.constant key [.parameter u])
/-- The term is an equality of the world, at some levels. -/
def World.Equality (world : World) (term : Term) : Prop := ∃ id levels block, term = .constant id levels ∧ world.block id = some block ∧ block.Equates id
/-- What is said of counts in the environment, in a record it changes. -/
def Numbers (world : World) (counting : Counting) (roll : List (Nat × Object)) (objects : List Object) (value : Value) : Prop := ∃ address fields shortcuts truth equality, value = .object address ∧ Stood roll objects address (.record "Numbers" fields) ∧
  Reads objects fields "number" counting.number ∧ Reads objects fields "zero" counting.zero ∧ Reads objects fields "successor" counting.successor ∧ Reads objects fields "yes_case" counting.yes ∧ Reads objects fields "no_case" counting.no ∧
  fields.lookup "shortcuts" = some shortcuts ∧ Bounds world roll objects shortcuts ∧ Reads objects fields "truth" truth ∧ Reads objects fields "equality" equality ∧ world.Equality equality ∧ world.truths = some (counting.yes, counting.no)
theorem Numbers.seen {world : World} {counting : Counting} {roll others' : List (Nat × Object)} {objects others : List Object} {value : Value} (h : Numbers world counting roll objects value) (sees : Sees objects others) (back : ∀ after, Shows others' others after → Shows roll objects after) : Numbers world counting others' others value := by
  obtain ⟨address, fields, shortcuts, truth, equality, is, there, a, b, c, d, e, f, g, i, j⟩ := h
  exact ⟨address, fields, shortcuts, truth, equality, is, there.seen back, a.seen sees, b.seen sees, c.seen sees, d.seen sees, e.seen sees, f, g.seen sees back, i.seen sees, j.1.seen sees, j.2⟩
/-- What the environment says of the int's two cases. -/
def Splits (world : World) (objects : List Object) (value : Value) : Prop := ∀ address, value = .object address → ∃ type natural negative sum minus above a b,
  objects[address]? = some (.record "Integers" [("type", type), ("natural", natural), ("negative", negative), ("sum", sum), ("minus", minus), ("not_above", above)]) ∧
  (∀ value ∈ [type, natural, negative, sum, minus, above], ∃ term, Held objects term value) ∧ world.signs = some (a, b) ∧ Held objects a natural ∧ Held objects b negative
theorem Splits.seen {world : World} {objects others : List Object} {value : Value} (h : Splits world objects value) (sees : Sees objects others) : Splits world others value := fun address is =>
  let ⟨type, natural, negative, sum, minus, above, a, b, there, each, known, one, two⟩ := h address is
  ⟨type, natural, negative, sum, minus, above, a, b, sees there (by nofun), fun value among => let ⟨term, is⟩ := each value among; ⟨term, is.seen sees⟩, known, one.seen sees, two.seen sees⟩
/-- The constant is the recursor of a type of two cases without fields, the first `no`, the second `yes`: after the motive come what it gives at each. -/
def World.Chooses (world : World) (no yes : Term) (split : Int) : Prop := ∃ at_no at_yes names type facts, no = .constant at_no [] ∧ yes = .constant at_yes [] ∧ world.declared split = some ⟨names, type, .recursor facts⟩ ∧
  facts.cases = [at_no, at_yes] ∧ facts.fields = [0, 0] ∧ facts.shared = 3 ∧ facts.indices = 0
/-- The term is that recursor, at some levels. -/
def Choosing (world : World) (objects : List Object) (no yes : Term) (value : Value) : Prop := ∃ id levels, Held objects (.constant id levels) value ∧ world.Chooses no yes id
/-- What the environment says of literals, of counts, of the int's cases and of quotients is the world's; it says of counts only where it says of literals. -/
def Speaks (world : World) (roll : List (Nat × Object)) (objects : List Object) (fields : List (String × Value)) : Prop := ∃ literals numbers quotients, fields.lookup "literals" = some literals ∧ fields.lookup "numbers" = some numbers ∧ fields.lookup "quotients" = some quotients ∧
  (literals = .nothing ∧ world.text = none ∧ world.truths = none ∨ ∃ address text truth split yes no b y n t, literals = .object address ∧ objects[address]? = some (.record "Literals" [("text", text), ("truth", truth), ("split", split), ("yes_case", yes), ("no_case", no)]) ∧
    Held objects b text ∧ Held objects y yes ∧ Held objects n no ∧ world.text = some b ∧ world.truths = some (y, n) ∧ Held objects t truth ∧ world.Truth t ∧ Choosing world objects n y split) ∧
  (numbers = .nothing ∧ world.counting = none ∨ ∃ counting : Counting, world.counting = some counting ∧ Numbers world counting roll objects numbers) ∧
  (quotients = .nothing ∧ world.made = none ∨ ∃ address former made id, quotients = .object address ∧ objects[address]? = some (.record "Quotients" [("former", former), ("made", made)]) ∧ Named objects id made ∧ world.made = some id) ∧
  ∃ integers, fields.lookup "integers" = some integers ∧ (integers = .nothing ∧ world.signs = none ∨ ∃ address, integers = .object address) ∧ Splits world objects integers ∧ (literals = .nothing → numbers = .nothing)
theorem Speaks.seen {world : World} {roll others' : List (Nat × Object)} {objects others : List Object} {fields : List (String × Value)} (sees : Sees objects others) (back : ∀ after, Shows others' others after → Shows roll objects after) (h : Speaks world roll objects fields) : Speaks world others' others fields := by
  obtain ⟨literals, numbers, quotients, a, b, c, d, e, f, integers, i, j, k, l⟩ := h
  refine ⟨literals, numbers, quotients, a, b, c, d.imp id ?_, e.imp id fun ⟨counting, known, says⟩ => ⟨counting, known, says.seen sees back⟩, f.imp id ?_, integers, i, j, k.seen sees, l⟩
  · rintro ⟨address, text, truth, split, yes, no, b, y, n, t, is, there, hb, hy, hn, z, w, ht, of, id, levels, hs, chooses⟩
    exact ⟨address, text, truth, split, yes, no, b, y, n, t, is, sees there (by nofun), hb.seen sees, hy.seen sees, hn.seen sees, z, w, ht.seen sees, of, id, levels, hs.seen sees, chooses⟩
  · rintro ⟨address, former, made, id, is, there, named, known⟩
    exact ⟨address, former, made, id, is, sees there (by nofun), named.seen sees, known⟩
/-- A type's declaration has the facts of the world's block; what is declared as anything else is of no block. -/
def Founds (world : World) (objects : List Object) (id : Int) (value : Value) : Prop := ∃ address name levels type kind, value = .object address ∧
  objects[address]? = some (.record "Declaration" [("name", name), ("levels", levels), ("type", type), ("kind", kind)]) ∧ (∀ facts, kind = .case (case% "Inductive") [facts] → ∃ block, world.block id = some block ∧ Blocks objects block facts) ∧ ((∀ facts, kind ≠ .case (case% "Inductive") [facts]) → world.block id = none)
theorem Founds.seen {world : World} {objects others : List Object} {id : Int} {value : Value} (sees : Sees objects others) (h : Founds world objects id value) : Founds world others id value := by
  obtain ⟨address, name, levels, type, kind, rfl, there, each, bare⟩ := h
  exact ⟨address, name, levels, type, kind, rfl, sees there (by nofun), fun facts is => let ⟨block, known, blocks⟩ := each facts is; ⟨block, known, blocks.seen sees⟩, bare⟩
/-! ### An environment beside a check -/

/-- The places that are owned, each with what is there. -/
def rolled (own : Nat → Bool) (objects : List Object) : List (Nat × Object) := ((List.range objects.length).filter own).map fun address => (address, objects[address]?.getD .hidden)
theorem rolled_has {own : Nat → Bool} {objects : List Object} {address : Nat} {object : Object} (is : own address = true) (there : objects[address]? = some object) : (address, object) ∈ rolled own objects :=
  List.mem_map.mpr ⟨address, List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp there).1, is⟩, by simp [there]⟩
theorem rolled_is {own : Nat → Bool} {objects : List Object} {one : Nat × Object} (h : one ∈ rolled own objects) : own one.1 = true ∧ objects[one.1]? = some one.2 := by
  obtain ⟨address, among, rfl⟩ := List.mem_map.mp h
  obtain ⟨low, is⟩ := List.mem_filter.mp among
  exact ⟨is, by simp [List.mem_range.mp low]⟩
theorem rolled_apart {own : Nat → Bool} {objects : List Object} : ((rolled own objects).map (·.1)).Nodup := by
  simp only [rolled, List.map_map, Function.comp_def, List.map_id']
  exact List.nodup_range.filter _
theorem rolled_more {own : Nat → Bool} {objects : List Object} (old : ∀ address, own address = true → address < objects.length) (more : List Object) : rolled own (objects ++ more) = rolled own objects := by
  have none_ : ((List.range more.length).map (objects.length + ·)).filter own = [] := List.filter_eq_nil_iff.mpr fun address among is => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp among; have := old _ is; omega
  simp only [rolled, List.length_append, List.range_add, List.filter_append, none_, List.append_nil]
  exact List.map_congr_left fun address among => by rw [List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp among).1)]
theorem rolled_none {objects : List Object} : rolled (fun _ => false) objects = [] := by simp [rolled]
theorem hide_none {objects : List Object} : hide (fun _ => false) objects = objects := by
  refine List.ext_getElem? fun place => ?_
  simp only [hide, List.getElem?_mapIdx]; cases objects[place]? <;> rfl
theorem Shows.rolled {own : Nat → Bool} {objects : List Object} : Shows (rolled own objects) (hide own objects) objects := ⟨hide_sees, fun _ among => (rolled_is among).2⟩
/-- The environment's log holds the world's declarations, each at its id. One taken back stays there as an assumption that names nothing. The environment, its log and its map stand among these objects or on the roll. -/
def Tells (world : World) (roll : List (Nat × Object)) (seen : List Object) (environment : Value) : Prop := ∃ address fields log items, environment = .object address ∧ (∀ objects, Shows roll seen objects → objects[address]? = some (.record "Environment" fields)) ∧
  fields.lookup "log" = some (.object log) ∧ (∀ objects, Shows roll seen objects → objects[log]? = some (.list items)) ∧
  (∀ (id : Int) value, 0 < id → items[(id - 1).toNat]? = some value → ∃ declared, world.declared id = some declared ∧ Declares seen declared value ∧ Founds world seen id value) ∧ Speaks world roll seen fields ∧
  ∃ map keys values places, fields.lookup "taken_back" = some (.object map) ∧ ∀ objects, Shows roll seen objects → MapOf "map<int, bool>" objects keys values map places

theorem Kinded.seen {objects others : List Object} {value : Value} {kind : Kind} (sees : Sees objects others) (h : Kinded objects value kind) : Kinded others value kind := by
  cases h with
  | definition held => exact .definition (held.seen sees)
  | theorem_ held => exact .theorem_ (held.seen sees)
  | recursor facts =>
    obtain ⟨address, of_, cases, fields, rules, a, b, c, rfl, there, named, ⟨items, listed, long, each⟩, counts, all, sum⟩ := facts
    exact .recursor ⟨address, of_, cases, fields, rules, a, b, c, rfl, sees there (by nofun), named.seen sees, ⟨items, sees listed (by nofun), long, fun place id is => let ⟨item, at_, named⟩ := each place id is; ⟨item, at_, named.seen sees⟩⟩,
      sees counts (by nofun), all.seen sees, sum⟩
  | row operation a b => exact .row operation a b
  | case named => exact .case (named.seen sees)
  | quotient part a b => exact .quotient part a b
  | _ => constructor
theorem Declares.seen {objects others : List Object} {declared : Declared} {value : Value} (sees : Sees objects others) (h : Declares objects declared value) : Declares others declared value := by
  obtain ⟨address, name, levels, type, kind, rfl, there, ⟨list, rfl, names⟩, held, kinded⟩ := h
  exact ⟨address, name, _, type, kind, rfl, sees there (by nofun), ⟨list, rfl, sees names (by nofun)⟩, held.seen sees, kinded.seen sees⟩
theorem Tells.seen {world : World} {roll : List (Nat × Object)} {objects others : List Object} {environment : Value} (sees : Sees objects others) (h : Tells world roll objects environment) : Tells world roll others environment := by
  obtain ⟨address, fields, log, items, rfl, there, log_is, listed, each, speaks, map, keys, values, places, map_is, mapped⟩ := h
  exact ⟨address, fields, log, items, rfl, fun _ shows => there _ (shows.before sees), log_is, fun _ shows => listed _ (shows.before sees), fun id value high is => let ⟨declared, known, says, founds⟩ := each id value high is; ⟨declared, known, says.seen sees, founds.seen sees⟩, speaks.seen sees fun _ shows => shows.before sees,
    map, keys, values, places, map_is, fun _ shows => mapped _ (shows.before sees)⟩
list_words declaration_list "Declaration"

theorem MapOf.seen {kind : String} {objects others : List Object} {keys : List Int} {values : List Value} {map : Nat} {places : Nat × Nat × Nat} (h : MapOf kind objects keys values map places) (sees : Sees objects others) : MapOf kind others keys values map places := by
  obtain ⟨a, b, c, ⟨slots, all, d⟩, rest⟩ := h
  exact ⟨sees a (by nofun), sees b (by nofun), sees c (by nofun), ⟨slots, all, sees d (by nofun)⟩, rest⟩
/-- A declaration found is the world's, a type's with its block. -/
theorem declared_at_founds (depth : Nat) {world : World} {environment : Value} (id : Int) {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) :
    Calls (checking depth) (key% "declared_at (Environment, int) -> Declaration?") [environment, .int id] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ declared, world.declared id = some declared ∧ Declares seen declared value ∧ Founds world seen id value)) := by
  obtain ⟨address, fields, log, items, rfl, there, log_is, listed, each, speaks, map, keys, values, places, map_is, mapped⟩ := h
  have there := there _ shows
  have listed := listed _ shows
  have mapped := mapped _ shows
  refine Calls.right (function := function% "declared_at (Environment, int) -> Declaration?") (by known) (by known) (by rfl) fun depth _ => ?_
  have part := part_is there
  have counts := fun locals post => declaration_list_count (State.mk locals state.globals state.objects state.world) listed post
  straight [part, log_is, map_is, ↓counts, ↓(at_least _ _).calls, ↓(at_most _ _).calls]
  intro high low
  onward truths_has depth id _ (by exact mapped)
  rintro _ _ ⟨rfl, back, rfl, -⟩
  cases back
  · straight [↓(inverted _).calls, part, log_is]
    have item := fun locals => declaration_list_item id (State.mk locals state.globals state.objects state.world) listed
    onward item _
    rintro value _ ⟨rfl, is⟩
    straight []
    exact .inr (each id value (by omega) (is.2 (by omega)))
  · straight [↓(inverted _).calls]
theorem declared_at_is (depth : Nat) {world : World} {environment : Value} (id : Int) {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) :
    Calls (checking depth) (key% "declared_at (Environment, int) -> Declaration?") [environment, .int id] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ declared, world.declared id = some declared ∧ Declares seen declared value)) := by
  refine (declared_at_founds depth id state shows h).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  exact ⟨given.1, given.2.imp _root_.id fun ⟨declared, known, says, _⟩ => ⟨declared, known, says⟩⟩
rests_on declared_at_is

optional_words declaration "Declaration"
theorem declaration_of_is (depth : Nat) {world : World} {environment x : Value} {id : Int} {levels : List Level} {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (hx : Held seen (.constant id levels) x) :
    Calls (checking depth) (key% "declaration_of (Environment, Term) -> Declaration") [environment, x] state (Right fun value after => after = state ∧ ∃ declared, world.declared id = some declared ∧ Declares seen declared value) := by
  obtain ⟨shape, ⟨name, list, rfl, listed⟩, reads⟩ := hx.sight shows.sees
  refine Calls.right (function := function% "declaration_of (Environment, Term) -> Declaration") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [reads]
  onward declared_at_is depth id _ (by exact shows) h
  rintro _ _ ⟨rfl, rfl | ⟨declared, known, says⟩⟩
  · straight [↓declaration_absent.calls]
    exact ⟨refused_never (by rfl), by easily⟩
  · have says' := says
    obtain ⟨address, name', levels', type, kind, rfl, rest⟩ := says
    straight [↓(declaration_there _).calls]
    exact ⟨declared, known, says'⟩
theorem unfolding_is {declared : Declared} {value : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (h : Declares seen declared value) :
    Calls exported (key% "unfolding (Declaration) -> Term?") [value] state (Right fun found after => after = state ∧ (found = .nothing ∨ ∃ term, declared.kind = .value term ∧ Held seen term found)) := by
  obtain ⟨address, name, levels, type, kind, rfl, there, _, _, kinded⟩ := h
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  have part := part_is (sees there (by nofun))
  generalize declared.kind = kind' at kinded
  cases kinded <;> straight [part, List.lookup] <;> exact .inr (by assumption)
rests_on declaration_of_is
rests_on unfolding_is
end Language.Kernel
