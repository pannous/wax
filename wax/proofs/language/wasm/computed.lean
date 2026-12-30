/- Facts about a real module that Lean's kernel computes: the trees its tables are read through, and its functions, some at a time. -/
import checks
import Lean
namespace Language.Wasm
open Lean Elab Command Term Meta
open Language.Forms (Program)

/-- What both sides of an equation come to is the same; nothing but the kernel computes it, and once: `decide +kernel` has it compute the same more than once. The proof carries the wanted type, or the elaborator would compute it too, and is of the left side: only of `left = true` does the kernel compute the left side at once, not a step at a time beside the right. -/
elab "computed" : term <= wanted => do
  let some (type, left, _) := (← whnfR (← instantiateMVars wanted)).eq? | throwError "computed: no equation"
  mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [← getLevel type]) type left) wanted
/-- The kernel's value of a closed term, not further than its first constructor. -/
def computed_to (term : Expr) : MetaM Expr := do match Kernel.whnf (← getEnv) {} term with
  | .ok value => return value
  | .error _ => throwError "the kernel does not compute {term}"
/-- The items of a list, each as it is written there. -/
partial def items_in (list : Expr) : MetaM (Array Expr) := go list #[]
where go (list : Expr) (before : Array Expr) : MetaM (Array Expr) := do match (← computed_to list).getAppFnArgs with
  | (``List.cons, #[_, item, rest]) => go rest (before.push item)
  | (``List.nil, _) => return before
  | (other, _) => throwError "no list: {other}"
/-- So many bits part the items of a tree that nearly each has a leaf of its own. -/
def bits_for (count : Nat) : Nat := count.log2 + 1
/- One after the other: what the kernel works out for several at once takes too much room. -/
def alone (declared : Declaration) : CoreM Unit :=
  withOptions (Elab.async.set · false) (addDecl declared)
def defined (name : Name) (type value : Expr) : CoreM Unit := alone <| .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
def proven (name : Name) (type proof : Expr) : CoreM Unit := alone <| .thmDecl { name, levelParams := [], type, value := proof }
/-- The number of a key and the theorem that says it: each key is computed once, however many tables it stands in, and what that took is let go. -/
def number_proven (key : String) : CoreM (Nat × Expr) := do
  let (name, number) := (`Language.Wasm.key_is ++ .mkSimple key, key_number key)
  unless (← getEnv).contains name do
    proven name (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (.app (mkConst ``key_number) (toExpr key)) (mkRawNatLit number)) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit number))
  return (number, mkConst name)
/-- The numbered items of a type as a list. -/
def numbered_list (type : Expr) (items : Array (Nat × Expr)) : Expr := items.foldr (init := mkApp (mkConst ``List.nil [0]) paired) fun (number, item) rest =>
  mkApp3 (mkConst ``List.cons [0]) paired (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) type (mkRawNatLit number) item) rest
where paired := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) type
/-- The tree of numbered items, written out: what `Index.among` comes to. -/
def index_of (type : Expr) (items : Array (Nat × Expr)) : Nat → Expr
  | 0 => mkApp2 (mkConst ``Index.leaf) type (numbered_list type items)
  | bit + 1 => let (set, unset) := items.partition fun one => Index.bit_of one.1 bit
    mkApp4 (mkConst ``Index.fork) type (mkRawNatLit bit) (index_of type unset bit) (index_of type set bit)
def equal (type left right : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) type left right
def same (type value : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type value
def among (type list : Expr) (bits : Nat) : Expr := mkApp3 (mkConst ``Index.among) type list (mkRawNatLit bits)
/-- `name`, the tree of these items by their numbers, and `name_is`, that it is theirs; `number` gives an item's number and the proof that it is. -/
def indexed (name : Name) (type number_of list : Expr) (number : Expr → MetaM (Nat × Expr)) : MetaM Unit := do
  let keyed ← (← items_in list).mapM fun item => do let (number, is) ← number item; return (number, item, is)
  let items := keyed.map fun (number, item, _) => (number, item)
  let bits := bits_for items.size
  let (index, numbers) := (.app (mkConst ``Index) type, mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) type)
  let (numbers_name, numbers_list) := (name.appendAfter "_numbers", .app (mkConst ``List [0]) numbers)
  defined name index (index_of type items bits)
  defined numbers_name numbers_list (numbered_list type items)
  let numbered := mkApp3 (mkConst ``by_numbers) type number_of
  let nil := mkApp (mkConst ``List.nil [0])
  let cons := mkApp3 (mkConst ``List.cons [0])
  let (_, _, each) := keyed.foldr (init := (nil type, nil numbers, same numbers_list (nil numbers))) fun (number, item, is) (rest, after, before) =>
    (cons type item rest, cons numbers (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) type (mkRawNatLit number) item) after,
      mkAppN (mkConst ``by_numbers_cons) #[type, number_of, item, rest, after, mkRawNatLit number, is, before])
  proven (numbers_name.appendAfter "_are") (equal numbers_list (numbered list) (mkConst numbers_name)) each
  proven (name.appendAfter "_is") (equal index (among type (numbered list) bits) (mkConst name))
    (mkAppN (mkConst ``Index.among_numbered) #[type, mkRawNatLit bits, numbered list, mkConst numbers_name, mkConst name, mkConst (numbers_name.appendAfter "_are"), same index (mkConst name)])
/-- By the numbers of their keys. -/
def indexed_by_key (name : Name) (type key_of list : Expr) : MetaM Unit :=
  indexed name type (.lam `one type (.app (mkConst ``key_number) (mkApp key_of (.bvar 0)).headBeta) .default) list fun item => do
    let .lit (.strVal key) ← computed_to (.app key_of item) | throwError "no key: {item}"
    number_proven key
/-- By numbers they have themselves. -/
def indexed_by_number (name : Name) (type number_of list : Expr) : MetaM Unit := indexed name type number_of list fun item => do
  let .lit (.natVal number) ← computed_to (.app number_of item) | throwError "no number: {item}"
  return (number, same (mkConst ``Nat) (mkRawNatLit number))
/-- These, which a list comes to, by their places in it. -/
def placed_tree (name : Name) (type list : Expr) (items : Array Expr) : MetaM Unit := do
  let items := items.zipIdx.map fun (item, place) => (place, item)
  let index := .app (mkConst ``Index) type
  defined name index (index_of type items (bits_for items.size))
  proven (name.appendAfter "_is") (equal index (among type (mkApp3 (mkConst ``by_places) type (mkRawNatLit 0) list) (bits_for items.size)) (mkConst name)) (same index (mkConst name))
/-- By their places in the list. -/
def indexed_by_place (name : Name) (type list : Expr) : MetaM Unit := do placed_tree name type list (← items_in list)

/-- The names a side's checks go by: what is looked up in it, that this is so, and each part. -/
def of_side (side : Ident) (part : Name) : Ident := mkIdentFrom side (side.getId ++ part)
def of_checks (name : Ident) (part : String) : Ident := mkIdentFrom name (name.getId.appendAfter part)
def exported_for (name : Ident) : Ident := mkIdentFrom name `exported
/-- The functions of a side, found by the numbers of their keys. -/
syntax "compiled_looked " ident " : " ident : command
/-- Of a side's functions, in so many parts, those of this turn: of `at 2 by 3 of 96` the parts 2, 5, 8 … of 96. The kernel keeps what it has worked out until a theorem's end, so one theorem about
    all functions takes too much room; the parts of one module are read one after the other, in the room of one. -/
syntax "compiled_parts " ident " : " ident " at " num " by " num &" of " num : command
/-- `theorem name : compiles exported side.places side.entries`, from so many parts read before. -/
syntax "compiled_by_parts " ident " : " ident &" of " num : command
elab_rules : command | `(compiled_looked $name : $side) => do
  let (look, entries, program) := (of_checks name "_look", of_side side `entries, exported_for name)
  let (functions, named, handed, handing_on) := (of_checks name "_functions", of_checks name "_named", of_checks name "_handed", of_checks name "_handing")
  liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
    let list (of : Term) := do instantiateMVars (← elabTerm of none)
    let name_in (own : Ident) := return (← getCurrNamespace) ++ own.getId
    let key_of (of : Term) := do let term ← elabTerm of none; synthesizeSyntheticMVarsNoPostponing; instantiateMVars term
    let all ← list (← `($program |>.functions))
    let entries ← list entries
    indexed_by_key (← name_in functions) (mkConst ``Language.Forms.Function) (← key_of (← `(fun one : Language.Forms.Function => one.key))) all
    let (entry, key) := (Lean.mkConst ``Entry, ← key_of (← `(fun one : Entry => one.1)))
    indexed_by_key (← name_in named) entry key entries
    let handing_entries := (← (← items_in entries).filterM fun one => return (← computed_to (.app key one)) == toExpr handing).toList
    let entry_list := .app (mkConst ``List [0]) entry
    defined (← name_in handing_on) entry_list (handing_entries.foldr (mkApp3 (mkConst ``List.cons [0]) entry) (.app (mkConst ``List.nil [0]) entry))
    let handing_on := Lean.mkConst (← name_in handing_on)
    proven ((← name_in named).appendAfter "_handing") (equal entry_list (mkAppN (mkConst ``Index.under) #[entry, mkConst (← name_in named), key, toExpr handing]) handing_on) (same entry_list handing_on)
    indexed_by_number (← name_in handed) entry (mkConst ``Entry.place_number) handing_on
  elabCommand (← `(noncomputable def $look : Looked := looked_by $functions $named $handed))
  elabCommand (← `(theorem $(of_checks name "_looks") : $look = looked $program $entries := looked_by_is _ _ _ $(of_checks name "_functions_is") $(of_checks name "_named_is") $(of_checks name "_named_handing") $(of_checks name "_handed_is")))
macro_rules
  | `(compiled_parts $name : $side at $turn by $turns of $count) => do
  let parts := (Array.range count.getNat).filter (· % turns.getNat == turn.getNat)
  return mkNullNode (← parts.mapM fun part =>
    `(set_option Elab.async false in set_option maxHeartbeats 0 in set_option maxRecDepth 1000000 in theorem $(of_checks name s!"_{part}") : ($(of_checks name "_look")).compiled_part $(of_side side `places) $(of_side side `entries) $count $(quote part) = true := computed))
  | `(compiled_by_parts $name : $side of $count) => do
  let every ← (Array.range count.getNat).foldlM (init := ← `(fun _ below => absurd below (Nat.not_lt_zero _))) fun before part => `(one_part_more $before $(of_checks name s!"_{part}"))
  `(theorem $name : compiles $(exported_for name) $(of_side side `places) $(of_side side `entries) = true := compiles_in_parts $count (by decide) $(of_checks name "_looks") computed $every)

end Language.Wasm
