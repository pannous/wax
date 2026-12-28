/- Types whose cases hold values of other types and of the type itself, over parameters or without any, as wax declares them: a pair, one of two, a list, a tree, a record of lists. Each stands alone in its block; the types of the others are over the parameters and the others before, and may name what was declared before. -/
import rules_taken
namespace Language.Kernel

/-- It names the binder this far out, and not only in what a field is taken of. -/
def Term.Mentions : Nat → Term → Prop
  | depth, .bound index => index = depth
  | depth, .apply a b => a.Mentions depth ∨ b.Mentions depth
  | depth, .lambda a b | depth, .pi a b => a.Mentions depth ∨ b.Mentions (depth + 1)
  | depth, .letIn a b c => a.Mentions depth ∨ b.Mentions depth ∨ c.Mentions (depth + 1)
  | _, _ => False
/-- The same term where each binder it names from this depth on stands elsewhere. -/
def Term.renumbered (new : Nat → Nat) : Nat → Term → Term
  | depth, .bound index => .bound (if index < depth then index else new (index - depth) + depth)
  | depth, .apply a b => .apply (a.renumbered new depth) (b.renumbered new depth)
  | depth, .lambda a b => .lambda (a.renumbered new depth) (b.renumbered new (depth + 1))
  | depth, .pi a b => .pi (a.renumbered new depth) (b.renumbered new (depth + 1))
  | depth, .letIn a b c => .letIn (a.renumbered new depth) (b.renumbered new depth) (c.renumbered new (depth + 1))
  | depth, .projection owner field of => .projection owner field (of.renumbered new depth)
  | _, term => term
/-- The same term where so many binders more stand between it and those from this depth on. -/
abbrev Term.raised (by_ depth : Nat) (term : Term) : Term := term.renumbered (· + by_) depth
/-- A function of so many values of these types, each over those before, or the type of one. -/
def Term.gathered (function : Bool) (count : Nat) (types : Nat → Term) (body : Term) : Term := (List.range count).foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body
/-- So many binders one after the other, the first first, seen from so far within them. -/
def binders (count depth : Nat) : List Term := (List.range count).map fun place => .bound (depth + (count - 1 - place))

/-- A case of such a type: its id, which of its places hold a value of the type itself, and of the values of other types the type of each, over the parameters and the others before, and its level. -/
structure Shape where
  id : Int
  turns : List Bool
  field : Nat → Term
  rank : Nat → Level
namespace Shape
variable (shape : Shape)
/-- How many values the case holds. -/
abbrev size : Nat := shape.turns.length
/-- The places of the values of the type itself, or of the others, in their order. -/
def places (own : Bool) : List Nat := (List.range shape.turns.length).filter fun place => shape.turns[place]? == some own
/-- How many values of other types it holds, and how many of the type itself. -/
abbrev fields : Nat := (shape.places false).length
abbrev holds : Nat := (shape.places true).length
/-- How many of the others stand before this place. -/
def before (place : Nat) : Nat := ((shape.places false).filter (· < place)).length
/-- Where a type over the others before finds each of these and of the parameters, seen from this place. -/
def past (place index : Nat) : Nat := if index < shape.before place then place - 1 - (shape.places false).getD (shape.before place - 1 - index) 0 else index - shape.before place + place
end Shape
/-- Such a type as it is declared: its level parameters, the level it lies in, its id, its parameters each over those before, its cases and its recursor; how far it is taken apart: into every level or into Prop alone, a value no more than its case; and whether it is a proposition that holds what lies above it. -/
structure Pattern where
  names : List String
  level : Level
  type : Int
  params : Nat
  param : Nat → Term
  cases : List Shape
  recursor : Int
  anywhere : Bool
  plain : Bool
  above : Bool
namespace Pattern
variable (pattern : Pattern)
/-- A constant of its own, at its own level parameters. -/
def word (id : Int) : Term := .constant id (pattern.names.map .parameter)
/-- The type at the block's parameters, seen from so far within them. -/
def at_type (depth : Nat) : Term := (pattern.word pattern.type).applied (binders pattern.params depth)
/-- The case at the block's parameters, these far out, and at all it holds, these far out. -/
def at_case (shape : Shape) (params held : Nat) : Term := (pattern.word shape.id).applied (binders pattern.params params ++ binders shape.size held)
def header : Term := .gathered false pattern.params pattern.param (.sort pattern.level)
/-- The type of what stands at a place of a case. -/
def lies (shape : Shape) (place : Nat) : Term := if shape.turns[place]? = some true then pattern.at_type place else (shape.field (shape.before place)).renumbered (shape.past place) 0
def case_type (shape : Shape) : Term := .gathered false pattern.params pattern.param (.gathered false shape.size (pattern.lies shape) (pattern.at_type shape.size))
def block : Block := ⟨pattern.names, pattern.params, [⟨pattern.type, 0, pattern.cases.map fun shape => ⟨shape.id, shape.size, pattern.case_type shape⟩⟩], pattern.plain⟩
/-- The level it is taken apart into, and the level parameters of its recursor. -/
def into : Level := if pattern.anywhere then .parameter "motive level" else .zero
def levels : List String := if pattern.anywhere then "motive level" :: pattern.names else pattern.names
/-- What is to be shown of a value. -/
def motive : Term := .pi (pattern.at_type 0) (.sort pattern.into)
/-- What the recursor asks for at the case of this place, after what is to be shown and what shows it at the cases before: for all the case holds, and what is shown of each value of the type itself, what is to be shown of the case. -/
def minor (place : Nat) : Term := match pattern.cases[place]? with
  | some shape => .gathered false shape.size (fun at_ => (pattern.lies shape at_).raised (place + 1) at_)
      (.gathered false shape.holds (fun own => .apply (.bound (own + (shape.size + place))) (.bound (own + (shape.size - 1 - (shape.places true).getD own 0))))
        (.apply (.bound (shape.holds + (shape.size + place))) (pattern.at_case shape (shape.holds + (shape.size + (place + 1))) shape.holds)))
  | none => .sort .zero
/-- A function of the parameters, of what is to be shown and of what shows it at each case, or the type of one. -/
def over (function : Bool) (body : Term) : Term := .gathered function pattern.params pattern.param ((if function then Term.lambda else Term.pi) pattern.motive (.gathered function pattern.cases.length pattern.minor body))
def recursor_type : Term := pattern.over false (.pi (pattern.at_type (pattern.cases.length + 1)) (.apply (.bound (pattern.cases.length + 1)) (.bound 0)))
/-- How much the recursor's rules share. -/
def shared : Nat := pattern.params + 1 + pattern.cases.length
/-- What the recursor computes to at a case: what shows it there, given all the case holds and the recursor at each value of the type itself. -/
def rule (place : Nat) (shape : Shape) : Term := pattern.over true (.gathered true shape.size (fun at_ => (pattern.lies shape at_).raised (pattern.cases.length + 1) at_)
  ((Term.bound (shape.size + (pattern.cases.length - 1 - place))).applied (binders shape.size 0 ++ (shape.places true).map fun own =>
    .apply ((Term.constant pattern.recursor (pattern.levels.map .parameter)).applied (binders pattern.shared shape.size)) (.bound (shape.size - 1 - own)))))
def facts : Recursor := ⟨pattern.type, pattern.cases.map (·.id), pattern.cases.map (·.size), pattern.shared, 0, pattern.cases.mapIdx pattern.rule, false⟩
def added : List (Int × Entry) :=
  (pattern.type, ⟨pattern.names, pattern.header, .postulate⟩, some pattern.block) :: (pattern.cases.map fun shape => (shape.id, ⟨pattern.names, pattern.case_type shape, .case pattern.type shape.size⟩, none)) ++ [(pattern.recursor, ⟨pattern.levels, pattern.recursor_type, .recursor pattern.facts⟩, none)]
def ids : List Int := pattern.added.map (·.1)
/-- What it says names no variable but those it may, and no level parameter but its own. -/
structure Says : Prop where
  params : ∀ place, place < pattern.params → (pattern.param place).loose ≤ place ∧ (pattern.param place).frees = [] ∧ (pattern.param place).Owns pattern.names
  fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → (shape.field place).loose ≤ place + pattern.params ∧ (shape.field place).frees = [] ∧ (shape.field place).Owns pattern.names
  ranks : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → ∀ name ∈ (shape.rank place).parameters, name ∈ pattern.names
  level : ∀ name ∈ pattern.level.parameters, name ∈ pattern.names
/-- What it says names these constants alone, or takes fields of these types alone. -/
structure Names (among : Int → Prop) : Prop where
  params : ∀ place, place < pattern.params → ∀ id, (pattern.param place).uses id → among id
  fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → ∀ id, (shape.field place).uses id → among id
/-- No field may be taken out of a case where that is a proof: the first is no proof itself, and the next names it. -/
def _root_.Language.Kernel.Shape.Hidden (shape : Shape) : Prop := 0 < shape.fields ∧ (∀ given, (shape.rank 0).value given ≠ 0) ∧ (shape.fields = 1 ∨ (shape.field 1).Mentions 0)
/-- What lets it in, wherever that is: no field lies above it but in a proposition; it is taken apart no further than its cases allow; and where it has one case, that holds no value of it, and nothing above it but what is hidden. -/
structure Right : Prop where
  said : pattern.Says
  distinct : pattern.names.Nodup
  apart : pattern.ids.Nodup
  below : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → (∀ given, (shape.rank place).value given ≤ pattern.level.value given) ∨ pattern.above = true
  above : pattern.above = true → pattern.level.Same .zero
  anywhere : pattern.anywhere = true → pattern.above = false ∧ ((∀ given, pattern.level.value given ≠ 0) ∨ pattern.cases = [] ∨ ∃ shape, pattern.cases = [shape])
  plain : pattern.plain = true → pattern.above = false ∧ ∃ shape, pattern.cases = [shape]
  single : ∀ shape, pattern.cases = [shape] → shape.holds = 0 ∧ (pattern.above = true → shape.Hidden)
/-- Where it is let in: by the rules of the world before it its parameters are types, and that of each value of another type is one of its level; and all these name is declared there. -/
structure Fits (before : World) : Prop where
  params : Typed before .none (.gathered true pattern.params pattern.param (.sort .zero)) (.gathered false pattern.params pattern.param (.sort (.successor .zero)))
  fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → Typed before .none (.gathered true pattern.params pattern.param (.gathered true place shape.field (shape.field place))) (.gathered false pattern.params pattern.param (.gathered false place shape.field (.sort (shape.rank place))))
  names : pattern.Names fun id => before.declared id ≠ none
/-- The world has all that it declares. -/
structure Declared (pattern : Pattern) (world : World) : Prop where
  each : ∀ one ∈ pattern.added, world.declared one.1 = some one.2.1
  block : world.block pattern.type = some pattern.block
end Pattern
end Language.Kernel
