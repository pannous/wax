/- Types whose cases hold values of other types, over parameters or without any, as wax declares them: a pair, one of two, a list, a record of lists. Each stands alone in its block; its fields are of types over the parameters, which may name what was declared before, and at the end of a case there may be one value of the type itself. -/
import rules_taken
namespace Language.Kernel

/-- It names the binder this far out, and not only in what a field is taken of. -/
def Term.Mentions : Nat → Term → Prop
  | depth, .bound index => index = depth
  | depth, .apply a b => a.Mentions depth ∨ b.Mentions depth
  | depth, .lambda a b | depth, .pi a b => a.Mentions depth ∨ b.Mentions (depth + 1)
  | depth, .letIn a b c => a.Mentions depth ∨ b.Mentions depth ∨ c.Mentions (depth + 1)
  | _, _ => False
/-- The same term where so many binders more stand between it and those from this depth on. -/
def Term.raised (by_ : Nat) : Nat → Term → Term
  | depth, .bound index => .bound (if index < depth then index else index + by_)
  | depth, .apply a b => .apply (a.raised by_ depth) (b.raised by_ depth)
  | depth, .lambda a b => .lambda (a.raised by_ depth) (b.raised by_ (depth + 1))
  | depth, .pi a b => .pi (a.raised by_ depth) (b.raised by_ (depth + 1))
  | depth, .letIn a b c => .letIn (a.raised by_ depth) (b.raised by_ depth) (c.raised by_ (depth + 1))
  | depth, .projection owner field of => .projection owner field (of.raised by_ depth)
  | _, term => term
/-- A function of so many values of these types, each over those before, or the type of one. -/
def Term.gathered (function : Bool) (count : Nat) (types : Nat → Term) (body : Term) : Term := (List.range count).foldr (fun place body => (if function then Term.lambda else Term.pi) (types place) body) body
/-- So many binders one after the other, the first first, seen from so far within them. -/
def binders (count depth : Nat) : List Term := (List.range count).map fun place => .bound (depth + (count - 1 - place))

/-- A case of such a type: its id, how many fields it has, their types over the parameters and the fields before, the levels of these, and whether it holds a value of the type after them. -/
structure Shape where
  id : Int
  fields : Nat
  field : Nat → Term
  rank : Nat → Level
  holds : Bool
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
/-- The case at the block's parameters, these far out, and at its fields, these far out, and at what it holds. -/
def at_case (shape : Shape) (params fields : Nat) (held : List Term) : Term := (pattern.word shape.id).applied (binders pattern.params params ++ binders shape.fields fields ++ held)
def header : Term := .gathered false pattern.params pattern.param (.sort pattern.level)
def case_type (shape : Shape) : Term := .gathered false pattern.params pattern.param (.gathered false shape.fields shape.field (if shape.holds then .pi (pattern.at_type shape.fields) (pattern.at_type (shape.fields + 1)) else pattern.at_type shape.fields))
def block : Block := ⟨pattern.names, pattern.params, [⟨pattern.type, 0, pattern.cases.map fun shape => ⟨shape.id, shape.fields + shape.holds.toNat, pattern.case_type shape⟩⟩], pattern.plain⟩
/-- The level it is taken apart into, and the level parameters of its recursor. -/
def into : Level := if pattern.anywhere then .parameter "motive level" else .zero
def levels : List String := if pattern.anywhere then "motive level" :: pattern.names else pattern.names
/-- What is to be shown of a value. -/
def motive : Term := .pi (pattern.at_type 0) (.sort pattern.into)
/-- What the recursor asks for at the case of this place, after what is to be shown and what shows it at the cases before: for all its fields, what it holds and what is shown of that, what is to be shown of the case. -/
def minor (place : Nat) : Term := match pattern.cases[place]? with
  | some shape => .gathered false shape.fields (fun field => (shape.field field).raised (place + 1) field)
      (if shape.holds then .pi (pattern.at_type (shape.fields + (place + 1))) (.pi (.apply (.bound (shape.fields + place + 1)) (.bound 0)) (.apply (.bound (shape.fields + place + 2)) (pattern.at_case shape (shape.fields + (place + 1) + 2) 2 [.bound 1])))
        else .apply (.bound (shape.fields + place)) (pattern.at_case shape (shape.fields + (place + 1)) 0 []))
  | none => .sort .zero
/-- A function of the parameters, of what is to be shown and of what shows it at each case, or the type of one. -/
def over (function : Bool) (body : Term) : Term := .gathered function pattern.params pattern.param ((if function then Term.lambda else Term.pi) pattern.motive (.gathered function pattern.cases.length pattern.minor body))
def recursor_type : Term := pattern.over false (.pi (pattern.at_type (pattern.cases.length + 1)) (.apply (.bound (pattern.cases.length + 1)) (.bound 0)))
/-- How much the recursor's rules share. -/
def shared : Nat := pattern.params + 1 + pattern.cases.length
/-- What the recursor computes to at a case. -/
def rule (place : Nat) (shape : Shape) : Term := pattern.over true (.gathered true shape.fields (fun field => (shape.field field).raised (pattern.cases.length + 1) field)
  (if shape.holds then .lambda (pattern.at_type (shape.fields + (pattern.cases.length + 1))) (.apply (.apply ((Term.bound (shape.fields + 1 + (pattern.cases.length - 1 - place))).applied (binders shape.fields 1)) (.bound 0))
      (.apply ((Term.constant pattern.recursor (pattern.levels.map .parameter)).applied (binders pattern.shared (shape.fields + 1))) (.bound 0)))
    else (Term.bound (shape.fields + (pattern.cases.length - 1 - place))).applied (binders shape.fields 0)))
def facts : Recursor := ⟨pattern.type, pattern.cases.map (·.id), pattern.cases.map fun shape => shape.fields + shape.holds.toNat, pattern.shared, 0, pattern.cases.mapIdx pattern.rule, false⟩
def added : List (Int × Entry) :=
  (pattern.type, ⟨pattern.names, pattern.header, .postulate⟩, some pattern.block) :: (pattern.cases.map fun shape => (shape.id, ⟨pattern.names, pattern.case_type shape, .case pattern.type (shape.fields + shape.holds.toNat)⟩, none)) ++ [(pattern.recursor, ⟨pattern.levels, pattern.recursor_type, .recursor pattern.facts⟩, none)]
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
  single : ∀ shape, pattern.cases = [shape] → shape.holds = false ∧ (pattern.above = true → shape.Hidden)
/-- Where it is let in: by the rules of the world before it its parameters are types, and each field a type of its level; and all these name is declared there. -/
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
