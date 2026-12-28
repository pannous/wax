/- Types whose cases hold values of other types and of the type itself, over parameters and at indices or without any, as wax declares them: a pair, one of two, a list, a tree, a record of lists, a list of so many. Each stands alone in its block; the types of the others are over the parameters and the others before, and may name what was declared before. -/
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

/-- A case of such a type: its id, which of its places hold a value of the type itself, and of the values of other types the type of each, over the parameters and the others before, and its level; the indices of each value of the type itself, over the parameters and the others before it, and those of the case, over all the others. -/
structure Shape where
  id : Int
  turns : List Bool
  field : Nat → Term
  rank : Nat → Level
  aim : Nat → Nat → Term
  target : Nat → Term
namespace Shape
/-- A case of a type without indices. -/
abbrev bare (id : Int) (turns : List Bool) (field : Nat → Term) (rank : Nat → Level) : Shape := ⟨id, turns, field, rank, fun _ _ => .sort .zero, fun _ => .sort .zero⟩
variable (shape : Shape)
/-- How many values the case holds. -/
abbrev size : Nat := shape.turns.length
/-- The places of the values of the type itself, or of the others, in their order. -/
def places (own : Bool) : List Nat := (List.range shape.turns.length).filter fun place => shape.turns[place]? == some own
/-- How many values of other types it holds, and how many of the type itself. -/
abbrev fields : Nat := (shape.places false).length
abbrev holds : Nat := (shape.places true).length
/-- How many of these stand before this place. -/
def before (own : Bool) (place : Nat) : Nat := ((shape.places own).filter (· < place)).length
/-- Where the value of the type itself of this number stands. -/
def own_at (own : Nat) : Nat := (shape.places true).getD own 0
/-- What is said over the parameters and the others before a place, seen from past so many values the case holds, with so many binders more between these and the parameters. -/
def seen (place depth gap : Nat) (term : Term) : Term :=
  term.renumbered (fun index => if index < shape.before false place then depth - 1 - (shape.places false).getD (shape.before false place - 1 - index) 0 else index - shape.before false place + (depth + gap)) 0
end Shape
/-- Such a type as it is declared: its level parameters, the level it lies in, its id, its parameters each over those before, its indices each over the parameters and those before, its cases and its recursor; how far it is taken apart: into every level or into Prop alone, a value no more than its case; and whether it is a proposition that holds what lies above it. -/
structure Pattern where
  names : List String
  level : Level
  type : Int
  params : Nat
  param : Nat → Term
  indices : Nat
  index : Nat → Term
  cases : List Shape
  recursor : Int
  anywhere : Bool
  plain : Bool
  above : Bool
namespace Pattern
variable (pattern : Pattern)
/-- A constant of its own, at its own level parameters. -/
def word (id : Int) : Term := .constant id (pattern.names.map .parameter)
/-- The type at the block's parameters, seen from so far within them, and at these indices. -/
def at_type (depth : Nat) (indices : List Term) : Term := (pattern.word pattern.type).applied (binders pattern.params depth ++ indices)
/-- The case at the block's parameters, these far out, and at all it holds, these far out. -/
def at_case (shape : Shape) (params held : Nat) : Term := (pattern.word shape.id).applied (binders pattern.params params ++ binders shape.size held)
def header : Term := .gathered false pattern.params pattern.param (.gathered false pattern.indices pattern.index (.sort pattern.level))
/-- The indices of a value of the type itself and those of the case, seen as `Shape.seen` says. -/
def aims (shape : Shape) (own depth gap : Nat) : List Term := (List.range pattern.indices).map fun i => shape.seen (shape.own_at own) depth gap (shape.aim own i)
def targets (shape : Shape) (depth gap : Nat) : List Term := (List.range pattern.indices).map fun i => shape.seen shape.size depth gap (shape.target i)
/-- The type of what stands at a place of a case, with so many binders more between what the case holds and the parameters. -/
def lies (shape : Shape) (gap place : Nat) : Term := if shape.turns[place]? = some true then pattern.at_type (place + gap) (pattern.aims shape (shape.before true place) place gap) else shape.seen place place gap (shape.field (shape.before false place))
def case_type (shape : Shape) : Term := .gathered false pattern.params pattern.param (.gathered false shape.size (pattern.lies shape 0) (pattern.at_type shape.size (pattern.targets shape shape.size 0)))
def block : Block := ⟨pattern.names, pattern.params, [⟨pattern.type, pattern.indices, pattern.cases.map fun shape => ⟨shape.id, shape.size, pattern.case_type shape⟩⟩], pattern.plain⟩
/-- The level it is taken apart into, and the level parameters of its recursor. -/
def into : Level := if pattern.anywhere then .parameter "motive level" else .zero
def levels : List String := if pattern.anywhere then "motive level" :: pattern.names else pattern.names
/-- What is to be shown of a value, at its indices. -/
def motive : Term := .gathered false pattern.indices pattern.index (.pi (pattern.at_type pattern.indices (binders pattern.indices 0)) (.sort pattern.into))
/-- What the recursor asks for at the case of this place, after what is to be shown and what shows it at the cases before: for all the case holds, and what is shown of each value of the type itself, what is to be shown of the case. -/
def minor (place : Nat) : Term := match pattern.cases[place]? with
  | some shape => .gathered false shape.size (pattern.lies shape (place + 1))
      (.gathered false shape.holds (fun own => .apply ((Term.bound (shape.size + own + place)).applied (pattern.aims shape own (shape.size + own) (place + 1))) (.bound (shape.size + own - 1 - shape.own_at own)))
        (.apply ((Term.bound (shape.size + shape.holds + place)).applied (pattern.targets shape (shape.size + shape.holds) (place + 1))) (pattern.at_case shape (shape.size + shape.holds + (place + 1)) shape.holds)))
  | none => .sort .zero
/-- A function of the parameters, of what is to be shown and of what shows it at each case, or the type of one. -/
def over (function : Bool) (body : Term) : Term := .gathered function pattern.params pattern.param ((if function then Term.lambda else Term.pi) pattern.motive (.gathered function pattern.cases.length pattern.minor body))
def recursor_type : Term := pattern.over false (.gathered false pattern.indices (fun i => (pattern.index i).raised (pattern.cases.length + 1) i)
  (.pi (pattern.at_type (pattern.indices + (pattern.cases.length + 1)) (binders pattern.indices 0)) (.apply ((Term.bound (pattern.indices + pattern.cases.length + 1)).applied (binders pattern.indices 1)) (.bound 0))))
/-- How much the recursor's rules share. -/
def shared : Nat := pattern.params + 1 + pattern.cases.length
/-- What the recursor computes to at a case: what shows it there, given all the case holds and the recursor at each value of the type itself. -/
def rule (place : Nat) (shape : Shape) : Term := pattern.over true (.gathered true shape.size (pattern.lies shape (pattern.cases.length + 1))
  ((Term.bound (shape.size + (pattern.cases.length - 1 - place))).applied (binders shape.size 0 ++ (List.range shape.holds).map fun own =>
    .apply ((Term.constant pattern.recursor (pattern.levels.map .parameter)).applied (binders pattern.shared shape.size ++ pattern.aims shape own shape.size (pattern.cases.length + 1))) (.bound (shape.size - 1 - shape.own_at own)))))
def facts : Recursor := ⟨pattern.type, pattern.cases.map (·.id), pattern.cases.map (·.size), pattern.shared, pattern.indices, pattern.cases.mapIdx pattern.rule, false⟩
def added : List (Int × Entry) :=
  (pattern.type, ⟨pattern.names, pattern.header, .postulate⟩, some pattern.block) :: (pattern.cases.map fun shape => (shape.id, ⟨pattern.names, pattern.case_type shape, .case pattern.type shape.size⟩, none)) ++ [(pattern.recursor, ⟨pattern.levels, pattern.recursor_type, .recursor pattern.facts⟩, none)]
def ids : List Int := pattern.added.map (·.1)
/-- A term names no variable but the first so many, and no level parameter but the type's own. -/
def Within (count : Nat) (term : Term) : Prop := term.loose ≤ count ∧ term.frees = [] ∧ term.Owns pattern.names
/-- What it says names no variable but those it may, and no level parameter but its own. -/
structure Says : Prop where
  params : ∀ place, place < pattern.params → pattern.Within place (pattern.param place)
  indices : ∀ place, place < pattern.indices → pattern.Within (place + pattern.params) (pattern.index place)
  fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → pattern.Within (place + pattern.params) (shape.field place)
  aims : ∀ shape ∈ pattern.cases, ∀ own, own < shape.holds → ∀ i, i < pattern.indices → pattern.Within (shape.before false (shape.own_at own) + pattern.params) (shape.aim own i)
  targets : ∀ shape ∈ pattern.cases, ∀ i, i < pattern.indices → pattern.Within (shape.fields + pattern.params) (shape.target i)
  ranks : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → ∀ name ∈ (shape.rank place).parameters, name ∈ pattern.names
  level : ∀ name ∈ pattern.level.parameters, name ∈ pattern.names
/-- What it says names these constants alone, or takes fields of these types alone. -/
structure Names (among : Int → Prop) : Prop where
  params : ∀ place, place < pattern.params → ∀ id, (pattern.param place).uses id → among id
  indices : ∀ place, place < pattern.indices → ∀ id, (pattern.index place).uses id → among id
  fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → ∀ id, (shape.field place).uses id → among id
  aims : ∀ shape ∈ pattern.cases, ∀ own, own < shape.holds → ∀ i, i < pattern.indices → ∀ id, (shape.aim own i).uses id → among id
  targets : ∀ shape ∈ pattern.cases, ∀ i, i < pattern.indices → ∀ id, (shape.target i).uses id → among id
theorem Says.bare {pattern : Pattern} (none_ : pattern.indices = 0) (params : ∀ place, place < pattern.params → pattern.Within place (pattern.param place)) (fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → pattern.Within (place + pattern.params) (shape.field place))
    (ranks : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → ∀ name ∈ (shape.rank place).parameters, name ∈ pattern.names) (level : ∀ name ∈ pattern.level.parameters, name ∈ pattern.names) : pattern.Says :=
  ⟨params, fun _ low => by omega, fields, fun _ _ _ _ _ few => by omega, fun _ _ _ few => by omega, ranks, level⟩
theorem Names.bare {pattern : Pattern} {among : Int → Prop} (none_ : pattern.indices = 0) (params : ∀ place, place < pattern.params → ∀ id, (pattern.param place).uses id → among id) (fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → ∀ id, (shape.field place).uses id → among id) : pattern.Names among :=
  ⟨params, fun _ low => by omega, fields, fun _ _ _ _ _ few => by omega, fun _ _ _ few => by omega⟩
theorem Names.wider {pattern : Pattern} {among more : Int → Prop} (names : pattern.Names among) (within : ∀ id, among id → more id) : pattern.Names more :=
  ⟨fun place low id is => within id (names.params place low id is), fun place low id is => within id (names.indices place low id is), fun shape inside place low id is => within id (names.fields shape inside place low id is), fun shape inside own low i few id is => within id (names.aims shape inside own low i few id is), fun shape inside i few id is => within id (names.targets shape inside i few id is)⟩
/-- No field may be taken out of a case where that is a proof: the first is no proof itself, and the next names it. -/
def _root_.Language.Kernel.Shape.Hidden (shape : Shape) : Prop := 0 < shape.fields ∧ (∀ given, (shape.rank 0).value given ≠ 0) ∧ (shape.fields = 1 ∨ (shape.field 1).Mentions 0)
/-- What lets it in, wherever that is: no field lies above it but in a proposition; it is taken apart no further than its cases allow; and where it has one case and no index, that holds no value of it, and nothing above it but what is hidden. -/
structure Right : Prop where
  said : pattern.Says
  distinct : pattern.names.Nodup
  apart : pattern.ids.Nodup
  below : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → (∀ given, (shape.rank place).value given ≤ pattern.level.value given) ∨ pattern.above = true
  above : pattern.above = true → pattern.level.Same .zero
  anywhere : pattern.anywhere = true → pattern.above = false ∧ ((∀ given, pattern.level.value given ≠ 0) ∨ pattern.cases = [] ∨ pattern.indices = 0 ∧ ∃ shape, pattern.cases = [shape])
  plain : pattern.plain = true → pattern.above = false ∧ pattern.indices = 0 ∧ ∃ shape, pattern.cases = [shape]
  single : pattern.indices = 0 → ∀ shape, pattern.cases = [shape] → shape.holds = 0 ∧ (pattern.above = true → shape.Hidden)
/-- A function of the parameters and of so many of the others a case holds, or the type of one. -/
def among (function : Bool) (shape : Shape) (count : Nat) (body : Term) : Term := .gathered function pattern.params pattern.param (.gathered function count shape.field body)
/-- Whatever takes what the type takes takes these indices, over the parameters and so many of the others. -/
def Aimed (before : World) (shape : Shape) (count : Nat) (indices : Nat → Term) : Prop := Typed before .none
  (pattern.among true shape count (.lambda pattern.header ((Term.bound 0).applied (binders pattern.params (count + 1) ++ (List.range pattern.indices).map fun i => (indices i).raised 1 0))))
  (pattern.among false shape count (.pi pattern.header (.sort pattern.level)))
/-- Where it is let in: by the rules of the world before it its parameters and indices are types, and that of each value of another type is one of its level; where it has indices each value of the type itself, and each case, lies at such as the type takes; and all these name is declared there. -/
structure Fits (before : World) : Prop where
  params : Typed before .none (.gathered true pattern.params pattern.param (.sort .zero)) (.gathered false pattern.params pattern.param (.sort (.successor .zero)))
  indices : Typed before .none (.gathered true pattern.params pattern.param (.gathered true pattern.indices pattern.index (.sort .zero))) (.gathered false pattern.params pattern.param (.gathered false pattern.indices pattern.index (.sort (.successor .zero))))
  fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → Typed before .none (pattern.among true shape place (shape.field place)) (pattern.among false shape place (.sort (shape.rank place)))
  aims : 0 < pattern.indices → ∀ shape ∈ pattern.cases, ∀ own, own < shape.holds → pattern.Aimed before shape (shape.before false (shape.own_at own)) (shape.aim own)
  targets : 0 < pattern.indices → ∀ shape ∈ pattern.cases, pattern.Aimed before shape shape.fields shape.target
  names : pattern.Names fun id => before.declared id ≠ none
/-- A type without indices is let in with its parameters and the others its cases hold. -/
theorem Fits.bare {pattern : Pattern} {before : World} (none_ : pattern.indices = 0) (params : Typed before .none (.gathered true pattern.params pattern.param (.sort .zero)) (.gathered false pattern.params pattern.param (.sort (.successor .zero))))
    (fields : ∀ shape ∈ pattern.cases, ∀ place, place < shape.fields → Typed before .none (pattern.among true shape place (shape.field place)) (pattern.among false shape place (.sort (shape.rank place)))) (names : pattern.Names fun id => before.declared id ≠ none) : pattern.Fits before where
  params := params
  indices := by rw [none_]; exact params
  fields := fields
  aims := fun some_ => absurd none_ (Nat.ne_of_gt some_)
  targets := fun some_ => absurd none_ (Nat.ne_of_gt some_)
  names := names
/-- The world has all that it declares. -/
structure Declared (pattern : Pattern) (world : World) : Prop where
  each : ∀ one ∈ pattern.added, world.declared one.1 = some one.2.1
  block : world.block pattern.type = some pattern.block
end Pattern
end Language.Kernel
