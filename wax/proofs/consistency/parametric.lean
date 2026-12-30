/- Types whose cases hold values of other types and of the type itself, over parameters and at indices or without any, as wax declares them: a pair, one of two, a list, a tree, a record of lists, a list of so many, even and odd counts. A value of the type itself may stand as the result of a function, as in a tree with a branch for each count. They may be declared together with others such; the types of the others are over the parameters and the others before, and may name what was declared before. -/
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
/-- By the rules of this world the term is a type of this level over what stands around it, once what it lies in is computed: a function of all that gives it, and the type of one that gives the level. -/
def Term.Ranked (before : World) (over : Bool → Term → Term) (term : Term) (rank : Level) : Prop := ∃ sort, Typed before .none (over true term) (over false sort) ∧ Equal before .none (over false sort) (over false (.sort rank))
/-- So it is where the level is what it lies in as that is written. -/
theorem Typed.ranked {before : World} {over : Bool → Term → Term} {term : Term} {rank : Level} (typed : Typed before .none (over true term) (over false (.sort rank))) : term.Ranked before over rank := ⟨_, typed, .here _⟩
/-- So many binders one after the other, the first first, seen from so far within them. -/
def binders (count depth : Nat) : List Term := (List.range count).map fun place => .bound (depth + (count - 1 - place))

/-- A case of such a type: its id, which of its places hold a value of one of the types of its block, and of which, by its place among them, and of the values of other types the type of each, over the parameters and the others before, and its level; the indices of each value of the block's types, over the parameters, the others before it and all that it is a function of, and those of the case, over all the others; and how many values each of the block's types is a function of, with the type of each, over the parameters, the others before it and those before, and its level. -/
structure Shape where
  id : Int
  turns : List (Option Nat)
  field : Nat → Term
  rank : Nat → Level
  aim : Nat → Nat → Term
  target : Nat → Term
  arms : Nat → Nat
  arm : Nat → Nat → Term
  arm_rank : Nat → Nat → Level
namespace Shape
/-- A case that holds no function to one of the block's types. -/
abbrev direct (id : Int) (turns : List (Option Nat)) (field : Nat → Term) (rank : Nat → Level) (aim : Nat → Nat → Term) (target : Nat → Term) : Shape := ⟨id, turns, field, rank, aim, target, fun _ => 0, fun _ _ => .sort .zero, fun _ _ => .zero⟩
/-- And of a type without indices. -/
abbrev bare (id : Int) (turns : List (Option Nat)) (field : Nat → Term) (rank : Nat → Level) : Shape := .direct id turns field rank (fun _ _ => .sort .zero) fun _ => .sort .zero
variable (shape : Shape)
/-- How many values the case holds. -/
abbrev size : Nat := shape.turns.length
/-- The places of the values of the block's types, or of the others, in their order. -/
def places (own : Bool) : List Nat := (List.range shape.turns.length).filter fun place => shape.turns[place]?.map Option.isSome == some own
/-- How many values of other types it holds, and how many of the block's. -/
abbrev fields : Nat := (shape.places false).length
abbrev holds : Nat := (shape.places true).length
/-- How many of these stand before this place. -/
def before (own : Bool) (place : Nat) : Nat := ((shape.places own).filter (· < place)).length
/-- Where the value of the block's types of this number stands, and of which of them it is. -/
def own_at (own : Nat) : Nat := (shape.places true).getD own 0
def kin (own : Nat) : Nat := (shape.turns[shape.own_at own]?).join.getD 0
/-- What is said over the parameters, the others before a place and so many binders of its own, seen from past so many values the case holds, with so many binders more between these and the parameters. -/
def seen_in (inner place depth gap : Nat) (term : Term) : Term :=
  term.renumbered (fun index => if index < shape.before false place then depth - 1 - (shape.places false).getD (shape.before false place - 1 - index) 0 else index - shape.before false place + (depth + gap)) inner
abbrev seen : (place depth gap : Nat) → Term → Term := shape.seen_in 0
/-- What a value of the block's types is a function of, so seen. -/
def arms_seen (own depth gap place : Nat) : Term := shape.seen_in place (shape.own_at own) depth gap (shape.arm own place)
end Shape
/-- One of the types declared together: its id, its indices, each over the parameters and those before, its cases and its recursor. -/
structure Kin where
  type : Int
  indices : Nat
  index : Nat → Term
  cases : List Shape
  recursor : Int
/-- Such types as they are declared together: their level parameters, the level they lie in, their parameters each over those before, and each of them; how far they are taken apart: into every level or into Prop alone, a value no more than its case; whether they are propositions that hold what lies above them; and whether each proof is the one case. -/
structure Pattern where
  names : List String
  level : Level
  params : Nat
  param : Nat → Term
  kinds : List Kin
  anywhere : Bool
  plain : Bool
  above : Bool
  k : Bool
namespace Pattern
/-- One such type, alone in its block. -/
abbrev alone (names : List String) (level : Level) (type : Int) (params : Nat) (param : Nat → Term) (indices : Nat) (index : Nat → Term) (cases : List Shape) (recursor : Int) (anywhere plain above : Bool) : Pattern := ⟨names, level, params, param, [⟨type, indices, index, cases, recursor⟩], anywhere, plain, above, false⟩
variable (pattern : Pattern)
/-- The type at this place among them. -/
def kin (place : Nat) : Kin := pattern.kinds.getD place ⟨0, 0, fun _ => .sort .zero, [], 0⟩
/-- All their cases, those of the first type first, each with the place of its type. -/
def shapes : List (Nat × Shape) := (pattern.kinds.mapIdx fun place kin => kin.cases.map (place, ·)).flatten
abbrev total : Nat := pattern.shapes.length
/-- Where the cases of the type at this place begin among them. -/
def first (place : Nat) : Nat := ((pattern.kinds.take place).map (·.cases.length)).sum
/-- A constant of its own, at its own level parameters. -/
def word (id : Int) : Term := .constant id (pattern.names.map .parameter)
/-- The type at this place at the block's parameters, seen from so far within them, and at these indices. -/
def at_type (place depth : Nat) (indices : List Term) : Term := (pattern.word (pattern.kin place).type).applied (binders pattern.params depth ++ indices)
/-- The case at the block's parameters, these far out, and at all it holds, these far out. -/
def at_case (shape : Shape) (params held : Nat) : Term := (pattern.word shape.id).applied (binders pattern.params params ++ binders shape.size held)
def header (kin : Kin) : Term := .gathered false pattern.params pattern.param (.gathered false kin.indices kin.index (.sort pattern.level))
/-- The indices of a value of the block's types and those of the case, seen as `Shape.seen_in` says. -/
def aims (shape : Shape) (own depth gap : Nat) : List Term := (List.range (pattern.kin (shape.kin own)).indices).map fun i => shape.seen_in (shape.arms own) (shape.own_at own) depth gap (shape.aim own i)
def targets (count : Nat) (shape : Shape) (depth gap : Nat) : List Term := (List.range count).map fun i => shape.seen shape.size depth gap (shape.target i)
/-- The type of a value of the block's types: a function of what it takes to that type at the indices of each, seen so. -/
def held (shape : Shape) (own depth gap : Nat) : Term := .gathered false (shape.arms own) (shape.arms_seen own depth gap) (pattern.at_type (shape.kin own) (depth + gap + shape.arms own) (pattern.aims shape own depth gap))
/-- The type of what stands at a place of a case, with so many binders more between what the case holds and the parameters. -/
def lies (shape : Shape) (gap place : Nat) : Term :=
  if shape.turns[place]?.map Option.isSome = some true then pattern.held shape (shape.before true place) place gap else shape.seen place place gap (shape.field (shape.before false place))
def case_type (place : Nat) (shape : Shape) : Term := .gathered false pattern.params pattern.param (.gathered false shape.size (pattern.lies shape 0) (pattern.at_type place shape.size (targets (pattern.kin place).indices shape shape.size 0)))
def family (place : Nat) (kin : Kin) : Family := ⟨kin.type, kin.indices, kin.cases.map fun shape => ⟨shape.id, shape.size, pattern.case_type place shape⟩⟩
def block : Block := ⟨pattern.names, pattern.params, pattern.kinds.mapIdx pattern.family, pattern.plain⟩
/-- The level they are taken apart into, and the level parameters of their recursors. -/
def into : Level := if pattern.anywhere then .parameter "motive level" else .zero
def levels : List String := if pattern.anywhere then "motive level" :: pattern.names else pattern.names
/-- What is to be shown of a value of the type at this place, at its indices, after what is to be shown of those before it. -/
def motive (place : Nat) : Term := let kin := pattern.kin place
  .gathered false kin.indices (fun i => (kin.index i).raised place i) (.pi (pattern.at_type place (kin.indices + place) (binders kin.indices 0)) (.sort pattern.into))
/-- What the recursors ask for at the case of this place, after what is to be shown and what shows it at the cases before: for all the case holds, and what is shown of each value of the block's types for all it is a function of, what is to be shown of the case. -/
def minor (place : Nat) : Term := match pattern.shapes[place]? with
  | some (kind, shape) =>
    let goal := fun depth kind => Term.bound (depth + place + (pattern.kinds.length - 1 - kind))
    .gathered false shape.size (pattern.lies shape (place + pattern.kinds.length))
      (.gathered false shape.holds (fun own => .gathered false (shape.arms own) (shape.arms_seen own (shape.size + own) (place + pattern.kinds.length))
          (.apply ((goal (shape.size + own + shape.arms own) (shape.kin own)).applied (pattern.aims shape own (shape.size + own) (place + pattern.kinds.length))) ((Term.bound (shape.size + own - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0))))
        (.apply ((goal (shape.size + shape.holds) kind).applied (targets (pattern.kin kind).indices shape (shape.size + shape.holds) (place + pattern.kinds.length))) (pattern.at_case shape (shape.size + shape.holds + (place + pattern.kinds.length)) shape.holds)))
  | none => .sort .zero
/-- A function of the parameters, of what is to be shown and of what shows it at each case, or the type of one. -/
def over (function : Bool) (body : Term) : Term := .gathered function pattern.params pattern.param (.gathered function pattern.kinds.length pattern.motive (.gathered function pattern.total pattern.minor body))
/-- How many binders the recursors have between the parameters and the indices. -/
def gap : Nat := pattern.total + pattern.kinds.length
def recursor_type (place : Nat) : Term := let kin := pattern.kin place
  pattern.over false (.gathered false kin.indices (fun i => (kin.index i).raised pattern.gap i)
    (.pi (pattern.at_type place (kin.indices + pattern.gap) (binders kin.indices 0)) (.apply ((Term.bound (kin.indices + (pattern.total + (pattern.kinds.length - 1 - place)) + 1)).applied (binders kin.indices 1)) (.bound 0))))
/-- How much the recursors' rules share. -/
def shared : Nat := pattern.params + pattern.kinds.length + pattern.total
/-- What the recursor of its type computes to at the case of this place: what shows it there, given all the case holds and, for all it is a function of, the recursors at each value of the block's types. -/
def rule (place : Nat) (shape : Shape) : Term := pattern.over true (.gathered true shape.size (pattern.lies shape pattern.gap)
  ((Term.bound (shape.size + (pattern.total - 1 - place))).applied (binders shape.size 0 ++ (List.range shape.holds).map fun own =>
    .gathered true (shape.arms own) (shape.arms_seen own shape.size pattern.gap)
      (.apply ((Term.constant (pattern.kin (shape.kin own)).recursor (pattern.levels.map .parameter)).applied (binders pattern.shared (shape.size + shape.arms own) ++ pattern.aims shape own shape.size pattern.gap)) ((Term.bound (shape.size - 1 - shape.own_at own + shape.arms own)).applied (binders (shape.arms own) 0))))))
def facts (place : Nat) (kin : Kin) : Recursor := ⟨kin.type, kin.cases.map (·.id), kin.cases.map (·.size), pattern.shared, kin.indices, kin.cases.mapIdx fun at_ => pattern.rule (pattern.first place + at_), pattern.k⟩
/-- A type with its cases and its recursor, each as it is declared. -/
def own (place : Nat) (kin : Kin) : List (Int × Entry) :=
  (kin.type, ⟨pattern.names, pattern.header kin, .postulate⟩, some pattern.block) :: (kin.cases.map fun shape => (shape.id, ⟨pattern.names, pattern.case_type place shape, .case kin.type shape.size⟩, none)) ++ [(kin.recursor, ⟨pattern.levels, pattern.recursor_type place, .recursor (pattern.facts place kin)⟩, none)]
def added : List (Int × Entry) := (pattern.kinds.mapIdx pattern.own).flatten
def ids : List Int := pattern.added.map (·.1)
/-- The ids of the types alone. -/
def types : List Int := pattern.kinds.map (·.type)
/-- They are more than one type without parameters and indices of two cases that hold one value of it or nothing, such as the truths and the counts, which links.lean has. -/
def Wider : Prop := 0 < pattern.params ∨ pattern.kinds.length ≠ 1 ∨ ∃ kin ∈ pattern.kinds, 0 < kin.indices ∨ kin.cases.length ≠ 2 ∨ ∃ shape ∈ kin.cases, 0 < shape.fields ∨ 1 < shape.holds ∨ ∃ own, own < shape.holds ∧ 0 < shape.arms own
instance : Decidable pattern.Wider := by unfold Wider; infer_instance
/-- The one type without indices and of one case, holding no value of it, that it is, if it is. -/
def Lone (kin : Kin) (shape : Shape) : Prop := pattern.kinds = [kin] ∧ kin.indices = 0 ∧ kin.cases = [shape] ∧ shape.holds = 0
/-- It is one type, a proposition, of one case that holds nothing. -/
def Bare : Prop := pattern.level.Same .zero ∧ ∃ kin shape, pattern.kinds = [kin] ∧ kin.cases = [shape] ∧ shape.size = 0
/-- A term names no variable but the first so many, and no level parameter but the type's own. -/
def Within (count : Nat) (term : Term) : Prop := term.loose ≤ count ∧ term.frees = [] ∧ term.Owns pattern.names
/-- What it says names no variable but those it may, no level parameter but its own, and no place among its types where there is none. -/
structure Says : Prop where
  params : ∀ place, place < pattern.params → pattern.Within place (pattern.param place)
  indices : ∀ kin ∈ pattern.kinds, ∀ place, place < kin.indices → pattern.Within (place + pattern.params) (kin.index place)
  fields : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ place, place < shape.fields → pattern.Within (place + pattern.params) (shape.field place)
  own : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → shape.kin own < pattern.kinds.length
  arms : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ place, place < shape.arms own → pattern.Within (shape.before false (shape.own_at own) + pattern.params + place) (shape.arm own place)
  aims : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ i, i < (pattern.kin (shape.kin own)).indices → pattern.Within (shape.before false (shape.own_at own) + pattern.params + shape.arms own) (shape.aim own i)
  targets : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ i, i < kin.indices → pattern.Within (shape.fields + pattern.params) (shape.target i)
  level : ∀ name ∈ pattern.level.parameters, name ∈ pattern.names
/-- What it says names these constants alone, or takes fields of these types alone. -/
structure Names (among : Int → Prop) : Prop where
  params : ∀ place, place < pattern.params → ∀ id, (pattern.param place).uses id → among id
  indices : ∀ kin ∈ pattern.kinds, ∀ place, place < kin.indices → ∀ id, (kin.index place).uses id → among id
  fields : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ place, place < shape.fields → ∀ id, (shape.field place).uses id → among id
  arms : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ place, place < shape.arms own → ∀ id, (shape.arm own place).uses id → among id
  aims : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ i, i < (pattern.kin (shape.kin own)).indices → ∀ id, (shape.aim own i).uses id → among id
  targets : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ i, i < kin.indices → ∀ id, (shape.target i).uses id → among id
theorem Names.wider {pattern : Pattern} {among more : Int → Prop} (names : pattern.Names among) (within : ∀ id, among id → more id) : pattern.Names more :=
  ⟨fun place low id is => within id (names.params place low id is), fun kin one place low id is => within id (names.indices kin one place low id is), fun kin one shape inside place low id is => within id (names.fields kin one shape inside place low id is), fun kin one shape inside own low place few id is => within id (names.arms kin one shape inside own low place few id is), fun kin one shape inside own low i few id is => within id (names.aims kin one shape inside own low i few id is), fun kin one shape inside i few id is => within id (names.targets kin one shape inside i few id is)⟩
/-- No field may be taken out of a case where that is a proof: the first is no proof itself, and the next names it. -/
def _root_.Language.Kernel.Shape.Hidden (shape : Shape) : Prop := 0 < shape.fields ∧ (∀ given, (shape.rank 0).value given ≠ 0) ∧ (shape.fields = 1 ∨ (shape.field 1).Mentions 0)
/-- What lets them in, wherever that is: no field lies above them but in a proposition, and no function to them; they are taken apart no further than their cases allow; and a type of one case without indices has the values of the block's types after the others, and holds nothing above it but what is hidden, and then none of these. -/
structure Right : Prop where
  said : pattern.Says
  distinct : pattern.names.Nodup
  apart : pattern.ids.Nodup
  below : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ place, place < shape.fields → (∀ given, (shape.rank place).value given ≤ pattern.level.value given) ∨ pattern.above = true
  arms_below : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ place, place < shape.arms own → (∀ given, (Level.imax (shape.arm_rank own place) pattern.level).value given ≤ pattern.level.value given)
  above : pattern.above = true → pattern.level.Same .zero
  anywhere : pattern.anywhere = true → pattern.above = false ∧ ((∀ given, pattern.level.value given ≠ 0) ∨ (∃ kin, pattern.kinds = [kin] ∧ kin.cases = []) ∨ (∃ kin shape, pattern.Lone kin shape) ∨ pattern.Bare)
  k : pattern.k = true → pattern.Bare
  plain : pattern.plain = true → pattern.above = false ∧ ∃ kin shape, pattern.Lone kin shape
  single : ∀ kin ∈ pattern.kinds, kin.indices = 0 → ∀ shape, kin.cases = [shape] → shape.places false = List.range shape.fields ∧ (pattern.above = true → shape.holds = 0 ∧ shape.Hidden)
/-- A function of the parameters and of so many of the others a case holds, or the type of one. -/
def among (function : Bool) (shape : Shape) (count : Nat) (body : Term) : Term := .gathered function pattern.params pattern.param (.gathered function count shape.field body)
/-- Whatever takes what this type takes takes these indices, over the parameters, so many of the others and so many values more. -/
def Aimed (before : World) (kin : Kin) (shape : Shape) (count arms : Nat) (arm indices : Nat → Term) : Prop := Typed before .none
  (pattern.among true shape count (.gathered true arms arm (.lambda (pattern.header kin) ((Term.bound 0).applied (binders pattern.params (count + arms + 1) ++ (List.range kin.indices).map fun i => (indices i).raised 1 0)))))
  (pattern.among false shape count (.gathered false arms arm (.pi (pattern.header kin) (.sort pattern.level))))
/-- Where they are let in: by the rules of the world before them their parameters and indices are types, and that of each value of another type is one of its level, as is each that a value of a type of theirs is a function of; each value of a type of theirs that has indices, and each case of one, lies at such as the type takes; and all these name is declared there. -/
structure Fits (before : World) : Prop where
  params : Typed before .none (.gathered true pattern.params pattern.param (.sort .zero)) (.gathered false pattern.params pattern.param (.sort (.successor .zero)))
  indices : ∀ kin ∈ pattern.kinds, 0 < kin.indices → Typed before .none (.gathered true pattern.params pattern.param (.gathered true kin.indices kin.index (.sort .zero))) (.gathered false pattern.params pattern.param (.gathered false kin.indices kin.index (.sort (.successor .zero))))
  fields : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ place, place < shape.fields → (shape.field place).Ranked before (pattern.among · shape place) (shape.rank place)
  arms : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → ∀ place, place < shape.arms own →
    (shape.arm own place).Ranked before (fun function body => pattern.among function shape (shape.before false (shape.own_at own)) (.gathered function place (shape.arm own) body)) (shape.arm_rank own place)
  aims : ∀ kin ∈ pattern.kinds, ∀ shape ∈ kin.cases, ∀ own, own < shape.holds → 0 < (pattern.kin (shape.kin own)).indices → pattern.Aimed before (pattern.kin (shape.kin own)) shape (shape.before false (shape.own_at own)) (shape.arms own) (shape.arm own) (shape.aim own)
  targets : ∀ kin ∈ pattern.kinds, 0 < kin.indices → ∀ shape ∈ kin.cases, pattern.Aimed before kin shape shape.fields 0 (fun _ => .sort .zero) shape.target
  names : pattern.Names fun id => before.declared id ≠ none
/-- The world has all that they declare. -/
structure Declared (pattern : Pattern) (world : World) : Prop where
  each : ∀ one ∈ pattern.added, world.declared one.1 = some one.2.1
  block : ∀ id ∈ pattern.types, world.block id = some pattern.block
end Pattern

/-! ### Each of them, and what is declared with it -/

namespace Pattern
variable {pattern : Pattern} {world : World}
theorem kin_is {place : Nat} (low : place < pattern.kinds.length) : pattern.kin place = pattern.kinds[place] := by rw [kin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low]; rfl
theorem kin_among (s : Fin pattern.kinds.length) : pattern.kin s ∈ pattern.kinds := kin_is s.isLt ▸ List.getElem_mem s.isLt
/-- One of all their cases, and what it is. -/
abbrev Case (pattern : Pattern) := (s : Fin pattern.kinds.length) × Fin (pattern.kin s).cases.length
abbrev shape (pattern : Pattern) (case : pattern.Case) : Shape := (pattern.kin case.1).cases[case.2]
theorem shape_among (case : pattern.Case) : pattern.shape case ∈ (pattern.kin case.1).cases := List.getElem_mem case.2.isLt
theorem own_among {s : Fin pattern.kinds.length} {one : Int × Entry} (inside : one ∈ pattern.own s (pattern.kin s)) : one ∈ pattern.added :=
  List.mem_flatten.mpr ⟨_, List.mem_iff_getElem.mpr ⟨s, by rw [List.length_mapIdx]; exact s.isLt, by rw [List.getElem_mapIdx, ← kin_is s.isLt]⟩, inside⟩
/-- Each is declared with one of them. -/
theorem added_own {one : Int × Entry} (inside : one ∈ pattern.added) : ∃ s : Fin pattern.kinds.length, one ∈ pattern.own s (pattern.kin s) := by
  obtain ⟨row, among, inside⟩ := List.mem_flatten.mp inside
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem among
  rw [List.length_mapIdx] at low
  exact ⟨⟨place, low⟩, by rw [List.getElem_mapIdx, ← kin_is low] at inside; exact inside⟩
/-- Which is a type, a case of one or a recursor. -/
theorem own_is {s : Fin pattern.kinds.length} {one : Int × Entry} (inside : one ∈ pattern.own s (pattern.kin s)) :
    one = ((pattern.kin s).type, ⟨pattern.names, pattern.header (pattern.kin s), .postulate⟩, some pattern.block) ∨
    (∃ at_ : Fin (pattern.kin s).cases.length, one = ((pattern.shape ⟨s, at_⟩).id, ⟨pattern.names, pattern.case_type s (pattern.shape ⟨s, at_⟩), .case (pattern.kin s).type (pattern.shape ⟨s, at_⟩).size⟩, none)) ∨
    one = ((pattern.kin s).recursor, ⟨pattern.levels, pattern.recursor_type s, .recursor (pattern.facts s (pattern.kin s))⟩, none) := by
  simp only [own, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at inside
  rcases inside with (is | ⟨shape, among, rfl⟩) | is
  · exact .inl is
  · obtain ⟨at_, low, rfl⟩ := List.getElem_of_mem among; exact .inr (.inl ⟨⟨at_, low⟩, rfl⟩)
  · exact .inr (.inr is)
theorem own_type {s : Fin pattern.kinds.length} : ((pattern.kin s).type, ⟨pattern.names, pattern.header (pattern.kin s), .postulate⟩, some pattern.block) ∈ pattern.own s (pattern.kin s) := List.mem_cons_self
theorem own_case (case : pattern.Case) : ((pattern.shape case).id, ⟨pattern.names, pattern.case_type case.1 (pattern.shape case), .case (pattern.kin case.1).type (pattern.shape case).size⟩, none) ∈ pattern.own case.1 (pattern.kin case.1) :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, shape_among case, rfl⟩))
theorem own_recursor {s : Fin pattern.kinds.length} : ((pattern.kin s).recursor, ⟨pattern.levels, pattern.recursor_type s, .recursor (pattern.facts s (pattern.kin s))⟩, none) ∈ pattern.own s (pattern.kin s) := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
theorem type_among (s : Fin pattern.kinds.length) : (pattern.kin s).type ∈ pattern.ids := List.mem_map.mpr ⟨_, own_among own_type, rfl⟩
theorem case_among (case : pattern.Case) : (pattern.shape case).id ∈ pattern.ids := List.mem_map.mpr ⟨_, own_among (own_case case), rfl⟩
theorem recursor_among (s : Fin pattern.kinds.length) : (pattern.kin s).recursor ∈ pattern.ids := List.mem_map.mpr ⟨_, own_among own_recursor, rfl⟩
theorem type_of_types (s : Fin pattern.kinds.length) : (pattern.kin s).type ∈ pattern.types := List.mem_map.mpr ⟨_, kin_among s, rfl⟩
theorem types_are {id : Int} (among : id ∈ pattern.types) : ∃ s : Fin pattern.kinds.length, id = (pattern.kin s).type := by
  obtain ⟨kin, inside, rfl⟩ := List.mem_map.mp among
  obtain ⟨place, low, rfl⟩ := List.getElem_of_mem inside
  exact ⟨⟨place, low⟩, by rw [kin_is low]⟩
theorem types_among {id : Int} (among : id ∈ pattern.types) : id ∈ pattern.ids := by obtain ⟨s, rfl⟩ := types_are among; exact type_among s
theorem Declared.type_is (declared : pattern.Declared world) (s : Fin pattern.kinds.length) : world.declared (pattern.kin s).type = some ⟨pattern.names, pattern.header (pattern.kin s), .postulate⟩ := declared.each _ (own_among own_type)
theorem Declared.case_is (declared : pattern.Declared world) (case : pattern.Case) : world.declared (pattern.shape case).id = some ⟨pattern.names, pattern.case_type case.1 (pattern.shape case), .case (pattern.kin case.1).type (pattern.shape case).size⟩ := declared.each _ (own_among (own_case case))
theorem Declared.recursor_is (declared : pattern.Declared world) (s : Fin pattern.kinds.length) : world.declared (pattern.kin s).recursor = some ⟨pattern.levels, pattern.recursor_type s, .recursor (pattern.facts s (pattern.kin s))⟩ := declared.each _ (own_among own_recursor)
/-- What each of their constants is: a type, a case of one or a recursor. -/
theorem Declared.kinds (declared : pattern.Declared world) {id : Int} (among : id ∈ pattern.ids) {known : Kernel.Declared} (is : world.declared id = some known) : (id ∈ pattern.types ∧ known.kind = .postulate) ∨ (∃ of fields, known.kind = .case of fields) ∨ ∃ s : Fin pattern.kinds.length, id = (pattern.kin s).recursor ∧ known.kind = .recursor (pattern.facts s (pattern.kin s)) := by
  obtain ⟨one, inside, rfl⟩ := List.mem_map.mp among
  cases (declared.each _ inside).symm.trans is
  obtain ⟨s, inside⟩ := added_own inside
  rcases own_is inside with rfl | ⟨_, rfl⟩ | rfl
  · exact .inl ⟨type_of_types s, rfl⟩
  · exact .inr (.inl ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨s, rfl, rfl⟩)
/-- As no id is given twice, a type is no case and no recursor. -/
theorem Declared.type_apart (declared : pattern.Declared world) {id : Int} {known : Kernel.Declared} (is : world.declared id = some known) (other : known.kind ≠ .postulate) : id ∉ pattern.types := fun among => by
  obtain ⟨s, rfl⟩ := types_are among
  cases (declared.type_is s).symm.trans is; exact other rfl
end Pattern

/-! ### Where the values of a case stand -/

namespace Shape
variable {shape : Shape} {own : Bool}
theorem places_are {place : Nat} : place ∈ shape.places own ↔ shape.turns[place]?.map Option.isSome = some own := by
  simp only [places, List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨And.right, fun is => ⟨Decidable.byContradiction (fun late => by rw [List.getElem?_eq_none (by omega)] at is; cases is), is⟩⟩
theorem places_sorted : (shape.places own).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem places_low (at_ : Fin (shape.places own).length) : (shape.places own)[at_] < shape.size := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem at_.isLt)).1
theorem sorted_before {numbers : List Nat} (sorted : numbers.Pairwise (· < ·)) (at_ : Nat) (low : at_ < numbers.length) : (numbers.filter (· < numbers[at_])).length = at_ := by
  have split : ∀ last : Nat, numbers.filter (· < last) = (numbers.take at_).filter (· < last) ++ (numbers.drop at_).filter (· < last) := fun last => by rw [← List.filter_append, List.take_append_drop]
  rw [split, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil, List.length_take, Nat.min_eq_left (Nat.le_of_lt low)]
  · intro place among
    obtain ⟨index, low', rfl⟩ := List.getElem_of_mem among
    simp only [List.length_drop] at low'
    rw [List.getElem_drop]
    simp only [decide_eq_true_eq, Nat.not_lt]
    rcases Nat.eq_zero_or_pos index with rfl | some_
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp sorted _ _ low (by omega) (by omega))
  · intro place among
    obtain ⟨index, low', rfl⟩ := List.getElem_of_mem among
    simp only [List.length_take] at low'
    rw [List.getElem_take]
    exact decide_eq_true (List.pairwise_iff_getElem.mp sorted _ _ (by omega) low (by omega))
/-- As many of a kind stand before one as its number says. -/
theorem before_at (at_ : Fin (shape.places own).length) : shape.before own ((shape.places own)[at_]) = at_ := sorted_before places_sorted at_ at_.isLt
theorem before_low {place : Nat} : shape.before own place ≤ (shape.places own).length := List.length_filter_le _ _
/-- All of them stand before the end. -/
theorem before_end : shape.before own shape.size = (shape.places own).length :=
  congrArg List.length (List.filter_eq_self.mpr fun _ among => decide_eq_true (List.mem_range.mp (List.mem_filter.mp among).1))
/-- One stands before a place where its number is among those before it. -/
theorem before_one {place : Nat} (one : Fin (shape.places own).length) (low : one.val < shape.before own place) : (shape.places own)[one] < place := by
  refine Decidable.byContradiction fun late => ?_
  have none_ : ((shape.places own).drop one.val).filter (· < place) = [] := List.filter_eq_nil_iff.mpr fun other among => by
    obtain ⟨index, low', rfl⟩ := List.getElem_of_mem among
    rw [List.length_drop] at low'
    rw [List.getElem_drop, decide_eq_true_eq]
    have : (shape.places own)[one.val] ≤ (shape.places own)[one.val + index] := by
      rcases Nat.eq_zero_or_pos index with rfl | some_
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp places_sorted _ _ one.isLt (by omega) (by omega))
    exact fun less => late (Nat.lt_of_le_of_lt this less)
  have split := congrArg (fun numbers => (numbers.filter (· < place)).length) (List.take_append_drop one.val (shape.places own))
  simp only [List.filter_append, none_, List.append_nil] at split
  have := List.length_filter_le (· < place) ((shape.places own).take one.val)
  rw [split, List.length_take] at this
  exact absurd low (by rw [before]; omega)
theorem own_at_is (at_ : Fin shape.holds) : shape.own_at at_ = (shape.places true)[at_] := by rw [own_at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem at_.isLt]; rfl
theorem not_own (field : Fin shape.fields) : ¬ shape.turns[(shape.places false)[field]]?.map Option.isSome = some true := fun other => by
  have := places_are.mp (List.getElem_mem (l := shape.places false) field.isLt)
  rw [show (shape.places false)[field.val] = (shape.places false)[field] from rfl, other] at this; cases this
end Shape
namespace Pattern
variable {pattern : Pattern}
theorem lies_field {shape : Shape} {gap : Nat} (field : Fin shape.fields) : pattern.lies shape gap (shape.places false)[field] = shape.seen (shape.places false)[field] (shape.places false)[field] gap (shape.field field) :=
  (ite_eq_right (Shape.not_own field)).trans (by rw [Shape.before_at])
theorem lies_own {shape : Shape} {gap : Nat} (own : Fin shape.holds) : pattern.lies shape gap (shape.places true)[own] = pattern.held shape own (shape.places true)[own] gap :=
  (ite_eq_left (Shape.places_are.mp (List.getElem_mem own.isLt))).trans (by rw [Shape.before_at])
end Pattern
end Language.Kernel
