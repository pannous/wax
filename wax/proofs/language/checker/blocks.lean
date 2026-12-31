/- The kernel's rules for types declared together: what their headers and cases must be before they are let in. No code is meant here; that
   the kernel's own checks keep to these rules is another theorem's. One table holds the type of every variable a check makes; what a judgement
   does not reach plays no part in it (`Typed.alone`). -/
import bounds
import reaching
import variables
import ends_in
namespace Language.Kernel

/-- The term is a type, of this level. -/
def Ranks (world : World) (hypotheses : Hypotheses) (type : Term) (level : Level) : Prop := ∃ sort, Typed world hypotheses type sort ∧ Becomes world hypotheses sort (.sort level)

/-- A function type's outermost binders gone into: each binder's variable with its type, and what is left in them. -/
inductive Opens (hypotheses : Hypotheses) : Term → List (Int × Term) → Term → Prop
  | rest : Opens hypotheses term [] term
  | binder : hypotheses key = some domain → Fresh hypotheses key domain [body] → Opens hypotheses (body.read key) inner rest → Opens hypotheses (.pi domain body) ((key, domain) :: inner) rest
/-- A function type given these variables, each of the type its binder asks for. -/
inductive Takes (world : World) (hypotheses : Hypotheses) : Term → List Int → Term → Prop
  | rest : Takes world hypotheses term [] term
  | next : Typed world hypotheses (.free key) type → Equal world hypotheses domain type → Takes world hypotheses (body.read key) keys rest → Takes world hypotheses (.pi domain body) (key :: keys) rest

/-- What the types of a block are checked with: the variable that stands for each and its count of indices, the variables of the parameters they share, and the level they lie in. -/
structure Frame where
  types : List Int
  indices : List Nat
  parameters : List Int
  level : Level
/-- The type of the block at this place, at the block's own parameters and at these indices, which name no type of the block. -/
structure Frame.Names (frame : Frame) (place : Nat) (indices : List Term) (term : Term) : Prop where
  is : ∃ key, frame.types[place]? = some key ∧ term = (Term.free key).applied (frame.parameters.map .free ++ indices)
  all : frame.indices[place]? = some indices.length
  without : ∀ index ∈ indices, index.Without frame.types
/-- A header: the block's parameters, then its indices, then the level the block lies in; it names no type of the block. -/
structure Frame.Header (frame : Frame) (world : World) (hypotheses : Hypotheses) (type : Term) (indices : Nat) : Prop where
  lies : ∃ level, Ranks world hypotheses type level
  without : type.Without frame.types
  ends : ∃ after entered rest level, Takes world hypotheses type frame.parameters after ∧ Opens hypotheses after entered rest ∧ entered.length = indices ∧
    Becomes world hypotheses rest (.sort level) ∧ level.Same frame.level
  /-- As it is written it has just these binders, whatever is given for the parameters. -/
  counts : type.spans = frame.parameters.length + indices ∧ type.Fixed frame.parameters.length
/-- Strictly positive: a field names a type of the block only as what it is, or as the result of a function, never in what the function takes. Whether it does. -/
inductive Frame.Positive (frame : Frame) (world : World) (hypotheses : Hypotheses) : Term → Bool → Prop
  | without : Becomes world hypotheses field type → type.Without frame.types → Positive frame world hypotheses field false
  | is {indices : List Term} : Becomes world hypotheses field type → frame.Names place indices type → Positive frame world hypotheses field true
  | function : Becomes world hypotheses field (.pi domain body) → domain.Without frame.types → hypotheses key = some domain → Fresh hypotheses key domain [body] →
      Positive frame world hypotheses (body.read key) holds → Positive frame world hypotheses field holds
/-- What a case's check finds: how many fields it has, which of them hold a type of the block, and whether each is a proof or an index of what the case makes. -/
structure CaseFound where
  fields : Nat
  recursive : List Nat
  determined : Bool
/-- A case of the block's type at this place: the block's parameters, then its fields, none above the block's level but where that is Prop, each strictly positive, and then that type. -/
structure Frame.Case (frame : Frame) (world : World) (hypotheses : Hypotheses) (place : Nat) (type : Term) (found : CaseFound) : Prop where
  lies : ∃ level, Ranks world hypotheses type level
  ends : ∃ after entered rest made indices, Takes world hypotheses type frame.parameters after ∧ Opens hypotheses after entered rest ∧ (frame.parameters ++ entered.map (·.1)).Nodup ∧ entered.length = found.fields ∧
    Becomes world hypotheses rest made ∧ frame.Names place indices made ∧
    ∀ (at_ : Nat) key field, entered[at_]? = some (key, field) → ∃ level, Ranks world hypotheses field level ∧ (frame.level.Same .zero ∨ level.AtMost frame.level) ∧
      frame.Positive world hypotheses field (decide (at_ + 1 ∈ found.recursive)) ∧ (found.determined = true → level.Same .zero ∨ .free key ∈ indices)
  counts : type.spans = frame.parameters.length + found.fields ∧ type.Fixed frame.parameters.length
  /-- It is a type of the block, no universe. -/
  low : ∀ level, type ≠ .sort level

/-- A type of a block as it is written: its header, and its cases over the block's types, `(Tree: Type) -> …`, as those are not declared yet. -/
structure WrittenType where
  type : Term
  cases : List Term
structure WrittenBlock where
  parameters : Nat
  types : List WrittenType
/-- A case's type with terms given for the block's types. -/
def WrittenBlock.given (block : WrittenBlock) (type : Term) (given : List Term) : Term := (type.under block.types.length).placed given 0
/-- How far the values of a block may be taken apart. -/
structure Taken where
  /-- into any level, not only into a proposition -/
  anywhere : Bool
  /-- a value is no more than its fields -/
  plain : Bool
  /-- each proof is the one case -/
  k : Bool
/-- What lets a block of plain types in: a variable for each type, the parameters of the first header, every header and every case right; and it is taken apart no further than its cases allow. -/
structure LicensedBlock (world : World) (block : WrittenBlock) (frame : Frame) (found : List (List CaseFound)) (taken : Taken) : Prop where
  right : ∃ hypotheses entered first rest, block.types[0]? = some first ∧ frame.types.length = block.types.length ∧
    (∀ (place : Nat) key type, frame.types[place]? = some key → block.types[place]? = some type → hypotheses key = some type.type) ∧
    Opens hypotheses first.type entered rest ∧ (frame.types ++ entered.map (·.1)).Nodup ∧ frame.parameters = entered.map (·.1) ∧ entered.length = block.parameters ∧ frame.indices.length = block.types.length ∧
    ∀ (place : Nat) type, block.types[place]? = some type → (∃ indices, frame.indices[place]? = some indices ∧ frame.Header world hypotheses type.type indices) ∧
      ∃ cases, found[place]? = some cases ∧ cases.length = type.cases.length ∧ ∀ (at_ : Nat) case facts, type.cases[at_]? = some case → cases[at_]? = some facts →
        frame.Case world hypotheses place (block.given case (frame.types.map .free)) facts
  anywhere : taken.anywhere = true → (∀ given, frame.level.value given ≠ 0) ∨ found = [[]] ∨ ∃ facts, found = [[facts]] ∧ facts.determined = true
  plain : taken.plain = true → ∃ facts, found = [[facts]] ∧ frame.indices = [0] ∧ facts.recursive = []
  k : taken.k = true → ∃ facts, found = [[facts]] ∧ frame.level.Same .zero ∧ facts.fields = 0
end Language.Kernel
