/- Types whose cases hold nothing, or one value of the type itself: a truth, a count. Each stands alone in its block, and is declared with its cases and its recursor. -/
import rules_taken
namespace Language.Kernel

/-- Such a type as it is declared: its level parameters, the level it lies in, its id, its cases and which of them hold a value, its recursor, and how far it is taken apart: into every level or into Prop alone, a value no more than its case, each proof the one case. -/
structure Links where
  names : List String
  level : Level
  type : Int
  cases : List (Int × Bool)
  recursor : Int
  anywhere : Bool
  plain : Bool
  k : Bool
namespace Links
variable (links : Links)
/-- A constant of its own, at its own level parameters. -/
def word (id : Int) : Term := .constant id (links.names.map .parameter)
/-- The type of a case. -/
def case_type (holds : Bool) : Term := if holds then .pi (links.word links.type) (links.word links.type) else links.word links.type
def block : Block := ⟨links.names, 0, [⟨links.type, 0, links.cases.map fun case => ⟨case.1, case.2.toNat, links.case_type case.2⟩⟩], links.plain⟩
/-- The level it is taken apart into, and the level parameters of its recursor. -/
def into : Level := if links.anywhere then .parameter "motive level" else .zero
def levels : List String := if links.anywhere then "motive level" :: links.names else links.names
/-- What is to be shown of a value. -/
def motive : Term := .pi (links.word links.type) (.sort links.into)
/-- What the recursor asks for at the case of this place, after what is to be shown and what shows it at the cases before. -/
def minor (place : Nat) : Term := match links.cases[place]? with
  | some (id, true) => .pi (links.word links.type) (.pi (.apply (.bound (place + 1)) (.bound 0)) (.apply (.bound (place + 2)) (.apply (links.word id) (.bound 1))))
  | some (id, false) => .apply (.bound place) (links.word id)
  | none => .sort .zero
/-- A function of what is to be shown and of what shows it at each case, or the type of one. -/
def over (function : Bool) (body : Term) : Term :=
  let binder := if function then Term.lambda else Term.pi
  binder links.motive ((List.range links.cases.length).foldr (fun place body => binder (links.minor place) body) body)
def recursor_type : Term := links.over false (.pi (links.word links.type) (.apply (.bound (links.cases.length + 1)) (.bound 0)))
/-- The recursor at its own level parameters, given all it takes, one binder further in. -/
def again : Term := (Term.constant links.recursor (links.levels.map .parameter)).applied (.bound (links.cases.length + 1) :: (List.range links.cases.length).map (fun place => .bound (links.cases.length - place)) ++ [.bound 0])
/-- What the recursor computes to at a case. -/
def rule (place : Nat) (holds : Bool) : Term :=
  links.over true (if holds then .lambda (links.word links.type) (.apply (.apply (.bound (links.cases.length - place)) (.bound 0)) links.again) else .bound (links.cases.length - 1 - place))
def facts : Recursor := ⟨links.type, links.cases.map (·.1), links.cases.map (·.2.toNat), 1 + links.cases.length, 0, links.cases.mapIdx fun place case => links.rule place case.2, links.k⟩
def added : List (Int × Entry) :=
  (links.type, ⟨links.names, .sort links.level, .postulate⟩, some links.block) :: (links.cases.map fun case => (case.1, ⟨links.names, links.case_type case.2, .case links.type case.2.toNat⟩, none)) ++ [(links.recursor, ⟨links.levels, links.recursor_type, .recursor links.facts⟩, none)]
def ids : List Int := links.added.map (·.1)
/-- What lets it in: it names only its own level parameters, is taken apart no further than its cases allow, and is no type of one case that holds a value of it. -/
structure Right : Prop where
  distinct : links.names.Nodup
  apart : links.ids.Nodup
  own : ∀ name ∈ links.level.parameters, name ∈ links.names
  anywhere : links.anywhere = true → (∀ given, links.level.value given ≠ 0) ∨ links.cases = [] ∨ ∃ id, links.cases = [(id, false)]
  plain : links.plain = true → ∃ id, links.cases = [(id, false)]
  k : links.k = true → links.level.Same .zero ∧ ∃ id, links.cases = [(id, false)]
  single : ∀ id, links.cases ≠ [(id, true)]
/-- The world has all that it declares. -/
structure Declared (links : Links) (world : World) : Prop where
  each : ∀ one ∈ links.added, world.declared one.1 = some one.2.1
  block : world.block links.type = some links.block
end Links
end Language.Kernel
