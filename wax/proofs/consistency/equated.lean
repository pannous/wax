/- The equality as wax declares it: `enum Equal(T: Sort(u), a: T): T -> Prop { refl: Equal(T, a, a) }`, alone in its block, with its recursor into every level. -/
import rules_taken
namespace Language.Kernel

/-- Such a type as it is declared: the name of its level parameter, and the ids of the type, its case and its recursor. -/
structure Equating where
  name : String
  type : Int
  case : Int
  recursor : Int
namespace Equating
variable (equating : Equating)
/-- A constant of its own, at its own level parameter. -/
def word (id : Int) : Term := .constant id [.parameter equating.name]
/-- That two values of a type are equal, and that one is itself. -/
def equal (type left right : Term) : Term := (equating.word equating.type).applied [type, left, right]
def itself (type value : Term) : Term := (equating.word equating.case).applied [type, value]
/-- A function of a type and a value of it, or the type of one. -/
def over (function : Bool) (body : Term) : Term := let binder := if function then Term.lambda else Term.pi; binder (.sort (.parameter equating.name)) (binder (.bound 0) body)
def header : Term := equating.over false (.pi (.bound 1) (.sort .zero))
def case_type : Term := equating.over false (equating.equal (.bound 1) (.bound 0) (.bound 0))
def block : Block := ⟨[equating.name], 2, [⟨equating.type, 1, [⟨equating.case, 0, equating.case_type⟩]⟩], false⟩
def levels : List String := ["motive level", equating.name]
/-- What is to be shown of a value and a proof that the first is equal to it. -/
def motive : Term := .pi (.bound 1) (.pi (equating.equal (.bound 2) (.bound 1) (.bound 0)) (.sort (.parameter "motive level")))
/-- What shows it: that it holds of the value itself. -/
def minor : Term := .apply (.apply (.bound 0) (.bound 1)) (equating.itself (.bound 2) (.bound 1))
def shared (function : Bool) (body : Term) : Term := let binder := if function then Term.lambda else Term.pi; equating.over function (binder equating.motive (binder equating.minor body))
def recursor_type : Term := equating.shared false (.pi (.bound 3) (.pi (equating.equal (.bound 4) (.bound 3) (.bound 0)) (.apply (.apply (.bound 3) (.bound 1)) (.bound 0))))
/-- What the recursor computes to at the case. -/
def rule : Term := equating.shared true (.bound 0)
def facts : Recursor := ⟨equating.type, [equating.case], [0], 4, 1, [equating.rule], true⟩
def added : List (Int × Entry) :=
  [(equating.type, ⟨[equating.name], equating.header, .postulate⟩, some equating.block), (equating.case, ⟨[equating.name], equating.case_type, .case equating.type 0⟩, none), (equating.recursor, ⟨equating.levels, equating.recursor_type, .recursor equating.facts⟩, none)]
def ids : List Int := [equating.type, equating.case, equating.recursor]
/-- What lets it in. -/
def Right : Prop := equating.ids.Nodup
/-- The world has all that it declares. -/
structure Declared (equating : Equating) (world : World) : Prop where
  each : ∀ one ∈ equating.added, world.declared one.1 = some one.2.1
  block : world.block equating.type = some equating.block
end Equating
end Language.Kernel
