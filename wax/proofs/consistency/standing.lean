/- What a world asks of the expressions its words are read as, one constant after the other: that each has its type, and computes as the rules say.
   Said of MetaLean's equality alone, so it can be shown of an environment without a word on derivations. -/
import reading
namespace Language.Kernel
open Metalean

/-! ### What a constant brings with it -/

variable {world : World}
/-- A term rests on this constant: it names it, or has a literal whose type or cases it is. -/
def Term.rests (world : World) : Term → Int → Prop
  | .constant id _, used => used = id
  | .apply a b, used | .lambda a b, used | .pi a b, used => a.rests world used ∨ b.rests world used
  | .letIn a b c, used => a.rests world used ∨ b.rests world used ∨ c.rests world used
  | .projection owner _ of, used => used = owner ∨ of.rests world used
  | .numeral _, used | .large _, used => ∃ counting, world.counting = some counting ∧ (counting.number.uses used ∨ counting.zero.uses used ∨ counting.successor.uses used)
  | .quoted _, used => ∃ type, world.text = some type ∧ type.uses used
  | _, _ => False
/-- One constant brings another: what the first computes to may name the second. -/
inductive World.Brings (world : World) (one : Int) : Int → Prop
  | type {declared : Declared} {id : Int} : world.declared one = some declared → declared.type.rests world id → world.Brings one id
  | value {declared : Declared} {value : Term} {id : Int} : world.declared one = some declared → declared.kind = .value value → value.rests world id → world.Brings one id
  | rule {declared : Declared} {facts : Recursor} {rule : Term} {id : Int} : world.declared one = some declared → declared.kind = .recursor facts → rule ∈ facts.rules → rule.rests world id → world.Brings one id
  | proof {id case : Int} {declared : Declared} {facts : Recursor} : world.declared id = some declared → declared.kind = .recursor facts → facts.k = true → one = facts.of → facts.cases[0]? = some case → world.Brings one case
  | case {single : Single} : world.single one = some single → world.Brings one single.case
  | owner {single : Single} {id : Int} : world.single id = some single → one = single.case → world.Brings one id
  | fields {single : Single} {id : Int} : world.single one = some single → single.type.rests world id → world.Brings one id
  | counts {counting : Counting} {id : Int} : world.counting = some counting → (counting.number.uses one ∨ counting.zero.uses one ∨ counting.successor.uses one) → (counting.number.uses id ∨ counting.zero.uses id ∨ counting.successor.uses id) → world.Brings one id
  | shortcut {kind : Shortcut} {counting : Counting} {id : Int} {term : Term} : world.shortcut one kind → world.counting = some counting → term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no] → term.rests world id → world.Brings one id
  | signs {kind : Shortcut} {natural negative : Term} {id : Int} : world.shortcut one kind → world.signs = some (natural, negative) → (natural.rests world id ∨ negative.rests world id) → world.Brings one id
  | truths {declared : Declared} {operation : Texts} {yes no : Term} {id : Int} : world.declared one = some declared → declared.kind = .texts operation → world.truths = some (yes, no) → (yes.rests world id ∨ no.rests world id) → world.Brings one id
  | texts {declared : Declared} {operation : Texts} {type : Term} {id : Int} : world.declared one = some declared → declared.kind = .texts operation → world.text = some type → type.uses id → world.Brings one id
/-- The constants a term rests on, those they bring, and so on. -/
inductive Term.Comes (world : World) (t : Term) : Int → Prop
  | named {id : Int} : t.rests world id → t.Comes world id
  | brings {id other : Int} : t.Comes world other → world.Brings other id → t.Comes world id

/-! ### How it stands -/

/-- A term without open binders or free variables, that names no level parameter but these. -/
structure Term.Shut (names : List String) (t : Term) : Prop where
  whole : t.loose = 0
  bare : t.frees = []
  own : ∀ name ∈ t.parameters, name ∈ names
/-- What a world's rules speak of is shut. -/
structure World.Shut (world : World) : Prop where
  types : ∀ id declared, world.declared id = some declared → declared.type.Shut declared.levels
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.Shut declared.levels
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ rule ∈ facts.rules, rule.Shut declared.levels
  counting : ∀ counting, world.counting = some counting → (∃ number zero successor, counting.number = .constant number [] ∧ counting.zero = .constant zero [] ∧ counting.successor = .constant successor []) ∧ counting.yes.Shut [] ∧ counting.no.Shut []
  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.Shut [] ∧ negative.Shut []
  truths : ∀ yes no, world.truths = some (yes, no) → yes.Shut [] ∧ no.Shut []
  text : ∀ type, world.text = some type → ∃ id, type = .constant id []
  /-- a type of one case is declared at as many levels as its case's type speaks of -/
  singles : ∀ id single, world.single id = some single → single.type.Shut single.levels ∧ ∃ declared, world.declared id = some declared ∧ declared.levels.length = single.levels.length

variable {ζ : Sigs}
/-- How far a value of a type is taken into its fields: `one done left K T` says that where the case, given the parameters and `done` fields, still has the type K, the field `left` places on has the type T.
    Out of a proof each field taken is a proof, and so is each one before it that the rest names. -/
inductive Unfolds (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (part : Nat → Expr ζ ℓ n) (proof : Prop) : Nat → Nat → Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | here {done : Nat} {domain : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : (proof → E[Γ] ⊢ domain : .prop) → Unfolds E Γ part proof done 0 (.forallE domain body) domain
  | later {done left : Nat} {domain result : Expr ζ ℓ n} {body : Expr ζ ℓ (n + 1)} : (proof → (∃ still : Expr ζ ℓ n, body = still.wk) ∨ E[Γ] ⊢ domain : .prop) → Unfolds E Γ part proof (done + 1) left (body.inst (part done)) result →
      Unfolds E Γ part proof done (left + 1) (.forallE domain body) result
/-- The world with these functions computed at once, whatever others were. -/
def World.computing (world : World) (shortcut : Int → Shortcut → Prop) : World := { world with shortcut }
/-- One world declares this id at the levels and with the type that the other does, and its counts are the other's. -/
structure World.Heads (other world : World) (id : Int) : Prop where
  head : (other.declared id).map (fun declared => (declared.levels, declared.type)) = (world.declared id).map fun declared => (declared.levels, declared.type)
  counting : ∀ counting, other.counting = some counting → world.counting = some counting
theorem World.Heads.same {world : World} {id : Int} : world.Heads world id := ⟨rfl, fun _ is => is⟩
theorem World.Heads.known {other world : World} {id : Int} (heads : other.Heads world id) {names : List String} {type : Term} {kind : Kind} (known : world.declared id = some ⟨names, type, kind⟩) : ∃ kind, other.declared id = some ⟨names, type, kind⟩ := by
  have same := heads.head
  rw [known, Option.map_some] at same
  obtain ⟨⟨_, _, kind⟩, is, same⟩ := Option.map_eq_some_iff.mp same
  cases same; exact ⟨kind, is⟩
/-- How a type of one case and no index stands. -/
structure Single.Stands (ℓ : Nat) (E : Env ζ) (M : Meanings ζ) (world : World) (id : Int) (single : Single) (level : Level) : Prop where
  /-- the level it lies in, given its own, whatever else computes -/
  ranks : ∀ other : World, other.Heads world id → ∀ (h : Hypotheses) levels parameters sort level', Typed other h ((Term.constant id levels).applied parameters) sort → Becomes other h sort (.sort level') → level'.Same (level.given single.levels levels)
  proof : level.Same .zero → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters l, E[Γ] ⊢ M.call id levels parameters : .sort l → l = .zero
  long : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters l, E[Γ] ⊢ M.call id levels parameters : .sort l → parameters.length = single.parameters
  /-- its case makes values of it -/
  case_ : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters fields A, parameters.length = single.parameters → fields.length = single.fields → E[Γ] ⊢ M.call single.case levels (parameters ++ fields) : A →
    E[Γ] ⊢ M.call single.case levels (parameters ++ fields) : M.call id levels parameters
  /-- a field of the case computes to what the case was given -/
  field : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters fields (place : Nat) value A, parameters.length = single.parameters → fields.length = single.fields → fields[place]? = some value →
    E[Γ] ⊢ M.projection id (place + 1) (M.call single.case levels (parameters ++ fields)) : A → E[Γ] ⊢ M.projection id (place + 1) (M.call single.case levels (parameters ++ fields)) ≡ value : A
  /-- a field has the type its case gives it -/
  unfolds : ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters e (place : Nat) T, parameters.length = single.parameters → E[Γ] ⊢ e : M.call id levels parameters →
    Unfolds E Γ (fun done => M.projection id (done + 1) e) (level.Same .zero) 0 place ((single.type.under single.parameters).meant M (by_name single.levels levels) (fun _ => .prop) (put 0 parameters fun _ => .prop)) T →
    E[Γ] ⊢ M.projection id (place + 1) e : T
  /-- a value that is no proof is no more than its fields -/
  eta : single.plain = true → ¬ level.Same .zero → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters e, parameters.length = single.parameters → E[Γ] ⊢ e : M.call id levels parameters →
    E[Γ] ⊢ e ≡ M.call single.case levels (parameters ++ (List.range single.fields).map fun (place : Nat) => M.projection id ((place : Int) + 1) e) : M.call id levels parameters
/-- How many arguments a function on a quotient takes before the value of the quotient. -/
def Quotienting.before : Quotienting → Nat | .lift => 5 | .induct => 4
/-- A function on a quotient computes at a value made of one of the type's own: it gives what the function it was given does. -/
def Quotienting.Computes (part : Quotienting) (ℓ : Nat) (E : Env ζ) (M : Meanings ζ) (id maker : Int) : Prop := ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels others (before : List (Expr ζ ℓ n)) function carrier relation value A,
  before.length = part.before → before[3]? = some function → E[Γ] ⊢ M.call id levels (before ++ [M.call maker others [carrier, relation, value]]) : A →
  E[Γ] ⊢ M.call id levels (before ++ [M.call maker others [carrier, relation, value]]) ≡ .app function value : A
/-- A constant stands in MetaLean, where levels are given with so many parameters: it is read as a closed expression of its type, and computes there as the rules say. -/
structure Stands (ℓ : Nat) (E : Env ζ) (M : Meanings ζ) (world : World) (id : Int) : Prop where
  /-- given as many levels as it is declared at -/
  long : ∀ declared, world.declared id = some declared → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels A, E[Γ] ⊢ (M.constant id levels).wkClosed : A → levels.length = declared.levels.length
  type : ∀ declared, world.declared id = some declared → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length → E[#t[]] ⊢ M.constant id levels : declared.type.means M (by_name declared.levels levels) fun _ => .prop
  value : ∀ declared value, world.declared id = some declared → declared.kind = .value value → ∀ (levels : List (Metalean.Level ℓ)), levels.length = declared.levels.length →
    E[#t[]] ⊢ M.constant id levels ≡ value.means M (by_name declared.levels levels) (fun _ => .prop) : declared.type.means M (by_name declared.levels levels) fun _ => .prop
  iota : ∀ declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels others (before parameters fields : List (Expr ζ ℓ n)) (place : Nat) case rule A,
    before.length = facts.shared + facts.indices → facts.cases[place]? = some case → facts.fields[place]? = some fields.length → facts.rules[place]? = some rule → E[Γ] ⊢ M.call id levels (before ++ [M.call case others (parameters ++ fields)]) : A →
    E[Γ] ⊢ M.call id levels (before ++ [M.call case others (parameters ++ fields)]) ≡ (rule.means M (by_name declared.levels levels) fun _ => (.prop : Expr ζ ℓ 0)).wkClosed.appList (before.take facts.shared ++ fields) : A
  /-- where a recursor of it takes each proof for the one case, it lies in Prop -/
  proofs : ∀ other declared facts, world.declared other = some declared → declared.kind = .recursor facts → facts.k = true → facts.of = id → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels parameters l, E[Γ] ⊢ M.call id levels parameters : .sort l → l = .zero
  quotient : ∀ declared part maker, world.declared id = some declared → declared.kind = .quotient part → world.made = some maker → part.Computes ℓ E M id maker
  joined : ∀ declared, world.declared id = some declared → declared.kind = .texts .joined → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels one other A,
    E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] : A → E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] ≡ (M.text (one ++ other)).wkClosed : A
  compared : ∀ declared yes no, world.declared id = some declared → declared.kind = .texts .equal → world.truths = some (yes, no) → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels one other A,
    E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] : A → ∀ (given_ : String → Metalean.Level ℓ) free, E[Γ] ⊢ M.call id levels [(M.text one).wkClosed, (M.text other).wkClosed] ≡ (if one = other then yes else no).means M given_ free : A
  /-- it computes at once what it is computed as -/
  shortcut : ∀ kind counting, world.shortcut id kind → world.counting = some counting → ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ∀ levels a b result A, kind.Gives counting world.signs a b result →
    E[Γ] ⊢ M.call id levels [(M.number a).wkClosed, (M.number b).wkClosed] : A → ∀ (given_ : String → Metalean.Level ℓ) free, E[Γ] ⊢ M.call id levels [(M.number a).wkClosed, (M.number b).wkClosed] ≡ result.means M given_ free : A
  /-- a count is as many of what comes next -/
  counts : ∀ counting, world.counting = some counting → counting.number = .constant id [] → ∀ (given_ : String → Metalean.Level ℓ) count, (M.number 0 = counting.zero.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) ∧
    (M.number (count + 1) = .app (counting.successor.means M given_ fun _ => (.prop : Expr ζ ℓ 0)) (M.number count)) ∧ E[#t[]] ⊢ M.number count : counting.number.means M given_ fun _ => .prop
  texts : world.text = some (.constant id []) → ∀ (given_ : String → Metalean.Level ℓ) value, E[#t[]] ⊢ M.text value : (Term.constant id []).means M given_ fun _ => .prop
  single : ∀ single, world.single id = some single → ∃ level, single.Stands ℓ E M world id level
  /-- a field is read as MetaLean's of its place, or as nothing -/
  part : ∀ field, (∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = untyped) ∨ ∀ {ℓ n : Nat} (e : Expr ζ ℓ n), M.projection id field e = .proj (field - 1).toNat e
end Language.Kernel
