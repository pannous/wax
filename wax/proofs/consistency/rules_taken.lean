/- Taken by take_rules.py from wax/proofs/language. Not to be edited. -/
namespace Language.Kernel

inductive Level where
  | zero
  | successor (of : Level)
  | max (left right : Level)
  | imax (left right : Level)
  | parameter (name : String)

inductive Term where
  | bound (index : Nat)
  | free (id : Int)
  | sort (level : Level)
  | constant (id : Int) (levels : List Level)
  | apply (function argument : Term)
  | lambda (domain body : Term)
  | pi (domain body : Term)
  | letIn (type value body : Term)
  | numeral (value : Int)
  | large (limbs : List Int)
  | quoted (value : String)
  | projection (owner : Int) (field : Int) (of : Term)

def Term.loose : Term → Nat
  | .bound index => index + 1
  | .apply function argument => max function.loose argument.loose
  | .lambda domain body | .pi domain body => max domain.loose (body.loose - 1)
  | .letIn type value body => max (max type.loose value.loose) (body.loose - 1)
  | .projection _ _ of => of.loose
  | _ => 0

def Term.placed (values : List Term) (depth : Nat) : Term → Term
  | .bound index => if index < depth then .bound index else if index - depth < values.length then values[values.length - 1 - (index - depth)]?.getD (.bound index) else .bound (index - values.length)
  | .apply function argument => .apply (function.placed values depth) (argument.placed values depth)
  | .lambda domain body => .lambda (domain.placed values depth) (body.placed values (depth + 1))
  | .pi domain body => .pi (domain.placed values depth) (body.placed values (depth + 1))
  | .letIn type value body => .letIn (type.placed values depth) (value.placed values depth) (body.placed values (depth + 1))
  | .projection owner field of => .projection owner field (of.placed values depth)
  | term => term

def Level.given (names : List String) (levels : List Level) : Level → Level
  | .zero => .zero
  | .successor of => .successor (of.given names levels)
  | .max left right => .max (left.given names levels) (right.given names levels)
  | .imax left right => .imax (left.given names levels) (right.given names levels)
  | .parameter name => if name ∈ names then (levels[names.idxOf name]?).getD (.parameter name) else .parameter name

def Term.given (names : List String) (levels : List Level) : Term → Term
  | .sort level => .sort (level.given names levels)
  | .constant id held => .constant id (held.map (Level.given names levels))
  | .apply a b => .apply (a.given names levels) (b.given names levels)
  | .lambda a b => .lambda (a.given names levels) (b.given names levels)
  | .pi a b => .pi (a.given names levels) (b.given names levels)
  | .letIn a b c => .letIn (a.given names levels) (b.given names levels) (c.given names levels)
  | .projection owner field of => .projection owner field (of.given names levels)
  | term => term

def Term.enclosed (id : Int) (constant : Bool) (depth : Nat) : Term → Term
  | .free held => if held = id ∧ constant = false then .bound depth else .free held
  | .constant held levels => if held = id ∧ constant = true then .bound depth else .constant held levels
  | .apply function argument => .apply (function.enclosed id constant depth) (argument.enclosed id constant depth)
  | .lambda domain body => .lambda (domain.enclosed id constant depth) (body.enclosed id constant (depth + 1))
  | .pi domain body => .pi (domain.enclosed id constant depth) (body.enclosed id constant (depth + 1))
  | .letIn type value body => .letIn (type.enclosed id constant depth) (value.enclosed id constant depth) (body.enclosed id constant (depth + 1))
  | .projection owner field of => .projection owner field (of.enclosed id constant depth)
  | term => term

def Term.applied (function : Term) («given» : List Term) : Term := given.foldl .apply function

def Term.under : Nat → Term → Term
  | count + 1, .pi _ body => body.under count
  | _, term => term

def worth : List Nat → Nat
  | [] => 0
  | limb :: limbs => limb + 1000000000 * worth limbs

end Language.Kernel

/- The kernel's rules, said of terms: what computes to what, which terms are equal and what type a term has. No code is meant here; that
   the kernel's own functions keep to these rules is another theorem's. -/
namespace Language.Kernel

/-! ### What a level is worth -/

def Level.value («given» : String → Nat) : Level → Nat
  | .zero => 0
  | .successor of => of.value «given» + 1
  | .max left right => Nat.max (left.value «given») (right.value «given»)
  | .imax left right => if right.value «given» = 0 then 0 else Nat.max (left.value «given») (right.value «given»)
  | .parameter name => «given» name
/-- Two levels worth the same, whatever their parameters are. -/
def Level.Same (one other : Level) : Prop := ∀ «given», one.value «given» = other.value «given»

/-! ### What is declared -/

/-- The functions on counts that compute at once. -/
inductive Shortcut where | add | subtract | multiply | power | equal | atMost | divide | remainder | difference
/-- A recursor: the type it takes apart, that type's cases with their counts of fields and what it computes to at each, how many arguments
    its rules share and how many more come before the value taken apart. -/
structure Recursor where
  of : Int
  cases : List Int
  fields : List Nat
  shared : Nat
  indices : Nat
  rules : List Term
  /-- its type is a proposition of one case without fields, each proof of it that case -/
  k : Bool
inductive Quotienting where | lift | induct
inductive Texts where | joined | equal
/-- What an operation on two texts is a function of: two texts to a text, or to a truth. -/
def Texts.type (operation : Texts) (text truth : Term) : Term := .pi text (.pi text (match operation with | .joined => text | .equal => truth))
inductive Kind where
  /-- a constant that computes by nothing: an assumption, a type -/
  | postulate
  /-- a case of this type, which takes so many fields after the type's parameters -/
  | case (of : Int) (fields : Nat)
  | value (of : Term)
  /-- a constant whose value nobody reads -/
  | opaque
  | recursor (facts : Recursor)
  | quotient (part : Quotienting)
  | texts (operation : Texts)
structure Declared where
  levels : List String
  type : Term
  kind : Kind
/-- A case of a type: its count of fields and its type under the block's level parameters. -/
structure Case where
  id : Int
  fields : Nat
  type : Term
/-- A type of a block: how many indices it takes and its cases. -/
structure Family where
  id : Int
  indices : Nat
  cases : List Case
/-- Types declared together: their level parameters, how many parameters they all take, and the types. -/
structure Block where
  levels : List String
  parameters : Nat
  families : List Family
  /-- alone in its block, and no value of it holds another: a value is no more than its fields -/
  plain : Bool
/-- A type of one case and no index: how many parameters it takes, its case, and that case's type with its level parameters. -/
structure Single where
  parameters : Nat
  case : Int
  fields : Nat
  levels : List String
  type : Term
  plain : Bool
/-- What a type of one case and no index is, `none` for any other. -/
def Block.single (block : Block) (id : Int) : Option Single :=
  match block.families.find? (·.id = id) with
  | some ⟨_, 0, [case]⟩ => some ⟨block.parameters, case.id, case.fields, block.levels, case.type, block.plain⟩
  | _ => none
/-- The number type and what its literals and the truths are. -/
structure Counting where
  number : Term
  zero : Term
  successor : Term
  yes : Term
  no : Term
/-- What the rules know of the declarations made so far. -/
structure World where
  declared : Int → Option Declared
  /-- the block a type is declared in -/
  block : Int → Option Block
  /-- what a function on counts is computed as, where it is; it may be named as more than one -/
  shortcut : Int → Shortcut → Prop
  counting : Option Counting
  /-- the int's two cases -/
  signs : Option (Term × Term)
  /-- the type of a text, where it has one, and the truths a comparison of texts gives -/
  text : Option Term
  truths : Option (Term × Term)
  /-- the maker of a quotient's values -/
  made : Option Int
  /-- how many ids are «given» so far, those taken back included -/
  «given» : Nat
def World.single (world : World) (id : Int) : Option Single := (world.block id).bind (·.single id)

/-- The type the world's two truths are declared of. -/
def World.Truth (world : World) (truth : Term) : Prop := ∃ id no kind, world.truths = some (.constant id [], no) ∧ world.declared id = some ⟨[], truth, kind⟩
/-- The count a literal is. -/
def Term.count : Term → Option Nat
  | .numeral value => if 0 ≤ value then some value.toNat else none
  | .large limbs => some (worth (limbs.map Int.toNat))
  | _ => none
/-- What a function on counts gives, `ø` where it does not compute. -/
inductive Shortcut.Gives (counting : Counting) (signs : Option (Term × Term)) : Shortcut → Nat → Nat → Term → Prop
  | sum : result.count = some (a + b) → Gives counting signs .add a b result
  | difference : result.count = some (a - b) → Gives counting signs .subtract a b result
  | product : result.count = some (a * b) → Gives counting signs .multiply a b result
  | power : result.count = some (a ^ b) → Gives counting signs .power a b result
  | quotient : result.count = some (a / b) → Gives counting signs .divide a b result
  | rest : result.count = some (a % b) → Gives counting signs .remainder a b result
  | same : a = b → Gives counting signs .equal a b counting.yes
  | unlike : a ≠ b → Gives counting signs .equal a b counting.no
  | within : a ≤ b → Gives counting signs .atMost a b counting.yes
  | above : b < a → Gives counting signs .atMost a b counting.no
  | whole : signs = some (natural, negative) → b ≤ a → result.count = some (a - b) → Gives counting signs .difference a b (.apply natural result)
  | below : signs = some (natural, negative) → a < b → result.count = some (b - a - 1) → Gives counting signs .difference a b (.apply negative result)

/-! ### Free variables, each of one type for good -/

/-- The type of each free variable. -/
abbrev Hypotheses := Int → Option Term
def Term.frees : Term → List Int
  | .free id => [id]
  | .apply a b | .lambda a b | .pi a b => a.frees ++ b.frees
  | .letIn a b c => a.frees ++ b.frees ++ c.frees
  | .projection _ _ of => of.frees
  | _ => []
/-- The names of a level's parameters, and of those of all levels a term names. -/
def Level.parameters : Level → List String
  | .zero => []
  | .successor of => of.parameters
  | .max a b | .imax a b => a.parameters ++ b.parameters
  | .parameter name => [name]
def Term.parameters : Term → List String
  | .sort level => level.parameters
  | .constant _ levels => levels.flatMap Level.parameters
  | .apply a b | .lambda a b | .pi a b => a.parameters ++ b.parameters
  | .letIn a b c => a.parameters ++ b.parameters ++ c.parameters
  | .projection _ _ of => of.parameters
  | _ => []
/-- It names no level parameter but these. -/
def Term.Owns (names : List String) (term : Term) : Prop := ∀ name ∈ term.parameters, name ∈ names
/-- These hypotheses, and this variable's type. -/
def Hypotheses.with (hypotheses : Hypotheses) (id : Int) (type : Term) : Hypotheses := fun other => if other = id then some type else hypotheses other
/-- The variables a term names, those their types name, and so on. -/
inductive Reached (hypotheses : Hypotheses) (term : Term) : Int → Prop
  | named {id : Int} : id ∈ term.frees → Reached hypotheses term id
  | typed {id other : Int} {type : Term} : Reached hypotheses term other → hypotheses other = some type → id ∈ type.frees → Reached hypotheses term id
/-- It names no variable the other does not reach. -/
def Term.Within (one : Term) (hypotheses : Hypotheses) (other : Term) : Prop := ∀ id ∈ one.frees, Reached hypotheses other id
/-- A variable of this type that a binder's body may be read with: none of what its own type and these terms reach is it, and each variable they reach has a type. -/
structure Fresh (hypotheses : Hypotheses) (id : Int) (type : Term) (terms : List Term) : Prop where
  apart : ∀ term ∈ type :: terms, ∀ other, Reached hypotheses term other → other ≠ id ∧ ∃ held, hypotheses other = some held
/-- A binder's body read with this free variable. -/
abbrev Term.read (body : Term) (id : Int) : Term := body.placed [.free id] 0

/-! ### The rules -/

mutual
/-- What a term computes to, each step forwards: what has a type becomes only what has that type. -/
inductive Becomes (world : World) : Hypotheses → Term → Term → Prop
  | here (term : Term) : Becomes world hypotheses term term
  | past : (∀ id ∈ next.frees, Reached hypotheses one id) → Becomes world hypotheses one next → Becomes world hypotheses next other → Becomes world hypotheses one other
  | apply : Becomes world hypotheses function function' → Becomes world hypotheses argument argument' → Becomes world hypotheses (.apply function argument) (.apply function' argument')
  | projection : Becomes world hypotheses of of' → Becomes world hypotheses (.projection owner field of) (.projection owner field of')
  | beta : Becomes world hypotheses (.apply (.lambda domain body) argument) (body.placed [argument] 0)
  | zeta : Becomes world hypotheses (.letIn type value body) (body.placed [value] 0)
  | delta : world.declared key = some ⟨names, type, .value value⟩ → levels.length = names.length → Becomes world hypotheses (.constant key levels) (value.given names levels)
  | iota {facts : Recursor} {place : Nat} : world.declared key = some ⟨names, type, .recursor facts⟩ → before.length = facts.shared + facts.indices →
      facts.cases[place]? = some case → facts.fields[place]? = some fields.length → facts.rules[place]? = some rule →
      Becomes world hypotheses ((Term.constant key levels).applied (before ++ [(Term.constant case others).applied (parameters ++ fields)])) ((rule.given names levels).applied (before.take facts.shared ++ fields))
  | field {single : Single} {place : Nat} : world.single owner = some single → parameters.length = single.parameters → fields.length = single.fields → fields[place]? = some value →
      Becomes world hypotheses (.projection owner (place + 1) ((Term.constant single.case levels).applied (parameters ++ fields))) value
  | lifted : world.declared key = some ⟨names, type, .quotient .lift⟩ → world.made = some maker → before.length = 5 → before[3]? = some function →
      Becomes world hypotheses ((Term.constant key levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]])) (.apply function value)
  | induced : world.declared key = some ⟨names, type, .quotient .induct⟩ → world.made = some maker → before.length = 4 → before[3]? = some function →
      Becomes world hypotheses ((Term.constant key levels).applied (before ++ [(Term.constant maker others).applied [carrier, relation, value]])) (.apply function value)
  | joined : world.declared key = some ⟨names, type, .texts .joined⟩ → Becomes world hypotheses (.apply (.apply (.constant key levels) (.quoted one)) (.quoted other)) (.quoted (one ++ other))
  | compared : world.declared key = some ⟨names, type, .texts .equal⟩ → world.truths = some (yes, no) →
      Becomes world hypotheses (.apply (.apply (.constant key levels) (.quoted one)) (.quoted other)) (if one = other then yes else no)
  | none : world.counting = some counting → literal.count = some 0 → Becomes world hypotheses literal counting.zero
  | next : world.counting = some counting → literal.count = some (n + 1) → smaller.count = some n → Becomes world hypotheses literal (.apply counting.successor smaller)
  | shortcut : world.shortcut key shortcut → world.counting = some counting → one.count = some a → other.count = some b → shortcut.Gives counting world.signs a b result →
      Becomes world hypotheses (.apply (.apply (.constant key levels) one) other) result
  /-- a value that is no proof is its case at the parameters of its type, «given» its own fields; that these are all the parameters its type takes follows, since it lies in a sort -/
  | expanded {single : Single} : world.single owner = some single → single.plain = true → Typed world hypotheses one type →
      Becomes world hypotheses type ((Term.constant owner levels).applied parameters) → Typed world hypotheses ((Term.constant owner levels).applied parameters) sort → Becomes world hypotheses sort (.sort level) → ¬ level.Same .zero →
      Becomes world hypotheses one ((Term.constant single.case levels).applied (parameters ++ (List.range single.fields).map fun place => .projection owner (place + 1) one))
  /-- a proof of a proposition whose one case has no field is that case -/
  | only {facts : Recursor} : world.declared key = some ⟨names, held, .recursor facts⟩ → facts.k = true → facts.cases[0]? = some case → Typed world hypotheses one type →
      Becomes world hypotheses type ((Term.constant facts.of levels).applied parameters) → ((Term.constant facts.of levels).applied parameters).Within hypotheses type → Typed world hypotheses ((Term.constant case levels).applied shared) type' → Equal world hypotheses type' type →
      Becomes world hypotheses one ((Term.constant case levels).applied shared)
  /- a count and the case it stands for, read back -/
  | first : world.counting = some counting → literal.count = some 0 → Becomes world hypotheses counting.zero literal
  | successor : world.counting = some counting → literal.count = some (n + 1) → smaller.count = some n → Becomes world hypotheses (.apply counting.successor smaller) literal
/-- Which terms are equal by definition. -/
inductive Equal (world : World) : Hypotheses → Term → Term → Prop
  | here (term : Term) : Equal world hypotheses term term
  | turned : Equal world hypotheses one other → Equal world hypotheses other one
  | computed : (∀ id ∈ next.frees, Reached hypotheses one id) → Becomes world hypotheses one next → Equal world hypotheses next other → Equal world hypotheses one other
  /- a part put for an equal one -/
  | sort : one.Same other → Equal world hypotheses (.sort one) (.sort other)
  | constant : levels.length = others.length → (∀ (place : Nat) one other, levels[place]? = some one → others[place]? = some other → one.Same other) → Equal world hypotheses (.constant key levels) (.constant key others)
  | apply : Equal world hypotheses function function' → Equal world hypotheses argument argument' → Equal world hypotheses (.apply function argument) (.apply function' argument')
  | projection : Equal world hypotheses of of' → Equal world hypotheses (.projection owner field of) (.projection owner' field of')
  | lambda : Equal world hypotheses domain domain' → Fresh hypotheses key domain [body, body'] → Equal world (hypotheses.with key domain) (body.read key) (body'.read key) →
      Equal world hypotheses (.lambda domain body) (.lambda domain' body')
  | pi : Equal world hypotheses domain domain' → Fresh hypotheses key domain [body, body'] → Equal world (hypotheses.with key domain) (body.read key) (body'.read key) →
      Equal world hypotheses (.pi domain body) (.pi domain' body')
  /- by type -/
  | proofs : Proposition world hypotheses type → Typed world hypotheses one type → Typed world hypotheses other type' → Equal world hypotheses type type' → Equal world hypotheses one other
  | function : Typed world hypotheses other type → Becomes world hypotheses type (.pi domain' result) → (Term.pi domain' result).Within hypotheses type → Equal world hypotheses domain domain' → Fresh hypotheses key domain [body, other] →
      Equal world (hypotheses.with key domain) (body.read key) (.apply other (.free key)) → Equal world hypotheses (.lambda domain body) other
  | structure {single : Single} : world.single owner = some single → single.plain = true → parameters.length = single.parameters → fields.length = single.fields →
      Typed world hypotheses ((Term.constant single.case levels).applied (parameters ++ fields)) type → Typed world hypotheses other type' → Equal world hypotheses type type' →
      (∀ (place : Nat) field, fields[place]? = some field → Equal world hypotheses field (.projection owner (place + 1) other)) →
      Equal world hypotheses ((Term.constant single.case levels).applied (parameters ++ fields)) other
  | fieldless {single : Single} : world.single owner = some single → single.plain = true → single.fields = 0 → Typed world hypotheses one type → Typed world hypotheses other type' →
      Equal world hypotheses type type' → Becomes world hypotheses type ((Term.constant owner levels).applied parameters) → ((Term.constant owner levels).applied parameters).Within hypotheses type → Equal world hypotheses one other
/-- What type a term has. -/
inductive Typed (world : World) : Hypotheses → Term → Term → Prop
  | free : hypotheses key = some type → Typed world hypotheses (.free key) type
  | sort : Typed world hypotheses (.sort level) (.sort (.successor level))
  | constant : world.declared key = some ⟨names, type, kind⟩ → levels.length = names.length → Typed world hypotheses (.constant key levels) (type.given names levels)
  | apply : Typed world hypotheses function type → Becomes world hypotheses type (.pi domain body) → (Term.pi domain body).Within hypotheses type → Typed world hypotheses argument «given» → Equal world hypotheses «given» domain →
      Typed world hypotheses (.apply function argument) (body.placed [argument] 0)
  | lambda : Typed world hypotheses domain sort → Becomes world hypotheses sort (.sort level) → Fresh hypotheses key domain [body] → Typed world (hypotheses.with key domain) (body.read key) type →
      Typed world hypotheses (.lambda domain body) (.pi domain (type.enclosed key false 0))
  | pi : Typed world hypotheses domain sort → Becomes world hypotheses sort (.sort level) → Fresh hypotheses key domain [body] → Typed world (hypotheses.with key domain) (body.read key) sort' →
      Becomes world (hypotheses.with key domain) sort' (.sort level') → level''.Same (.imax level level') → Typed world hypotheses (.pi domain body) (.sort level'')
  | letIn : Typed world hypotheses type sort → Becomes world hypotheses sort (.sort level) → Typed world hypotheses value «given» → Equal world hypotheses «given» type →
      Typed world hypotheses (body.placed [value] 0) result → Typed world hypotheses (.letIn type value body) result
  | number : literal.count = some n → world.counting = some counting → Typed world hypotheses literal counting.number
  | text : world.text = some type → Typed world hypotheses (.quoted value) type
  /-- a field of a value of a type of one case: the type its case gives it, the parameters and the fields before it put in; out of a proof only a proof -/
  | field {single : Single} {place : Nat} : Typed world hypotheses of type → Becomes world hypotheses type ((Term.constant owner levels).applied parameters) → ((Term.constant owner levels).applied parameters).Within hypotheses type → world.single owner = some single → parameters.length = single.parameters →
      Typed world hypotheses ((Term.constant owner levels).applied parameters) sort → Becomes world hypotheses sort (.sort level) →
      Fielded world hypotheses owner of (level.Same .zero) 0 place (((single.type.given single.levels levels).under single.parameters).placed parameters 0) result →
      Typed world hypotheses (.projection owner (place + 1) of) result
/-- The type a case's type gives its field `left` places on, the fields before it each a projection of the value `of`. -/
inductive Fielded (world : World) : Hypotheses → Int → Term → Prop → Nat → Nat → Term → Term → Prop
  | here : (proof → Proposition world hypotheses domain) → Fielded world hypotheses owner of proof done 0 (.pi domain body) domain
  | later : (proof → 0 < body.loose → Proposition world hypotheses domain) → Fielded world hypotheses owner of proof (done + 1) left (body.placed [.projection owner (done + 1) of] 0) result →
      Fielded world hypotheses owner of proof done (left + 1) (.pi domain body) result
/-- The type lies in Prop. -/
inductive Proposition (world : World) : Hypotheses → Term → Prop
  | is : Typed world hypotheses type sort → Becomes world hypotheses sort (.sort level) → level.Same .zero → Proposition world hypotheses type
end

end Language.Kernel

namespace Language.Kernel

variable {world larger : World} {block : Option Block}

def Term.replaced (id : Int) (value : Term) : Term → Term
  | .free held => if held = id then value else .free held
  | .apply a b => .apply (Term.replaced id value a) (Term.replaced id value b)
  | .lambda a b => .lambda (Term.replaced id value a) (Term.replaced id value b)
  | .pi a b => .pi (Term.replaced id value a) (Term.replaced id value b)
  | .letIn a b c => .letIn (Term.replaced id value a) (Term.replaced id value b) (Term.replaced id value c)
  | .projection owner field of => .projection owner field (Term.replaced id value of)
  | term => term

def Term.instead (standing : List (Int × Term)) (term : Term) : Term := standing.foldl (fun term one => Term.replaced one.1 one.2 term) term

def Bounded (limbs : List Nat) : Prop := ∀ limb ∈ limbs, limb < 1000000000

def Topped (limbs : List Nat) : Prop := ∀ limb, limbs.getLast? = some limb → limb ≠ 0

def Hypotheses.none : Hypotheses := fun _ => Option.none

def typedBy (types : List Term) : Hypotheses := fun id => if 0 < id then types[(id - 1).toNat]? else none

def Fit (world : World) (types : List Term) : Nat → Term → Prop
  | depth, .bound index => index < depth
  | _, .free id => ∃ type, typedBy types id = some type
  | _, .constant id levels => ∀ declared, world.declared id = some declared → levels.length = declared.levels.length
  | depth, .apply one other => Fit world types depth one ∧ Fit world types depth other
  | depth, .lambda domain body | depth, .pi domain body => Fit world types depth domain ∧ Fit world types (depth + 1) body
  | depth, .letIn type value body => Fit world types depth type ∧ Fit world types depth value ∧ Fit world types (depth + 1) body
  | depth, .projection _ field of => 0 < field ∧ Fit world types depth of
  | _, .numeral value => 0 ≤ value
  | _, .large limbs => ∃ parts : List Nat, limbs = parts.map Int.ofNat ∧ Bounded parts ∧ Topped parts ∧ 0 < worth parts
  | _, _ => True

structure World.Whole (world : World) : Prop where
  /-- no declaration has the id 0, which a term that is no constant has -/
  unnamed : world.declared 0 = none
  types : ∀ id declared, world.declared id = some declared → Fit world [] 0 declared.type
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → Fit world [] 0 value
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ rule ∈ facts.rules, Fit world [] 0 rule
  /-- a recursor's type is declared, and each of its cases takes as many levels as it -/
  cases : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∃ owner, world.declared facts.of = some owner ∧ ∀ case ∈ facts.cases, case ≠ 0 ∧ ∀ made, world.declared case = some made → made.levels.length = owner.levels.length
  /-- the recursor of a type of one case has that case -/
  singles : ∀ id declared facts single, world.declared id = some declared → declared.kind = .recursor facts → world.single facts.of = some single → facts.cases = [single.case] ∧ facts.fields = [single.fields] ∧ facts.indices = 0
  /-- a case declared of a type of one case is that one -/
  made : ∀ id declared of fields single, world.declared id = some declared → declared.kind = .case of fields → world.single of = some single → single.case = id ∧ single.fields = fields
  /-- a type whose values are no more than their fields is alone in its block and has one case and no index -/
  plain : ∀ id block, world.block id = some block → block.plain = true → ∃ family case, block.families = [family] ∧ family.indices = 0 ∧ family.cases = [case]
  truths : ∀ yes no, world.truths = some (yes, no) → Fit world [] 0 yes ∧ Fit world [] 0 no
  counting : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], Fit world [] 0 term
  signs : ∀ natural negative, world.signs = some (natural, negative) → Fit world [] 0 natural ∧ Fit world [] 0 negative
  /-- a type of one case is declared, and its case's type speaks of as many levels as it -/
  structures : ∀ id single, world.single id = some single → Fit world [] 0 single.type ∧ ∃ declared, world.declared id = some declared ∧ declared.levels.length = single.levels.length
  /-- the type of a text -/
  literals : ∀ type, world.text = some type → Fit world [] 0 type
  /-- zero and successor are declared, and take no levels -/
  bare : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.zero, counting.successor], ∃ id declared, term = .constant id [] ∧ id ≠ 0 ∧ world.declared id = some declared ∧ declared.levels = []
  /-- a type of a block and its cases are declared, of as many levels -/
  families : ∀ id block family case, world.block id = some block → family ∈ block.families → family.id = id → case ∈ family.cases → ∃ owner made, world.declared id = some owner ∧ world.declared case.id = some made ∧ made.levels.length = owner.levels.length

def Term.named : Term → List (Int × Nat)
  | .constant id levels => [(id, levels.length)]
  | .apply a b | .lambda a b | .pi a b => a.named ++ b.named
  | .letIn a b c => a.named ++ b.named ++ c.named
  | .projection _ _ of => of.named
  | _ => []

def Term.Founded (world : World) (term : Term) : Prop := ∀ part ∈ term.named, ∃ declared, world.declared part.1 = some declared

def Term.Among (world : World) (ids : List Int) (term : Term) : Prop := ∀ part ∈ term.named, part.1 = 0 ∨ part.1 ∈ ids ∨ ∃ declared, world.declared part.1 = some declared

def World.with (world : World) (id : Int) (declared : Declared) (block : Option Block := none) : World :=
  { world with «given» := max world.given id.toNat, declared := fun other => if other = id then some declared else world.declared other, block := match block with | none => world.block | some block => fun other => if other = id then some block else world.block other }

structure World.Settled (world : World) : Prop where
  whole : world.Whole
  types : ∀ id declared, world.declared id = some declared → declared.type.Founded world
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → value.Founded world
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → (∀ rule ∈ facts.rules, rule.Among world []) ∧ ∀ case ∈ facts.cases, ∃ made, world.declared case = some made
  truths : ∀ yes no, world.truths = some (yes, no) → yes.Founded world ∧ no.Founded world
  counting : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], term.Founded world
  signs : ∀ natural negative, world.signs = some (natural, negative) → natural.Founded world ∧ negative.Founded world
  structures : ∀ id single, world.single id = some single → single.type.Founded world
  literals : ∀ type, world.text = some type → type.Founded world
  /-- a block an id names has a type of that id -/
  owned : ∀ id block, world.block id = some block → ∃ family ∈ block.families, family.id = id
  /-- the type of a recursor, and of a case, has a block -/
  owners : ∀ id declared, world.declared id = some declared → (∀ facts, declared.kind = .recursor facts → ∃ block, world.block facts.of = some block) ∧ ∀ of fields, declared.kind = .case of fields → ∃ block, world.block of = some block

def World.Free (world : World) (id : Int) (declared : Declared) : Prop := (∀ before, world.declared id = some before → before = ⟨declared.levels, declared.type, .postulate⟩ ∧ world.text ≠ some (.constant id [])) ∧ world.block id = none

structure Licensed (world : World) (hypotheses : Hypotheses) (declared : Declared) (law : Bool) (offered : Option Term) : Prop where
  owns : ∀ term ∈ declared.type :: offered.toList, term.Owns declared.levels
  typed : ∃ sort level, Typed world hypotheses declared.type sort ∧ Becomes world hypotheses sort (.sort level) ∧ (law = true → level.Same .zero)
  valued : ∀ value, offered = some value → ∃ «given», Typed world hypotheses value «given» ∧ Equal world hypotheses «given» declared.type
  row : ∀ operation, declared.kind = .texts operation → ∃ text truth, world.text = some text ∧ world.Truth truth ∧ Equal world hypotheses (operation.type text truth) declared.type

def Term.uses : Term → Int → Prop
  | .constant id _, used => used = id
  | .apply a b, used | .lambda a b, used | .pi a b, used => a.uses used ∨ b.uses used
  | .letIn a b c, used => a.uses used ∨ b.uses used ∨ c.uses used
  | .projection owner _ of, used => used = owner ∨ of.uses used
  | _, _ => False

structure Dependence where
  names : Int → Prop
  own : Prop

abbrev Dependences := Int → Option Dependence

def Dependences.Names (all : Dependences) (id used : Int) : Prop := ∃ one, all id = some one ∧ one.names used

inductive Dependences.Reaches (all : Dependences) : Int → Int → Prop
  | here {id} : all.Reaches id id
  | through {id used last} : all.Names id used → all.Reaches used last → all.Reaches id last

def Dependences.with (all : Dependences) (id : Int) (one : Dependence) : Dependences := fun other => if other = id then some one else all other

def Uses (terms : List Term) (id : Int) : Prop := ∃ term ∈ terms, term.uses id

inductive Kind.By : Kind → Bool → Option Term → Prop
  | supposed : Kind.By .postulate false none
  | value (is : Term) (law : Bool) : Kind.By (.value is) law (some is)
  | opaque (is : Term) : Kind.By .opaque false (some is)
  | texts (operation : Texts) : Kind.By (.texts operation) false none

def World.empty : World := ⟨fun _ => none, fun _ => none, fun _ _ => False, none, none, none, none, none, 0⟩

def falsehood : Term := .pi (.sort .zero) (.bound 0)

def World.Truths (world : World) (yes no : Term) : Prop := ∃ truth one two indices plain, yes = .constant one [] ∧ no = .constant two [] ∧
  (world.block truth = some ⟨[], 0, [⟨truth, indices, [⟨one, 0, .constant truth []⟩, ⟨two, 0, .constant truth []⟩]⟩], plain⟩ ∨ world.block truth = some ⟨[], 0, [⟨truth, indices, [⟨two, 0, .constant truth []⟩, ⟨one, 0, .constant truth []⟩]⟩], plain⟩)

def Counting.Of (counting : Counting) (world : World) : Prop := ∃ number zero successor plain,
  counting.number = .constant number [] ∧ counting.zero = .constant zero [] ∧ counting.successor = .constant successor [] ∧ world.truths = some (counting.yes, counting.no) ∧
  world.block number = some ⟨[], 0, [⟨number, 0, [⟨zero, 0, counting.number⟩, ⟨successor, 1, .pi counting.number counting.number⟩]⟩], plain⟩

def World.numbering (world : World) (counting : Counting) : World := { world with counting := some counting }

abbrev Entry := Declared × Option Block

def World.grown (world : World) (added : List (Int × Entry)) : World := added.foldl (fun world one => world.with one.1 one.2.1 one.2.2) world

def World.Opens (world : World) (added : List (Int × Entry)) : Prop := ∀ (place : Nat) one, added[place]? = some one → one.1 ≠ 0 ∧ (world.grown (added.take place)).Free one.1 one.2.1

def Quotients.u : Level := .parameter "u"

def Quotients.v : Level := .parameter "v"

def Quotients.former : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.sort u))

def Quotients.quotiented (quotient : Int) (type relation : Term) : Term := (Term.constant quotient [u]).applied [type, relation]

def Quotients.of (quotient : Int) : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.bound 1) (quotiented quotient (.bound 2) (.bound 1))))

def Quotients.lift (equality quotient : Int) : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.sort v) (.pi (.pi (.bound 2) (.bound 1))
  (.pi (.pi (.bound 3) (.pi (.bound 4) (.pi ((Term.bound 4).applied [.bound 1, .bound 0]) ((Term.constant equality [v]).applied [.bound 4, .apply (.bound 3) (.bound 2), .apply (.bound 3) (.bound 1)]))))
    (.pi (quotiented quotient (.bound 4) (.bound 3)) (.bound 3))))))

def Quotients.induct (quotient maker : Int) : Term := .pi (.sort u) (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero))) (.pi (.pi (quotiented quotient (.bound 1) (.bound 0)) (.sort .zero))
  (.pi (.pi (.bound 2) (.apply (.bound 1) ((Term.constant maker [u]).applied [.bound 3, .bound 2, .bound 0]))) (.pi (quotiented quotient (.bound 3) (.bound 2)) (.apply (.bound 2) (.bound 0))))))

def Quotients.entries (equality quotient maker : Int) : List Entry :=
  [(⟨["u"], former, .postulate⟩, none), (⟨["u"], of quotient, .postulate⟩, none), (⟨["u", "v"], lift equality quotient, .quotient .lift⟩, none), (⟨["u"], induct quotient maker, .quotient .induct⟩, none)]

def Quotients.parts (equality quotient maker lifter inducter : Int) : List (Int × Entry) := [quotient, maker, lifter, inducter].zip (entries equality quotient maker)

structure World.Within (world larger : World) : Prop where
  declared : ∀ {id names type kind}, world.declared id = some ⟨names, type, kind⟩ → ∃ now, larger.declared id = some ⟨names, type, now⟩ ∧ (kind = .postulate ∨ now = kind)
  block : ∀ {id block}, world.block id = some block → larger.block id = some block
  shortcut : ∀ {id shortcut}, world.shortcut id shortcut → larger.shortcut id shortcut
  counting : ∀ {counting}, world.counting = some counting → larger.counting = some counting
  signs : ∀ {signs}, world.signs = some signs → larger.signs = some signs
  text : ∀ {type}, world.text = some type → larger.text = some type
  truths : ∀ {truths}, world.truths = some truths → larger.truths = some truths
  made : ∀ {maker}, world.made = some maker → larger.made = some maker

theorem World.Within.single (within : world.Within larger) {id : Int} {single : Single} (is : world.single id = some single) : larger.single id = some single := by
  obtain ⟨block, there, is⟩ := Option.bind_eq_some_iff.mp is
  exact Option.bind_eq_some_iff.mpr ⟨block, within.block there, is⟩

theorem World.Within.known (within : world.Within larger) {id : Int} {names : List String} {type : Term} {kind : Kind} (is : world.declared id = some ⟨names, type, kind⟩) (computes : kind ≠ .postulate) : larger.declared id = some ⟨names, type, kind⟩ := by
  obtain ⟨now, there, assumed | rfl⟩ := within.declared is
  · exact absurd assumed computes
  · exact there

theorem Shortcut.Gives.wider {counting : Counting} {signs signs' : Option (Term × Term)} (within : ∀ {both}, signs = some both → signs' = some both) {shortcut : Shortcut} {a b : Nat} {result : Term} (h : shortcut.Gives counting signs a b result) : shortcut.Gives counting signs' a b result := by
  cases h <;> (first | exact .whole (within (by assumption)) (by assumption) (by assumption) | exact .below (within (by assumption)) (by assumption) (by assumption) | (constructor <;> assumption))

mutual
theorem Becomes.wider (within : world.Within larger) {hypotheses : Hypotheses} {one other : Term} : Becomes world hypotheses one other → Becomes larger hypotheses one other
  | .here term => .here term
  | .past reached is next => .past reached (is.wider within) (next.wider within)
  | .apply is next => .apply (is.wider within) (next.wider within)
  | .projection is => .projection (is.wider within)
  | .beta => .beta
  | .zeta => .zeta
  | .delta known long => .delta (within.known known (by nofun)) long
  | .iota known long case fields rule => .iota (within.known known (by nofun)) long case fields rule
  | .field known long count field => .field (within.single known) long count field
  | .lifted known maker long function => .lifted (within.known known (by nofun)) (within.made maker) long function
  | .induced known maker long function => .induced (within.known known (by nofun)) (within.made maker) long function
  | .joined known => .joined (within.known known (by nofun))
  | .compared known truths => .compared (within.known known (by nofun)) (within.truths truths)
  | .none known is => .none (within.counting known) is
  | .next known is smaller => .next (within.counting known) is smaller
  | .shortcut known counts a b gives => .shortcut (within.shortcut known) (within.counting counts) a b (gives.wider within.signs)
  | .expanded known plain typed is lies sort level => .expanded (within.single known) plain (typed.wider within) (is.wider within) (lies.wider within) (sort.wider within) level
  | .only known k case typed is reached made same => .only (within.known known (by nofun)) k case (typed.wider within) (is.wider within) reached (made.wider within) (same.wider within)
  | .first known is => .first (within.counting known) is
  | .successor known is smaller => .successor (within.counting known) is smaller
theorem Equal.wider (within : world.Within larger) {hypotheses : Hypotheses} {one other : Term} : Equal world hypotheses one other → Equal larger hypotheses one other
  | .here term => .here term
  | .turned is => .turned (is.wider within)
  | .computed reached is next => .computed reached (is.wider within) (next.wider within)
  | .sort is => .sort is
  | .constant long same => .constant long same
  | .apply is next => .apply (is.wider within) (next.wider within)
  | .projection is => .projection (is.wider within)
  | .lambda is fresh body => .lambda (is.wider within) fresh (body.wider within)
  | .pi is fresh body => .pi (is.wider within) fresh (body.wider within)
  | .proofs proposition one other same => .proofs (proposition.wider within) (one.wider within) (other.wider within) (same.wider within)
  | .function typed is reached domains fresh same => .function (typed.wider within) (is.wider within) reached (domains.wider within) fresh (same.wider within)
  | .structure known plain long count one other same each => .structure (within.single known) plain long count (one.wider within) (other.wider within) (same.wider within) fun place field is => (each place field is).wider within
  | .fieldless known plain empty one other same is reached => .fieldless (within.single known) plain empty (one.wider within) (other.wider within) (same.wider within) (is.wider within) reached
theorem Typed.wider (within : world.Within larger) {hypotheses : Hypotheses} {term type : Term} : Typed world hypotheses term type → Typed larger hypotheses term type
  | .free is => .free is
  | .sort => .sort
  | .constant known long => let ⟨_, is, _⟩ := within.declared known; .constant is long
  | .apply function is reached argument «given» => .apply (function.wider within) (is.wider within) reached (argument.wider within) (given.wider within)
  | .lambda domain sort fresh body => .lambda (domain.wider within) (sort.wider within) fresh (body.wider within)
  | .pi domain sort fresh body sort' level => .pi (domain.wider within) (sort.wider within) fresh (body.wider within) (sort'.wider within) level
  | .letIn type sort value «given» body => .letIn (type.wider within) (sort.wider within) (value.wider within) (given.wider within) (body.wider within)
  | .number is known => .number is (within.counting known)
  | .text known => .text (within.text known)
  | .field of is reached known long lies sort fielded => .field (of.wider within) (is.wider within) reached (within.single known) long (lies.wider within) (sort.wider within) (fielded.wider within)
theorem Fielded.wider (within : world.Within larger) {hypotheses : Hypotheses} {owner : Int} {of : Term} {proof : Prop} {done left : Nat} {type result : Term} : Fielded world hypotheses owner of proof done left type result → Fielded larger hypotheses owner of proof done left type result
  | .here proposition => .here fun is => (proposition is).wider within
  | .later proposition next => .later (fun is loose => (proposition is loose).wider within) (next.wider within)
theorem Proposition.wider (within : world.Within larger) {hypotheses : Hypotheses} {type : Term} : Proposition world hypotheses type → Proposition larger hypotheses type
  | .is typed sort level => .is (typed.wider within) (sort.wider within) level
end

theorem World.with_here {id : Int} {declared : Declared} : (world.with id declared block).declared id = some declared := by simp [World.with]

theorem World.with_apart {id other : Int} {declared : Declared} (apart : other ≠ id) : (world.with id declared block).declared other = world.declared other := by simp [World.with, apart]

theorem World.with_block_apart {id other : Int} {declared : Declared} (apart : other ≠ id) : (world.with id declared block).block other = world.block other := by cases block <;> simp [World.with, apart]

theorem World.with_within {id : Int} {declared : Declared} (free : world.Free id declared) : world.Within (world.with id declared block) where
  declared := by
    intro other names type kind is
    by_cases same : other = id
    · subst same
      have := (free.1 _ is).1
      injection this with a b c
      exact ⟨declared.kind, by rw [with_here, a, b], .inl c⟩
    · exact ⟨kind, by rw [with_apart same, is], .inr rfl⟩
  block := by
    intro other held is
    by_cases same : other = id
    · subst same; rw [free.2] at is; cases is
    · rwa [with_block_apart same]
  shortcut := fun is => is
  counting := fun is => is
  signs := fun is => is
  text := fun is => is
  truths := fun is => is
  made := fun is => is

end Language.Kernel
