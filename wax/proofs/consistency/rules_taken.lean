/- Taken by take_rules.py from probes/language/blocks_after/knot at ee995ce8fb0407e0cf77608e3705e1022ca7a1d1. Not to be edited. -/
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

def Term.applied (function : Term) (given : List Term) : Term := given.foldl .apply function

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

def Level.value (given : String → Nat) : Level → Nat
  | .zero => 0
  | .successor of => of.value given + 1
  | .max left right => Nat.max (left.value given) (right.value given)
  | .imax left right => if right.value given = 0 then 0 else Nat.max (left.value given) (right.value given)
  | .parameter name => given name
/-- Two levels worth the same, whatever their parameters are. -/
def Level.Same (one other : Level) : Prop := ∀ given, one.value given = other.value given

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
  /-- how many ids are given so far, those taken back included -/
  given : Nat
def World.single (world : World) (id : Int) : Option Single := (world.block id).bind (·.single id)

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
/-- These hypotheses, and this variable's type. -/
def Hypotheses.with (hypotheses : Hypotheses) (id : Int) (type : Term) : Hypotheses := fun other => if other = id then some type else hypotheses other
/-- The variables a term names, those their types name, and so on. -/
inductive Reached (hypotheses : Hypotheses) (term : Term) : Int → Prop
  | named {id : Int} : id ∈ term.frees → Reached hypotheses term id
  | typed {id other : Int} {type : Term} : Reached hypotheses term other → hypotheses other = some type → id ∈ type.frees → Reached hypotheses term id
/-- It names no variable the other does not reach. -/
def Term.Within (one : Term) (hypotheses : Hypotheses) (other : Term) : Prop := ∀ id ∈ one.frees, Reached hypotheses other id
/-- A variable of this type that a binder's body may be read with: neither its own type, nor these terms, nor the type of a variable in them names it, and each of those has one. -/
structure Fresh (hypotheses : Hypotheses) (id : Int) (type : Term) (terms : List Term) : Prop where
  own : id ∉ type.frees
  unnamed : ∀ term ∈ terms, id ∉ term.frees
  untyped : ∀ term ∈ terms, ∀ other ∈ term.frees, ∃ held, hypotheses other = some held ∧ id ∉ held.frees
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
  /-- a value that is no proof is its case at the parameters of its type, given its own fields; that these are all the parameters its type takes follows, since it lies in a sort -/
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
  | apply : Typed world hypotheses function type → Becomes world hypotheses type (.pi domain body) → (Term.pi domain body).Within hypotheses type → Typed world hypotheses argument given → Equal world hypotheses given domain →
      Typed world hypotheses (.apply function argument) (body.placed [argument] 0)
  | lambda : Typed world hypotheses domain sort → Becomes world hypotheses sort (.sort level) → Fresh hypotheses key domain [body] → Typed world (hypotheses.with key domain) (body.read key) type →
      Typed world hypotheses (.lambda domain body) (.pi domain (type.enclosed key false 0))
  | pi : Typed world hypotheses domain sort → Becomes world hypotheses sort (.sort level) → Fresh hypotheses key domain [body] → Typed world (hypotheses.with key domain) (body.read key) sort' →
      Becomes world (hypotheses.with key domain) sort' (.sort level') → level''.Same (.imax level level') → Typed world hypotheses (.pi domain body) (.sort level'')
  | letIn : Typed world hypotheses type sort → Becomes world hypotheses sort (.sort level) → Typed world hypotheses value given → Equal world hypotheses given type →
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

def World.empty : World := ⟨fun _ => none, fun _ => none, fun _ _ => False, none, none, none, none, none, 0⟩

def Hypotheses.none : Hypotheses := fun _ => Option.none

def falsehood : Term := .pi (.sort .zero) (.bound 0)

end Language.Kernel
