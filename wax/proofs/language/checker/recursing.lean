/- The kernel's rules for the recursors of a block: what type each has, and what it computes to at each case. No code is meant here; that the
   kernel makes just these is another theorem's. One table holds the type of every variable used. -/
import blocks
import enclosing
import heading
namespace Language.Kernel

/-- The variables of these binders. -/
def variables_of (binders : List (Int × Term)) : List Term := binders.map (.free ·.1)
/-- The hypothesis for a field that holds a type of the block, perhaps as a function's result: the binders of that function, the place of the type in the block, its indices there, the field's variable, and the hypothesis with its type. -/
structure Induction where
  binders : List (Int × Term)
  of : Nat
  indices : List Term
  field : Int
  hypothesis : Int × Term
/-- What a recursor asks for at a case: the case's fields, the indices of the type it makes, the hypotheses, and the premise with its type. -/
structure Minor where
  fields : List (Int × Term)
  indices : List Term
  inductions : List Induction
  premise : Int × Term
/-- A type the block has for a container, or a case of it: the container as a function of the block's parameters, and which case. -/
structure Container where
  is : Term
  place : Option Nat
/-- What the recursors of a block share: the level of their motives, what stands for each type of the block made plain and for each of its cases, what stands for a container, and the binders. -/
structure Making where
  level : Level
  types : List Term
  cases : List (List Term)
  containers : List (Int × Container)
  parameters : List (Int × Term)
  motives : List (Int × Term)
  minors : List (List Minor)

variable (m : Making)
/-- A header or a case's type at the block's parameters. -/
def Making.within (term : Term) : Term := (term.under m.parameters.length).placed (variables_of m.parameters) 0
/-- A type of the block at the block's parameters and these indices. -/
def Making.type (place : Nat) (indices : List Term) : Term := (m.types.getD place (.bound 0)).applied (variables_of m.parameters ++ indices)
/-- What is to be shown of a value of that type. -/
def Making.motive (place : Nat) (indices : List Term) (value : Term) : Term := ((variables_of m.motives).getD place (.bound 0)).applied (indices ++ [value])
/-- The binders every recursor of the block has first. -/
def Making.shared : List (Int × Term) := m.parameters ++ m.motives ++ m.minors.flatten.map (·.premise)

/-- A type gone into as far as it computes to a function's type. -/
inductive Uncovers (world : World) (hypotheses : Hypotheses) : Term → List (Int × Term) → Term → Prop
  | rest : Becomes world hypotheses term rest → Uncovers world hypotheses term [] rest
  | binder : Becomes world hypotheses term (.pi domain body) → hypotheses key = some domain → Fresh hypotheses key domain [body] → Uncovers world hypotheses (body.read key) inner rest → Uncovers world hypotheses term ((key, domain) :: inner) rest

/-- The indices of the type at this place and a value of it, each a variable of its own. -/
structure Making.Major (hypotheses : Hypotheses) (block : WrittenBlock) (frame : Frame) (place : Nat) (indices : List (Int × Term)) (major : Int × Term) : Prop where
  opens : ∃ type rest, block.types[place]? = some type ∧ Opens hypotheses (m.within type.type) indices rest
  long : frame.indices[place]? = some indices.length
  known : hypotheses major.1 = some major.2
  is : major.2 = m.type place (variables_of indices)
  apart : ((m.shared ++ indices ++ [major]).map (·.1)).Nodup
/-- The hypothesis for a field: for all its function takes, what is to be shown of what it gives. What the field's type is given before its indices are the block's parameters: that is the rule of the block for such a field, and the recursor's own type, which the kernel checks, holds of nothing else. -/
structure Making.Inducts (world : World) (hypotheses : Hypotheses) (fields : List (Int × Term)) (one : Induction) : Prop where
  field : ∃ type rest, (one.field, type) ∈ fields ∧ Uncovers world hypotheses type one.binders rest ∧ one.of < m.types.length ∧
    ∃ given, rest = (m.types.getD one.of (.bound 0)).applied given ∧ one.indices = given.drop m.parameters.length
  known : hypotheses one.hypothesis.1 = some one.hypothesis.2
  is : one.hypothesis.2 = Term.over false one.binders (m.motive one.of one.indices ((Term.free one.field).applied (variables_of one.binders)))
  apart : (one.binders.map (·.1)).Nodup
/-- What a recursor asks for at a case of the type at this place: for all its fields and the hypotheses of those that hold a type of the block, what is to be shown of the case. That a case ends in this type at the block's parameters is the block's own rule for it. -/
structure Making.Asks (world : World) (hypotheses : Hypotheses) (place : Nat) (type : Term) (case : Term) (found : CaseFound) (minor : Minor) : Prop where
  opens : ∃ rest, Opens hypotheses (m.within type) minor.fields rest ∧ minor.indices = rest.arguments.drop m.parameters.length
  long : minor.fields.length = found.fields
  inductions : minor.inductions.length = found.recursive.length ∧ ∀ (at_ : Nat) one field, minor.inductions[at_]? = some one → found.recursive[at_]? = some field →
    0 < field ∧ (∃ type, minor.fields[field - 1]? = some (one.field, type)) ∧ m.Inducts world hypotheses minor.fields one
  known : hypotheses minor.premise.1 = some minor.premise.2
  is : minor.premise.2 = Term.over false (minor.fields ++ minor.inductions.map (·.hypothesis)) (m.motive place minor.indices (case.applied (variables_of m.parameters ++ variables_of minor.fields)))
  apart : ((m.shared ++ minor.fields ++ minor.inductions.map (·.hypothesis)).map (·.1)).Nodup
/-- What the recursors of a block may share. -/
structure Making.Right (world : World) (hypotheses : Hypotheses) (block : WrittenBlock) (frame : Frame) (found : List (List CaseFound)) : Prop where
  parameters : ∃ first rest, block.types[0]? = some first ∧ Opens hypotheses first.type m.parameters rest ∧ m.parameters.length = block.parameters
  motives : m.motives.length = block.types.length ∧ ∀ (place : Nat) motive, m.motives[place]? = some motive → hypotheses motive.1 = some motive.2 ∧
    ∃ indices major, m.Major hypotheses block frame place indices major ∧ motive.2 = Term.over false (indices ++ [major]) (.sort m.level)
  minors : m.minors.length = block.types.length ∧ ∀ (place : Nat) type minors, block.types[place]? = some type → m.minors[place]? = some minors → minors.length = type.cases.length ∧
    ∀ (at_ : Nat) case facts standing minor, type.cases[at_]? = some case → (found.getD place [])[at_]? = some facts → (m.cases.getD place [])[at_]? = some standing → minors[at_]? = some minor → m.Asks world hypotheses place case standing facts minor
  apart : (m.shared.map (·.1)).Nodup

/-! ### Containers turned back -/

/-- The case at this place of a type declared before, at that type's levels. -/
def Term.case_of (world : World) (place : Nat) : Term → Option Term
  | .constant id levels => do let block ← world.block id; let family ← block.families.find? (·.id = id); let case ← family.cases[place]?; some (.constant case.id levels)
  | _ => none
/-- What stands for a container, or for a case of it, given these: the container at the block's parameters, given the rest. -/
def Container.Gives (container : Container) (world : World) (parameters : Nat) (given : List Term) (made : Term) : Prop :=
  ∃ leading, (match container.place with | none => leading = (container.is.given_all (given.take parameters)).head | some place => (container.is.given_all (given.take parameters)).head.case_of world place = some leading) ∧
    made = leading.applied ((container.is.given_all (given.take parameters)).arguments ++ given.drop parameters)
/-- The variables that stand for the block's containers and their cases. -/
def Making.scope : List Int := m.containers.map (·.1)
/-- A term with every type the block has for a container turned back into it. A binder is gone into with a variable of its own, of its type as it becomes. -/
inductive Making.Turns (world : World) (hypotheses : Hypotheses) : Term → Term → Prop
  | same (term : Term) : (∀ key ∈ term.frees, key ∉ m.scope) → Making.Turns world hypotheses term term
  | container {key : Int} {container : Container} {given turned : List Term} {made : Term} (among : (key, container) ∈ m.containers) (long : turned.length = given.length) :
      (∀ (place : Nat) one other, given[place]? = some one → turned[place]? = some other → Making.Turns world hypotheses one other) → container.Gives world m.parameters.length turned made → Making.Turns world hypotheses ((Term.free key).applied given) made
  | apply {a b a' b' : Term} : (∀ key, a.head = .free key → key ∉ m.scope) → Making.Turns world hypotheses a a' → Making.Turns world hypotheses b b' → Making.Turns world hypotheses (.apply a b) (.apply a' b')
  | projection {of of' : Term} (owner field : Int) : Making.Turns world hypotheses of of' → Making.Turns world hypotheses (.projection owner field of) (.projection owner field of')
  | lambda {domain domain' body made : Term} (key : Int) : Making.Turns world hypotheses domain domain' → Making.Turns world hypotheses (body.read key) made → hypotheses key = some domain' → key ∉ body.frees → key ∉ m.scope → Making.Turns world hypotheses (.lambda domain body) (.lambda domain' (made.enclosed key false 0))
  | pi {domain domain' body made : Term} (key : Int) : Making.Turns world hypotheses domain domain' → Making.Turns world hypotheses (body.read key) made → hypotheses key = some domain' → key ∉ body.frees → key ∉ m.scope → Making.Turns world hypotheses (.pi domain body) (.pi domain' (made.enclosed key false 0))
  | letIn {type type' value value' body made : Term} (key : Int) : Making.Turns world hypotheses type type' → Making.Turns world hypotheses value value' → Making.Turns world hypotheses (body.read key) made → hypotheses key = some type' → key ∉ body.frees → key ∉ m.scope →
      Making.Turns world hypotheses (.letIn type value body) (.letIn type' value' (made.enclosed key false 0))
theorem Making.Turns.later {m : Making} {world : World} {before after : Hypotheses} {term made : Term} (h : m.Turns world before term made) (more : Later before after) : m.Turns world after term made := by
  induction h with
  | same term no => exact .same term no
  | container among long _ gives ih => exact .container among long ih gives
  | apply no _ _ ih jh => exact .apply no ih jh
  | projection owner field _ ih => exact .projection owner field ih
  | lambda key _ _ known apart no ih jh => exact .lambda key ih jh (more known) apart no
  | pi key _ _ known apart no ih jh => exact .pi key ih jh (more known) apart no
  | letIn key _ _ _ known apart no ih jh kh => exact .letIn key ih jh kh (more known) apart no

/-! ### A recursor -/

/-- The recursor of the type at this place as a constant: its id among these, at its own level parameters. -/
def recursor_constant (ids : List Int) (names : List String) (place : Nat) : Term := .constant (ids.getD place 0) (names.map .parameter)
/-- The hypothesis a rule gives for a field: for all its function takes, the recursor at what it gives. -/
def Making.built (ids : List Int) (names : List String) (one : Induction) : Term :=
  Term.over true one.binders ((recursor_constant ids names one.of).applied (variables_of m.shared ++ one.indices ++ [(Term.free one.field).applied (variables_of one.binders)]))
/-- What the recursor computes to at a case: the case's premise at the fields and their hypotheses. -/
def Making.rule (ids : List Int) (names : List String) (minor : Minor) : Term :=
  Term.over true (m.shared ++ minor.fields) ((Term.free minor.premise.1).applied (variables_of minor.fields ++ minor.inductions.map (m.built ids names)))
/-- A recursor as the rules license it: for the parameters, whatever is to be shown, the premises, the indices and a value of the type, what is to be shown of that value; and at each case, its rule. -/
structure Making.Licenses (world : World) (hypotheses : Hypotheses) (block : WrittenBlock) (frame : Frame) (taken : Taken) (ids : List Int) (names : List String) (place : Nat) (type : Term) (facts : Recursor) : Prop where
  type : ∃ indices major, m.Major hypotheses block frame place indices major ∧
    m.Turns world hypotheses (Term.over false (m.shared ++ indices ++ [major]) (m.motive place (variables_of indices) (.free major.1))) type ∧ ∃ made levels, m.Turns world hypotheses major.2 made ∧ made.head = .constant facts.of levels
  shared : facts.shared = m.shared.length
  indices : frame.indices[place]? = some facts.indices
  k : facts.k = taken.k
  cases : ∃ minors standing, m.minors[place]? = some minors ∧ m.cases[place]? = some standing ∧ facts.fields = minors.map (·.fields.length) ∧ facts.rules.length = minors.length ∧
    (∀ (at_ : Nat) rule minor, facts.rules[at_]? = some rule → minors[at_]? = some minor → m.Turns world hypotheses (m.rule ids names minor) rule) ∧
    facts.cases.length = standing.length ∧ ∀ (at_ : Nat) id case minor, facts.cases[at_]? = some id → standing[at_]? = some case → minors[at_]? = some minor → ∃ made levels, m.Turns world hypotheses (case.applied (variables_of m.parameters ++ variables_of minor.fields)) made ∧ made.head = .constant id levels
end Language.Kernel
