p='recursing.lean'; t=open(p).read()
def r(a,b,n=1):
    global t
    assert t.count(a)==n,(a,t.count(a)); t=t.replace(a,b)
i=t.index("/-- What stands for a container, or for a case of it, given these"); j=t.index("/-! ### A recursor -/")
t=t[:i]+'''/-- What stands for a container, or for a case of it, given these: the container at the block's parameters, given the rest. -/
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

'''+t[j:]
r("type = m.back world (Term.over false (m.shared ++ indices ++ [major]) (m.motive place (variables_of indices) (.free major.1))) [] ∧ ∃ levels, (m.back world major.2 []).head = .constant facts.of levels",
  "m.Turns world hypotheses (Term.over false (m.shared ++ indices ++ [major]) (m.motive place (variables_of indices) (.free major.1))) type ∧ ∃ made levels, m.Turns world hypotheses major.2 made ∧ made.head = .constant facts.of levels")
r("facts.rules = minors.map (fun minor => m.back world (m.rule ids names minor) []) ∧","facts.rules.length = minors.length ∧\n    (∀ (at_ : Nat) rule minor, facts.rules[at_]? = some rule → minors[at_]? = some minor → m.Turns world hypotheses (m.rule ids names minor) rule) ∧")
r("∃ levels, (m.back world (case.applied (variables_of m.parameters)) []).head = .constant id levels","∃ made levels, m.Turns world hypotheses (case.applied (variables_of m.parameters)) made ∧ made.head = .constant id levels")
open(p,'w').write(t)
