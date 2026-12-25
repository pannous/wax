/- What a program means: the forms of wax/kernel/forms.wax as data, as the emitter takes them, and the run of a form. A
   run is given a depth and says when the depth ends it, so it is a total function, and one that `#eval` runs. -/
namespace Language.Forms

/-- A form after typing and erasure. Names are the places of their definitions, as the emitter reads them. -/
inductive Form where
  | number (value : Int)
  | truth (value : Bool)
  | text (value : String)
  | nothing
  | name (key : String)
  | block (statements : List Form)
  | set (key : String) (value : Form)
  | call (function : String) (arguments : List Form)
  | choose (condition yes no : Form)
  | loop (condition body : Form)
  | count (key : String) (limit body : Form)
  | give (value : Form)
  | leave
  | again
  | prim (operation : String) (arguments : List Form)
  /-- A form the export has no case for; a run that meets it is stuck. -/
  | other (word : String)
deriving Repr, Inhabited

structure Function where
  key : String
  parameters : List String
  body : Form
deriving Repr, Inhabited

structure Program where
  functions : List Function
  statements : List Form
deriving Repr, Inhabited

inductive Value where
  | int (value : Int)
  | truth (value : Bool)
  | text (value : String)
  | object (address : Nat)
  | nothing
deriving Repr, DecidableEq, Inhabited

/-- What a run changes: the variables of the function that runs, the program's own, the objects, the output. -/
structure State where
  locals : List (String × Value) := []
  globals : List (String × Value) := []
  objects : List (List Value) := []
  output : List String := []
deriving Repr, Inhabited

/-- How a form ends: with its value; leaving its function, its loop or its loop's round; raising; stopped by the
    machine, as a division by zero is; stuck where wax gives no meaning; or at the end of its depth. -/
inductive Outcome where
  | value (value : Value)
  | given (value : Value)
  | left
  | next
  | raised (value : Value)
  | stopped (why : String)
  | stuck (why : String)
  | deeper
deriving Repr, DecidableEq, Inhabited

def Program.function (program : Program) (key : String) : Option Function := program.functions.find? (·.key == key)

def State.read (state : State) (key : String) : Option Value := state.locals.lookup key <|> state.globals.lookup key

def replaced (key : String) (value : Value) (variables : List (String × Value)) : List (String × Value) :=
  (key, value) :: variables.filter (·.1 != key)

/-- A variable of the program's own is written there, any other is the running function's. -/
def State.write (state : State) (key : String) (value : Value) : State :=
  if (state.globals.lookup key).isSome then { state with globals := replaced key value state.globals }
  else { state with locals := replaced key value state.locals }

/-- What the operations the slice uses compute; an int is any whole number (kernel/primitives.wax INT_ROWS). -/
def operation : String → List Value → Outcome
  | "int.add", [.int a, .int b] => .value (.int (a + b))
  | "int.sub", [.int a, .int b] => .value (.int (a - b))
  | "int.mul", [.int a, .int b] => .value (.int (a * b))
  | "int.div", [.int a, .int b] => if b = 0 then .stopped "a division by zero" else .value (.int (a.tdiv b))
  | "int.rem", [.int a, .int b] => if b = 0 then .stopped "a division by zero" else .value (.int (a.tmod b))
  | "int.lt", [.int a, .int b] => .value (.truth (a < b))
  | "int.le", [.int a, .int b] => .value (.truth (a ≤ b))
  | "int.gt", [.int a, .int b] => .value (.truth (a > b))
  | "int.ge", [.int a, .int b] => .value (.truth (a ≥ b))
  | "i64.eq", [.int a, .int b] => .value (.truth (a = b))
  | "i32.eqz", [.truth a] => .value (.truth (!a))
  | name, _ => .stuck s!"the operation {name} on these values"

/-- Runs forms in turn; the values where each gave one, else how the first that gave none ended. -/
def runAll (run : State → Form → State × Outcome) : State → List Form → State × (List Value ⊕ Outcome)
  | state, [] => (state, .inl [])
  | state, form :: forms =>
    match run state form with
    | (state, .value value) =>
      match runAll run state forms with
      | (state, .inl values) => (state, .inl (value :: values))
      | (state, .inr ending) => (state, .inr ending)
    | (state, ending) => (state, .inr ending)

/-- What a block of these values gives: its last one's. -/
def last (values : List Value) : Value := values.getLastD .nothing

/-- A call's result: the body's value or the value a return in it gives. A loop is left only from inside it. -/
def called : Outcome → Outcome
  | .given value => .value value
  | .left => .stuck "a break outside a loop"
  | .next => .stuck "a continue outside a loop"
  | ending => ending

/-- How a loop goes on after a round of its body: yes for one more round, else how the loop ends. -/
def roundEnds : Outcome → Bool ⊕ Outcome
  | .value _ => .inl true
  | .next => .inl true
  | .left => .inl false
  | ending => .inr ending

/-- A counted loop once its limit is known: while the place lies below it, the place goes up by one and the body runs. -/
def counted (key : String) (limit : Int) (body : Form) : Form :=
  .loop (.prim "int.lt" [.name key, .number limit]) (.block [.set key (.prim "int.add" [.name key, .number 1]), body])

/-- The run of a form, to a depth. -/
def run (program : Program) : Nat → State → Form → State × Outcome
  | 0, state, _ => (state, .deeper)
  | depth + 1, state, form =>
    match form with
    | .number value => (state, .value (.int value))
    | .truth value => (state, .value (.truth value))
    | .text value => (state, .value (.text value))
    | .nothing => (state, .value .nothing)
    | .name key =>
      match state.read key with
      | some value => (state, .value value)
      | none => (state, .stuck s!"{key} is read before it has a value")
    | .block statements =>
      match runAll (run program depth) state statements with
      | (state, .inl values) => (state, .value (last values))
      | (state, .inr ending) => (state, ending)
    | .set key value =>
      match run program depth state value with
      | (state, .value value) => (state.write key value, .value value)
      | ending => ending
    | .call key arguments =>
      match runAll (run program depth) state arguments with
      | (state, .inr ending) => (state, ending)
      | (state, .inl values) =>
        match program.function key with
        | none => (state, .stuck s!"no function {key}")
        | some function =>
          if function.parameters.length = values.length then
            let inside := { state with locals := function.parameters.zip values }
            let (after, ending) := run program depth inside function.body
            ({ after with locals := state.locals }, called ending)
          else (state, .stuck s!"{key} given {values.length} arguments")
    | .choose condition yes no =>
      match run program depth state condition with
      | (state, .value (.truth true)) => run program depth state yes
      | (state, .value (.truth false)) => run program depth state no
      | (state, .value _) => (state, .stuck "a choice by no truth")
      | ending => ending
    | .loop condition body =>
      match run program depth state condition with
      | (state, .value (.truth false)) => (state, .value .nothing)
      | (state, .value (.truth true)) =>
        let (state, ending) := run program depth state body
        match roundEnds ending with
        | .inl true => run program depth state (.loop condition body)
        | .inl false => (state, .value .nothing)
        | .inr ending => (state, ending)
      | (state, .value _) => (state, .stuck "a loop by no truth")
      | ending => ending
    | .count key limit body =>
      match run program depth state limit with
      | (state, .value (.int limit)) => run program depth (state.write key (.int 0)) (counted key limit body)
      | (state, .value _) => (state, .stuck "a count that is no int")
      | ending => ending
    | .give value =>
      match run program depth state value with
      | (state, .value value) => (state, .given value)
      | ending => ending
    | .leave => (state, .left)
    | .again => (state, .next)
    | .prim name arguments =>
      match runAll (run program depth) state arguments with
      | (state, .inl values) => (state, operation name values)
      | (state, .inr ending) => (state, ending)
    | .other word => (state, .stuck s!"the form {word}")

/-! ### More depth changes nothing about a run that ends -/

theorem runAll_deeper (shallow deep : State → Form → State × Outcome)
    (same : ∀ state form, (shallow state form).2 ≠ .deeper → deep state form = shallow state form) (forms : List Form) :
    ∀ state, (runAll shallow state forms).2 ≠ .inr .deeper → runAll deep state forms = runAll shallow state forms := by
  induction forms with
  | nil => intro state _; rfl
  | cons form forms ih =>
    intro state h
    have first : (shallow state form).2 ≠ .deeper := by
      intro e; apply h; unfold runAll
      split <;> simp_all
    unfold runAll; rw [same state form first]
    unfold runAll at h
    split
    · next state' value found =>
      rw [found] at h
      have : (runAll shallow state' forms).2 ≠ .inr .deeper := by
        intro e; apply h; dsimp only; split <;> simp_all
      rw [ih state' this]
    · rfl

/-- One more level of depth gives a run that ended the same end. -/
theorem run_deeper (program : Program) (depth : Nat) : ∀ state form,
    (run program depth state form).2 ≠ .deeper → run program (depth + 1) state form = run program depth state form := by
  induction depth with
  | zero => intro state form h; exact absurd rfl h
  | succ depth ih =>
    have all := fun state forms => runAll_deeper (run program depth) (run program (depth + 1)) ih forms state
    intro state form h
    rw [run.eq_def program (depth + 1 + 1), run.eq_def program (depth + 1)]
    rw [run.eq_def program (depth + 1)] at h
    cases form <;> dsimp only at h ⊢
    case block statements =>
      rw [all]; intro e; apply h; split <;> simp_all
    case prim name arguments =>
      rw [all]; intro e; apply h; split <;> simp_all
    case set key value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case give value =>
      rw [ih]; intro e; apply h; split <;> simp_all
    case choose condition yes no =>
      have c : (run program depth state condition).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h <;> simp_all
    case count key limit body =>
      have c : (run program depth state limit).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h <;> simp_all
    case loop condition body =>
      have c : (run program depth state condition).2 ≠ .deeper := by
        intro e; apply h; split <;> simp_all
      rw [ih _ _ c]
      split at h
      · simp_all
      · next state' found =>
        have b : (run program depth state' body).2 ≠ .deeper := by
          intro e; apply h; simp only [e, roundEnds]
        simp only [ih _ _ b]
        split at h <;> simp_all
      · simp_all
      · simp_all
    case call key arguments =>
      have a : (runAll (run program depth) state arguments).2 ≠ .inr .deeper := by
        intro e; apply h; split <;> simp_all
      rw [all _ _ a]
      split at h
      · simp_all
      · split at h
        · simp_all
        · split at h
          · next fits =>
            simp only [ite_eq_left fits]
            rw [ih _ _ fun e => h (by simp only [e, called])]
          · next unfit => simp only [ite_eq_right unfit]

/-- A run that ended ends so at every greater depth. -/
theorem run_from (program : Program) (depth more : Nat) (state : State) (form : Form)
    (h : (run program depth state form).2 ≠ .deeper) : run program (depth + more) state form = run program depth state form := by
  induction more with
  | zero => rfl
  | succ more ih => rw [← Nat.add_assoc, run_deeper, ih]; rw [ih]; exact h

/-- What a function called with these values does: at some depth its call ends so. -/
def Runs (program : Program) (function : String) (values : List Value) (outcome : Outcome) : Prop :=
  outcome ≠ .deeper ∧ ∃ depth body, program.function function = some body ∧ body.parameters.length = values.length ∧
    called (run program depth { locals := body.parameters.zip values } body.body).2 = outcome

theorem called_deeper {outcome : Outcome} (h : called outcome ≠ .deeper) : outcome ≠ .deeper := by
  intro e; subst e; exact h rfl

/-- A call ends in one way only. -/
theorem runs_once {program : Program} {function : String} {values : List Value} {one other : Outcome}
    (h : Runs program function values one) (g : Runs program function values other) : one = other := by
  obtain ⟨ended, depth, body, known, _, gives⟩ := h
  obtain ⟨ended', depth', body', known', _, gives'⟩ := g
  cases known.symm.trans known'
  have d := run_from program depth depth' _ _ (called_deeper (gives ▸ ended))
  have d' := run_from program depth' depth _ _ (called_deeper (gives' ▸ ended'))
  rw [← gives, ← gives', ← d, ← d', Nat.add_comm]

/-! The evaluator itself, on 10! by its recursion. -/
def factorial : Program := ⟨[⟨"factorial", ["n"], .choose (.prim "int.lt" [.name "n", .number 2]) (.number 1)
  (.prim "int.mul" [.name "n", .call "factorial" [.prim "int.sub" [.name "n", .number 1]]])⟩], []⟩
#guard (run factorial 100 {} (.call "factorial" [.number 10])).2 = .value (.int 3628800)
def summed : Program := ⟨[⟨"summed", ["n"], .block [.set "total" (.number 0),
  .count "i" (.name "n") (.block [.choose (.prim "i64.eq" [.name "i", .number 3]) .again .nothing,
    .set "total" (.prim "int.add" [.name "total", .name "i"])]), .name "total"]⟩], []⟩
#guard (run summed 100 {} (.call "summed" [.number 10])).2 = .value (.int 52)

end Language.Forms
