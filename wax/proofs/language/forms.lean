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
  | "raise_text", [.text a] => .raised (.text a)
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

/-! ### Runs without their depth: what a form ends in, form by form -/

/-- The form run in this state ends so, leaving that state. -/
def Ends (program : Program) (state : State) (form : Form) (after : State) (outcome : Outcome) : Prop :=
  outcome ≠ .deeper ∧ ∃ depth, run program depth state form = (after, outcome)

/-- The forms run in turn give these values. -/
def Give (program : Program) (state : State) (forms : List Form) (after : State) (values : List Value) : Prop :=
  ∃ depth, runAll (run program depth) state forms = (after, .inl values)

variable {program : Program} {state after last' : State} {form : Form} {outcome : Outcome}

theorem ends_from {depth : Nat} (h : run program depth state form = (after, outcome)) (ended : outcome ≠ .deeper) (more : Nat) :
    run program (depth + more) state form = (after, outcome) := by
  rw [run_from _ _ _ _ _ (by rw [h]; exact ended), h]

theorem give_from {depth : Nat} {forms : List Form} {values : List Value}
    (h : runAll (run program depth) state forms = (after, .inl values)) (more : Nat) :
    runAll (run program (depth + more)) state forms = (after, .inl values) := by
  rw [runAll_deeper (run program depth) (run program (depth + more)) (fun s f d => run_from program depth more s f d) forms state
    (by rw [h]; exact Sum.inl_ne_inr), h]

theorem Give.nil : Give program state [] state [] := ⟨0, rfl⟩

theorem Give.cons {forms : List Form} {value : Value} {values : List Value} (first : Ends program state form after (.value value))
    (rest : Give program after forms last' values) : Give program state (form :: forms) last' (value :: values) := by
  obtain ⟨ended, a, first⟩ := first; obtain ⟨b, rest⟩ := rest
  refine ⟨a + b, ?_⟩
  unfold runAll
  rw [ends_from first ended b, Nat.add_comm a b]
  simp only [give_from rest a]

theorem Ends.number {value : Int} : Ends program state (.number value) state (.value (.int value)) := ⟨by simp, 1, rfl⟩
theorem Ends.truth {value : Bool} : Ends program state (.truth value) state (.value (.truth value)) := ⟨by simp, 1, rfl⟩
theorem Ends.text {value : String} : Ends program state (.text value) state (.value (.text value)) := ⟨by simp, 1, rfl⟩
theorem Ends.nothing : Ends program state .nothing state (.value .nothing) := ⟨by simp, 1, rfl⟩

theorem Ends.name {key : String} {value : Value} (h : state.read key = some value) : Ends program state (.name key) state (.value value) :=
  ⟨by simp, 1, by simp only [run, h]⟩

theorem Ends.block {forms : List Form} {values : List Value} (h : Give program state forms after values) :
    Ends program state (.block forms) after (.value (last values)) := by
  obtain ⟨d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩

theorem Ends.prim {name : String} {forms : List Form} {values : List Value} (h : Give program state forms after values)
    (gives : operation name values = outcome) (ended : outcome ≠ .deeper) : Ends program state (.prim name forms) after outcome := by
  obtain ⟨d, h⟩ := h; exact ⟨ended, d + 1, by simp only [run, h, gives]⟩

theorem Ends.set {key : String} {value : Value} (h : Ends program state form after (.value value)) :
    Ends program state (.set key form) (after.write key value) (.value value) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩

theorem Ends.choose {condition yes no : Form} {truth : Bool} (h : Ends program state condition after (.value (.truth truth)))
    (chosen : Ends program after (if truth then yes else no) last' outcome) : Ends program state (.choose condition yes no) last' outcome := by
  obtain ⟨c, a, h⟩ := h; obtain ⟨ended, b, chosen⟩ := chosen
  refine ⟨ended, a + b + 1, ?_⟩
  simp only [run, ends_from h c b]
  have := ends_from chosen ended a
  rw [Nat.add_comm b a] at this
  cases truth <;> exact this

/-- A call of a function the program defines: its arguments in turn, then its body on them alone. -/
theorem Ends.call {key : String} {forms : List Form} {values : List Value} {body : Function} (given : Give program state forms after values)
    (known : program.function key = some body) (fits : body.parameters.length = values.length)
    (h : Ends program { after with locals := body.parameters.zip values } body.body last' outcome) (ended : called outcome ≠ .deeper) :
    Ends program state (.call key forms) { last' with locals := after.locals } (called outcome) := by
  obtain ⟨a, given⟩ := given; obtain ⟨e, b, h⟩ := h
  refine ⟨ended, a + b + 1, ?_⟩
  have := ends_from h e a
  rw [Nat.add_comm b a] at this
  simp only [run, give_from given b, known, fits, ite_true, this]

/-- What a call of a function does, from what its body does on the arguments alone. -/
theorem runs_of_ends {key : String} {values : List Value} {body : Function} (known : program.function key = some body)
    (fits : body.parameters.length = values.length)
    (h : Ends program { locals := body.parameters.zip values } body.body after outcome) (ended : called outcome ≠ .deeper) :
    Runs program key values (called outcome) := by
  obtain ⟨_, d, h⟩ := h
  exact ⟨ended, d, body, known, fits, by rw [h]⟩

/-! ### Runs that leave: forms run in turn until one ends without a value -/

/-- The forms run in turn until one of them ends so, without a value. -/
def Stops (program : Program) (state : State) (forms : List Form) (after : State) (ending : Outcome) : Prop :=
  ending ≠ .deeper ∧ ∃ depth, runAll (run program depth) state forms = (after, .inr ending)

theorem stops_from {depth : Nat} {forms : List Form} (h : runAll (run program depth) state forms = (after, .inr outcome)) (ended : outcome ≠ .deeper) (more : Nat) :
    runAll (run program (depth + more)) state forms = (after, .inr outcome) := by
  rw [runAll_deeper (run program depth) (run program (depth + more)) (fun s f d => run_from program depth more s f d) forms state
    (by rw [h]; simpa using ended), h]

theorem runAll_no_value {run : State → Form → State × Outcome} {value : Value} : ∀ {forms : List Form} {state : State}, runAll run state forms ≠ (after, .inr (.value value)) := by
  intro forms
  induction forms with
  | nil => intro _ h; simp [runAll] at h
  | cons form forms ih =>
    intro _ h
    unfold runAll at h
    split at h
    · split at h
      · cases h
      · next rest => cases h; exact ih rest
    · next no_value run => cases h; exact no_value _ rfl

theorem Stops.no_value {forms : List Form} {value : Value} : ¬ Stops program state forms after (.value value) := fun ⟨_, _, h⟩ => runAll_no_value h

theorem Ends.stops (h : Ends program state form after outcome) (none : ∀ value, outcome ≠ .value value) : Stops program state [form] after outcome := by
  obtain ⟨ended, d, h⟩ := h
  refine ⟨ended, d, ?_⟩
  unfold runAll; rw [h]
  cases outcome with
  | value v => exact absurd rfl (none v)
  | _ => rfl
theorem Stops.ends (h : Stops program state [form] after outcome) : Ends program state form after outcome := by
  obtain ⟨ended, d, h⟩ := h
  refine ⟨ended, d, ?_⟩
  unfold runAll at h
  split at h
  · simp [runAll] at h
  · next found => simp only [Prod.mk.injEq, Sum.inr.injEq] at h; rw [found, h.1, h.2]
theorem Give.ends {value : Value} (h : Give program state [form] after [value]) : Ends program state form after (.value value) := by
  obtain ⟨d, h⟩ := h
  refine ⟨by simp, d, ?_⟩
  unfold runAll at h
  split at h
  · next run => simp only [runAll, Prod.mk.injEq, Sum.inl.injEq, List.cons.injEq, and_true] at h; rw [run, h.1, h.2]
  · cases h

theorem Stops.here {forms : List Form} (h : Stops program state [form] after outcome) : Stops program state (form :: forms) after outcome := by
  obtain ⟨ended, d, run⟩ := h.ends
  refine ⟨ended, d, ?_⟩
  unfold runAll; rw [run]
  cases outcome with
  | value v => exact absurd h Stops.no_value
  | _ => rfl
theorem Stops.later {forms : List Form} {value : Value} {between : State} (first : Give program state [form] between [value]) (h : Stops program between forms after outcome) :
    Stops program state (form :: forms) after outcome := by
  obtain ⟨_, a, first⟩ := first.ends; obtain ⟨ended, b, h⟩ := h
  refine ⟨ended, a + b, ?_⟩
  unfold runAll
  have h := stops_from h ended a
  rw [Nat.add_comm b a] at h
  rw [ends_from first (by simp) b]; simp only [h]

/-- A form that runs forms in turn first ends as they do, where one of them ends without a value. -/
theorem Stops.inside {forms : List Form} (outer : Form) (step : ∀ depth, runAll (run program depth) state forms = (after, .inr outcome) → run program (depth + 1) state outer = (after, outcome))
    (h : Stops program state forms after outcome) : Stops program state [outer] after outcome :=
  let ⟨ended, d, run⟩ := h
  Ends.stops ⟨ended, d + 1, step d run⟩ fun _ same => Stops.no_value (same ▸ h)
theorem Stops.block {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.block forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.prim {name : String} {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.prim name forms] after outcome := h.inside _ fun _ h => by simp only [run, h]
theorem Stops.call {key : String} {forms : List Form} (h : Stops program state forms after outcome) : Stops program state [.call key forms] after outcome := h.inside _ fun _ h => by simp only [run, h]

/-- A form that runs one form first ends as it does, where that ends without a value. -/
theorem Stops.under (outer : Form) (step : ∀ depth, (∀ value, outcome ≠ .value value) → run program depth state form = (after, outcome) → run program (depth + 1) state outer = (after, outcome))
    (h : Stops program state [form] after outcome) : Stops program state [outer] after outcome :=
  let ⟨ended, d, run⟩ := h.ends
  have none := fun value same => Stops.no_value (value := value) (same ▸ h)
  Ends.stops ⟨ended, d + 1, step d none run⟩ none
macro "first_ends" : tactic => `(tactic| (intro depth none h; unfold run; simp only [h]; split <;> simp_all))
theorem Stops.set {key : String} (h : Stops program state [form] after outcome) : Stops program state [.set key form] after outcome := h.under _ (by first_ends)
theorem Stops.give (h : Stops program state [form] after outcome) : Stops program state [.give form] after outcome := h.under _ (by first_ends)
theorem Stops.choose {yes no : Form} (h : Stops program state [form] after outcome) : Stops program state [.choose form yes no] after outcome := h.under _ (by first_ends)
theorem Stops.loop {body : Form} (h : Stops program state [form] after outcome) : Stops program state [.loop form body] after outcome := h.under _ (by first_ends)

theorem Ends.give {value : Value} (h : Ends program state form after (.value value)) : Ends program state (.give form) after (.given value) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩
theorem Ends.leave : Ends program state .leave state .left := ⟨by simp, 1, rfl⟩
theorem Ends.again : Ends program state .again state .next := ⟨by simp, 1, rfl⟩

variable {condition body : Form} {between mid : State}

theorem Ends.loop_done (h : Ends program state condition after (.value (.truth false))) : Ends program state (.loop condition body) after (.value .nothing) := by
  obtain ⟨_, d, h⟩ := h; exact ⟨by simp, d + 1, by simp only [run, h]⟩
/-- How a round of the body ends the loop, or what the loop does after it. -/
theorem Ends.loop_round {ending outcome : Outcome} (asked : Ends program state condition between (.value (.truth true))) (round : Ends program between body mid ending)
    (goes : match roundEnds ending with
      | .inl true => Ends program mid (.loop condition body) after outcome
      | .inl false => after = mid ∧ outcome = .value .nothing
      | .inr ending => after = mid ∧ outcome = ending) : Ends program state (.loop condition body) after outcome := by
  obtain ⟨_, a, asked⟩ := asked; obtain ⟨ended, b, round⟩ := round
  split at goes
  · next again =>
    obtain ⟨ended', c, goes⟩ := goes
    refine ⟨ended', a + b + c + 1, ?_⟩
    have asked := ends_from asked (by simp) (b + c)
    have round := ends_from round ended (a + c)
    have goes := ends_from goes ended' (a + b)
    rw [show a + (b + c) = a + b + c by omega] at asked
    rw [show b + (a + c) = a + b + c by omega] at round
    rw [show c + (a + b) = a + b + c by omega] at goes
    simp only [run, asked, round, again, goes]
  · next out =>
    obtain ⟨rfl, rfl⟩ := goes
    refine ⟨by simp, a + b + 1, ?_⟩
    have asked := ends_from asked (by simp) b
    have round := ends_from round ended a
    rw [Nat.add_comm b a] at round
    simp only [run, asked, round, out]
  · next out =>
    obtain ⟨rfl, rfl⟩ := goes
    refine ⟨by intro no; subst no; cases ending <;> simp_all [roundEnds], a + b + 1, ?_⟩
    have asked := ends_from asked (by simp) b
    have round := ends_from round ended a
    rw [Nat.add_comm b a] at round
    simp only [run, asked, round, out]

/-- What a call can end in that says something of the program: a value, a raise, a stop. -/
inductive Comes : Outcome → Prop where
  | value {value : Value} : Comes (.value value)
  | raised {value : Value} : Comes (.raised value)
  | stopped {why : String} : Comes (.stopped why)
theorem Comes.ends {out : Outcome} (h : Comes out) : out ≠ .deeper := by cases h <;> simp
theorem Comes.called {out : Outcome} (h : Comes out) : called out = out := by cases h <;> rfl
/-- A function's body that ends so without a value of its own ends any loop around it too. -/
theorem round_ends {ending out : Outcome} (is : Language.Forms.called ending = out) (comes : Comes out) (none : ∀ value, ending ≠ .value value) : roundEnds ending = .inr ending := by
  cases ending <;> first | rfl | exact absurd rfl (none _) | (simp only [Language.Forms.called] at is; subst is; cases comes)

theorem lookup_there {α : Type} {key : String} {entries : List (String × α)} {entry : α} (h : entries.lookup key = some entry) : (key, entry) ∈ entries := by
  induction entries with
  | nil => simp at h
  | cons first entries ih =>
    obtain ⟨name, e⟩ := first
    rw [List.lookup_cons] at h
    split at h
    · next same => simp_all
    · exact List.mem_cons_of_mem _ (ih h)
/-- A function's parameters read back in turn give its arguments. -/
theorem names_give {program : Program} {parameters : List String} : ∀ {values : List Value} {state : State}, parameters.Nodup → parameters.length = values.length →
    (∀ key value, (parameters.zip values).lookup key = some value → state.locals.lookup key = some value) → Give program state (parameters.map .name) state values := by
  induction parameters with
  | nil => intro values _ _ size _; cases values <;> simp at size; exact .nil
  | cons first parameters ih =>
    intro values state apart size there
    cases values with
    | nil => simp at size
    | cons value values =>
      obtain ⟨other, apart⟩ := List.nodup_cons.mp apart
      refine .cons (.name ?_) (ih apart (by simpa using size) fun key value found => there key value ?_)
      · simp [State.read, there first value (by simp)]
      · rw [List.zip_cons_cons, List.lookup_cons]
        have : (key == first) = false := by
          simp only [beq_eq_false_iff_ne]
          intro same; subst same
          have := List.of_mem_zip (lookup_there found); exact other this.1
        rw [this]; exact found

/-- A form ends in one way only. -/
theorem Ends.same {state after after' : State} {form : Form} {one other : Outcome} (h : Ends program state form after one) (g : Ends program state form after' other) : after = after' ∧ one = other := by
  obtain ⟨some, a, h⟩ := h; obtain ⟨some', b, g⟩ := g
  have h := ends_from h some b
  rw [Nat.add_comm, ends_from g some' a] at h
  cases h; exact ⟨rfl, rfl⟩

/-! The evaluator itself, on 10! by its recursion. -/
def factorial : Program := ⟨[⟨"factorial", ["n"], .choose (.prim "int.lt" [.name "n", .number 2]) (.number 1)
  (.prim "int.mul" [.name "n", .call "factorial" [.prim "int.sub" [.name "n", .number 1]]])⟩], []⟩
#guard (run factorial 100 {} (.call "factorial" [.number 10])).2 = .value (.int 3628800)
def summed : Program := ⟨[⟨"summed", ["n"], .block [.set "total" (.number 0),
  .count "i" (.name "n") (.block [.choose (.prim "i64.eq" [.name "i", .number 3]) .again .nothing,
    .set "total" (.prim "int.add" [.name "total", .name "i"])]), .name "total"]⟩], []⟩
#guard (run summed 100 {} (.call "summed" [.number 10])).2 = .value (.int 52)

end Language.Forms
