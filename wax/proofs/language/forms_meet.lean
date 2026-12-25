/- What a form does, computed from the form alone: `does program form state post` is what must hold for the form run in
   this state to end so that `post` holds of its ending and of the state it leaves. Lean computes it form by form, so a
   proof about a function's code is one about calls and loops only. -/
import forms
namespace Language.Forms

abbrev Post := Outcome → State → Prop

/-- Goes on with what is there. -/
def There {α : Type} (found : Option α) (next : α → Prop) : Prop := match found with
  | some value => next value
  | none => False
/-- Each way of a choice under the truth that takes it. -/
def Chooses (yes no : Prop) : Value → Prop
  | .truth truth => (truth = true → yes) ∧ (truth = false → no)
  | _ => False
/-- Goes on with a value, and with any other ending leaves as it does. -/
def Post.onValue (next : Value → State → Prop) (post : Post) : Post := fun outcome state => match outcome with
  | .value value => next value state
  | ending => post ending state

theorem There.is {α : Type} {found : Option α} {next : α → Prop} (h : There found next) : ∃ value, found = some value ∧ next value := by
  unfold There at h; split at h
  · exact ⟨_, rfl, h⟩
  · exact h.elim
/-- The form ends, and `post` holds of how. -/
def Meets (program : Program) (form : Form) (state : State) (post : Post) : Prop := ∃ after outcome, Ends program state form after outcome ∧ post outcome after

/-- A call of this function with these values ends, and `post` holds of how; it changes no variable of the function that calls. -/
def Calls (program : Program) (key : String) (values : List Value) (state : State) (post : Post) (held : List (String × Value) := []) : Prop :=
  ∃ function after outcome, program.function key = some function ∧ function.parameters.length = values.length ∧
    Ends program { state with locals := held ++ function.parameters.zip values } function.body after outcome ∧ called outcome ≠ .deeper ∧
    post (called outcome) { after with locals := state.locals }

mutual
def does (program : Program) : Form → State → Post → Prop
  | .number value, state, post => post (.value (.int value)) state
  | .truth value, state, post => post (.value (.truth value)) state
  | .text value, state, post => post (.value (.text value)) state
  | .nothing, state, post => post (.value .nothing) state
  | .name key, state, post => There (state.read key) fun value => post (.value value) state
  | .shared key, state, post => There (state.globals.lookup key) fun value => post (.value value) state
  | .function key captured, state, post => There (captured.mapM state.read) fun values => post (.value (.function key (captured.zip values))) state
  | .block statements, state, post => doesAll program statements state (fun values state => post (.value (last values)) state) post
  | .set key value, state, post => does program value state (.onValue (fun value state => post (.value value) (state.write key value)) post)
  | .share key value, state, post => does program value state (.onValue (fun value state => post (.value value) (state.share key value)) post)
  | .kept key value, state, post => match state.globals.lookup key with
    | some value => post (.value value) state
    | none => does program value state (.onValue (fun value state => post (.value value) (state.share key value)) post)
  | .call key arguments, state, post => doesAll program arguments state (fun values state => Calls program key values state post) post
  | .apply function arguments, state, post => does program function state (.onValue (fun function state => doesAll program arguments state
      (fun values state => ∃ key held, function = .function key held ∧ Calls program key values state post held) post) post)
  | .choose condition yes no, state, post => does program condition state (.onValue (fun value state => Chooses (does program yes state post) (does program no state post) value) post)
  | .loop condition body, state, post => Meets program (.loop condition body) state post
  | .count key limit body, state, post => does program limit state (.onValue (fun value state => ∃ limit, value = .int limit ∧ program.counts limit ∧ Meets program (counted key body) (state.counting key limit) post) post)
  | .give value, state, post => does program value state (.onValue (fun value state => post (.given value) state) post)
  | .leave, state, post => post .left state
  | .again, state, post => post .next state
  | .prim name arguments, state, post => doesAll program arguments state (fun values state => (program.operate state name values).2 ≠ .deeper ∧ post (program.operate state name values).2 (program.operate state name values).1) post
  | .case word parts, state, post => doesAll program parts state (fun values state => post (.value (.case word values)) state) post
  | .record word fields parts, state, post => doesAll program parts state (fun values state => post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record word (fields.zip values)] }) post
  | .listed items, state, post => doesAll program items state (fun values state => post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.list values] }) post
  | .get subject field, state, post => does program subject state (.onValue (fun value state => There (state.part field value) fun part => post (.value part) state) post)
  | .put subject field value, state, post => does program subject state (.onValue (fun subject state => does program value state (.onValue (fun value state =>
      (state.changed field [subject, value]).2 ≠ .deeper ∧ post (state.changed field [subject, value]).2 (state.changed field [subject, value]).1) post)) post)
  | .fits subject patterns results, state, post => does program subject state (.onValue (fun value state => doesFirst program patterns results value state post) post)
  | .other _, _, _ => False
/-- The forms run in turn: `next` where each gives a value, else as the first that gives none ends. -/
def doesAll (program : Program) : List Form → State → (List Value → State → Prop) → Post → Prop
  | [], state, next, _ => next [] state
  | form :: forms, state, next, post => does program form state (.onValue (fun value state => doesAll program forms state (fun values => next (value :: values)) post) post)
/-- The result of the first pattern the value fits. -/
def doesFirst (program : Program) : List Pattern → List Form → Value → State → Post → Prop
  | pattern :: patterns, result :: results, value, state, post => match pattern.held value with
    | some held => does program result (state.hold held) post
    | none => doesFirst program patterns results value state post
  | _, _, _, state, post => post (.value .nothing) state
end

/-- How forms run in turn end: each with a value, or as the first that has none. -/
def MeetsAll (program : Program) (forms : List Form) (state : State) (next : List Value → State → Prop) (post : Post) : Prop :=
  (∃ after values, Give program state forms after values ∧ next values after) ∨ ∃ after outcome, Stops program state forms after outcome ∧ post outcome after

variable {program : Program}

/-- A form that runs one form first: what it does with that one's value, or that it ends as that one does. -/
theorem Meets.after {inner outer : Form} {state : State} {next : Value → State → Prop} {post : Post} (h : Meets program inner state (.onValue next post))
    (goes : ∀ value after, Ends program state inner after (.value value) → next value after → Meets program outer state post)
    (leaves : ∀ depth outcome after, (∀ value, outcome ≠ .value value) → run program depth state inner = (after, outcome) → run program (depth + 1) state outer = (after, outcome)) :
    Meets program outer state post := by
  obtain ⟨after, outcome, ends, holds⟩ := h
  by_cases is : ∃ value, outcome = .value value
  · obtain ⟨value, rfl⟩ := is; exact goes value after ends holds
  · have none : ∀ value, outcome ≠ .value value := fun value same => is ⟨value, same⟩
    obtain ⟨ended, depth, ran⟩ := ends
    refine ⟨after, outcome, ⟨ended, depth + 1, leaves _ _ _ none ran⟩, ?_⟩
    cases outcome <;> first | exact holds | exact absurd rfl (none _)

/-- The same for a form that runs forms in turn first. -/
theorem MeetsAll.after {forms : List Form} {outer : Form} {state : State} {next : List Value → State → Prop} {post : Post} (h : MeetsAll program forms state next post)
    (goes : ∀ values after, Give program state forms after values → next values after → Meets program outer state post)
    (leaves : ∀ depth outcome after, runAll (run program depth) state forms = (after, .inr outcome) → run program (depth + 1) state outer = (after, outcome)) :
    Meets program outer state post := by
  rcases h with ⟨after, values, given, holds⟩ | ⟨after, outcome, ⟨ended, depth, ran⟩, holds⟩
  · exact goes values after given holds
  · exact ⟨after, outcome, ⟨ended, depth + 1, leaves _ _ _ ran⟩, holds⟩

/-- A form that ends in one more step than its parts. -/
theorem Meets.of_give {forms : List Form} {outer : Form} {state after last : State} {values : List Value} {outcome : Outcome} {post : Post} (given : Give program state forms after values)
    (step : ∀ depth, runAll (run program depth) state forms = (after, .inl values) → run program (depth + 1) state outer = (last, outcome)) (ended : outcome ≠ .deeper) (holds : post outcome last) :
    Meets program outer state post := let ⟨depth, ran⟩ := given; ⟨last, outcome, ⟨ended, depth + 1, step depth ran⟩, holds⟩
theorem Meets.of_value {inner outer : Form} {state after last : State} {value : Value} {outcome : Outcome} {post : Post} (given : Ends program state inner after (.value value))
    (step : ∀ depth, run program depth state inner = (after, .value value) → run program (depth + 1) state outer = (last, outcome)) (ended : outcome ≠ .deeper) (holds : post outcome last) :
    Meets program outer state post := let ⟨_, depth, ran⟩ := given; ⟨last, outcome, ⟨ended, depth + 1, step depth ran⟩, holds⟩

/-- A call of a function of the program, its values known: its body on them, then back among the caller's variables. -/
theorem Calls.runs {key : String} {values : List Value} {state : State} {post : Post} {held : List (String × Value)} (h : Calls program key values state post held) :
    ∃ after outcome depth function, program.function key = some function ∧ function.parameters.length = values.length ∧ called outcome ≠ .deeper ∧
      (∀ more, run program (depth + more) { state with locals := held ++ function.parameters.zip values } function.body = (after, outcome)) ∧ post (called outcome) { after with locals := state.locals } := by
  obtain ⟨function, after, outcome, known, fits, ⟨ended, depth, ran⟩, ended', holds⟩ := h
  exact ⟨after, outcome, depth, function, known, fits, ended', ends_from ran ended, holds⟩

mutual
theorem does_meets : ∀ (form : Form) {state : State} {post : Post}, does program form state post → Meets program form state post := by
  intro form state post h
  cases form with
  | number value => exact ⟨_, _, .number, by simpa only [does] using h⟩
  | truth value => exact ⟨_, _, .truth, by simpa only [does] using h⟩
  | text value => exact ⟨_, _, .text, by simpa only [does] using h⟩
  | nothing => exact ⟨_, _, .nothing, by simpa only [does] using h⟩
  | name key => simp only [does] at h; obtain ⟨value, there, h⟩ := h.is; exact ⟨_, _, .name there, h⟩
  | shared key => simp only [does] at h; obtain ⟨value, there, h⟩ := h.is; exact ⟨_, _, ⟨by simp, 1, by simp only [run, there]⟩, h⟩
  | function key captured => simp only [does] at h; obtain ⟨values, there, h⟩ := h.is; exact ⟨_, _, ⟨by simp, 1, by simp only [run, there]⟩, h⟩
  | block statements =>
    simp only [does] at h
    exact (doesAll_meets statements h).after (fun values after given holds => ⟨_, _, .block given, holds⟩) (by intro d o a ran; simp only [run, ran])
  | set key value =>
    simp only [does] at h
    exact (does_meets value h).after (fun v after ends holds => ⟨_, _, .set ends, holds⟩) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
  | share key value =>
    simp only [does] at h
    exact (does_meets value h).after (fun v after ends holds => .of_value ends (by intro d ran; simp only [run, ran]) (by simp) holds) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
  | kept key value =>
    simp only [does] at h
    split at h
    · next there => exact ⟨_, _, ⟨by simp, 1, by simp only [run, there]⟩, h⟩
    · next there =>
      exact (does_meets value h).after (fun v after ends holds => .of_value ends (by intro d ran; simp only [run, there, ran]) (by simp) holds) (by intro d o a none ran; unfold run; simp only [there, ran]; split <;> simp_all)
  | give value =>
    simp only [does] at h
    exact (does_meets value h).after (fun v after ends holds => ⟨_, _, .give ends, holds⟩) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
  | leave => exact ⟨_, _, .leave, by simpa only [does] using h⟩
  | again => exact ⟨_, _, .again, by simpa only [does] using h⟩
  | loop condition body => simpa only [does] using h
  | other word => simp only [does] at h
  | call key arguments =>
    simp only [does] at h
    refine (doesAll_meets arguments h).after (fun values after given holds => ?_) (by intro d o a ran; simp only [run, ran])
    obtain ⟨last, outcome, depth, function, known, fits, ended, ran, holds⟩ := holds.runs
    obtain ⟨d, given⟩ := given
    refine ⟨_, _, ⟨ended, d + depth + 1, ?_⟩, holds⟩
    have ran := ran d; rw [Nat.add_comm] at ran; simp only [List.nil_append] at ran
    simp only [run, give_from given depth, known, fits, ite_true, ran]
  | apply function arguments =>
    simp only [does] at h
    refine (does_meets function h).after (fun v between ends holds => ?_) (by intro d o a none ran; unfold run runAll; simp only [ran])
    rcases doesAll_meets arguments holds with ⟨after, values, given, key, held, rfl, call⟩ | ⟨after, outcome, stops, holds⟩
    · obtain ⟨last, outcome, depth, function, known, fits, ended, ran, holds⟩ := call.runs
      obtain ⟨d, given⟩ := Give.cons ends given
      refine ⟨_, _, ⟨ended, d + depth + 1, ?_⟩, holds⟩
      have ran := ran d; rw [Nat.add_comm] at ran
      simp only [run, give_from given depth, known, fits, ite_true, ran]
    · obtain ⟨ended, d, ran⟩ := Stops.later (Give.cons ends .nil) stops
      exact ⟨_, _, ⟨ended, d + 1, by simp only [run, ran]⟩, holds⟩
  | choose condition yes no =>
    simp only [does] at h
    refine (does_meets condition h).after (fun v after ends holds => ?_) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
    cases v with
    | truth truth =>
      cases truth with
      | true => obtain ⟨last, outcome, ends', holds⟩ := does_meets yes (holds.1 rfl); exact ⟨last, outcome, .choose ends (by simpa using ends'), holds⟩
      | false => obtain ⟨last, outcome, ends', holds⟩ := does_meets no (holds.2 rfl); exact ⟨last, outcome, .choose ends (by simpa using ends'), holds⟩
    | _ => exact holds.elim
  | count key limit body =>
    simp only [does] at h
    refine (does_meets limit h).after (fun v after ends holds => ?_) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
    obtain ⟨limit, rfl, enough, last, outcome, ⟨ended, b, ran⟩, holds⟩ := holds
    obtain ⟨_, a, ends⟩ := ends
    refine ⟨last, outcome, ⟨ended, a + b + 1, ?_⟩, holds⟩
    have ran := ends_from ran ended a; rw [Nat.add_comm b a] at ran
    simp only [run, ends_from ends (by simp) b, ite_eq_left enough, ran]
  | prim name arguments =>
    simp only [does] at h
    exact (doesAll_meets arguments h).after (fun values after given holds => .of_give given (by intro d ran; simp only [run, ran]) holds.1 holds.2) (by intro d o a ran; simp only [run, ran])
  | case word parts =>
    simp only [does] at h
    exact (doesAll_meets parts h).after (fun values after given holds => ⟨_, _, .case given, holds⟩) (by intro d o a ran; simp only [run, ran])
  | record word fields parts =>
    simp only [does] at h
    exact (doesAll_meets parts h).after (fun values after given holds => ⟨_, _, .record given, holds⟩) (by intro d o a ran; simp only [run, ran])
  | listed items =>
    simp only [does] at h
    exact (doesAll_meets items h).after (fun values after given holds => .of_give given (by intro d ran; simp only [run, ran, State.made]) (by simp) holds) (by intro d o a ran; simp only [run, ran])
  | get subject field =>
    simp only [does] at h
    refine (does_meets subject h).after (fun v after ends holds => ?_) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
    obtain ⟨part, there, holds⟩ := holds.is; exact ⟨_, _, .get ends there, holds⟩
  | put subject field value =>
    simp only [does] at h
    refine (does_meets subject h).after (fun v between ends holds => ?_) (by intro d o a none ran; unfold run runAll; simp only [ran])
    obtain ⟨after, outcome, ends', holds⟩ := does_meets value holds
    by_cases is : ∃ w, outcome = .value w
    · obtain ⟨w, rfl⟩ := is
      exact .of_give (.cons ends (.cons ends' .nil)) (by intro d ran; simp only [run, ran]) holds.1 holds.2
    · have none : ∀ w, outcome ≠ .value w := fun w same => is ⟨w, same⟩
      obtain ⟨ended, d, ran⟩ := Stops.later (Give.cons ends .nil) (Ends.stops ends' none)
      exact ⟨after, outcome, ⟨ended, d + 1, by simp only [run, ran]⟩, by cases outcome <;> first | exact holds | exact absurd rfl (none _)⟩
  | fits subject patterns results =>
    simp only [does] at h
    refine (does_meets subject h).after (fun v after ends holds => ?_) (by intro d o a none ran; unfold run; simp only [ran]; split <;> simp_all)
    rcases doesFirst_meets results holds with ⟨held, result, found, last, outcome, ends', holds⟩ | ⟨found, holds⟩
    · exact ⟨last, outcome, .fits ends found ends', holds⟩
    · exact .of_value ends (by intro d ran; simp only [run, ran, found]) (by simp) holds
theorem doesAll_meets : ∀ (forms : List Form) {state : State} {next : List Value → State → Prop} {post : Post}, doesAll program forms state next post → MeetsAll program forms state next post := by
  intro forms state next post h
  cases forms with
  | nil => simp only [doesAll] at h; exact .inl ⟨_, _, .nil, h⟩
  | cons form forms =>
    simp only [doesAll] at h
    obtain ⟨between, outcome, ends, holds⟩ := does_meets form h
    by_cases is : ∃ value, outcome = .value value
    · obtain ⟨value, rfl⟩ := is
      rcases doesAll_meets forms holds with ⟨after, values, given, holds⟩ | ⟨after, outcome, stops, holds⟩
      · exact .inl ⟨_, _, .cons ends given, holds⟩
      · exact .inr ⟨_, _, .later (Give.cons ends .nil) stops, holds⟩
    · have none : ∀ value, outcome ≠ .value value := fun value same => is ⟨value, same⟩
      exact .inr ⟨between, outcome, .here (ends.stops none), by cases outcome <;> first | exact holds | exact absurd rfl (none _)⟩
theorem doesFirst_meets : ∀ (results : List Form) {patterns : List Pattern} {value : Value} {state : State} {post : Post}, doesFirst program patterns results value state post →
    (∃ held result, chosen patterns results value = some (held, result) ∧ Meets program result (state.hold held) post) ∨ (chosen patterns results value = none ∧ post (.value .nothing) state) := by
  intro results patterns value state post h
  cases patterns with
  | nil => simp only [doesFirst] at h; exact .inr ⟨by simp only [chosen], h⟩
  | cons pattern patterns =>
    cases results with
    | nil => simp only [doesFirst] at h; exact .inr ⟨by simp only [chosen], h⟩
    | cons result results =>
      simp only [doesFirst] at h
      split at h
      · next held found => exact .inl ⟨held, result, by simp only [chosen, found], does_meets result h⟩
      · next found => simpa only [chosen, found] using doesFirst_meets results h
end

/-- A call does what the body does, computed from the body. -/
theorem Calls.of_does {key : String} {function : Function} {values : List Value} {state : State} {post : Post} {held : List (String × Value)}
    (known : program.function key = some function) (fits : function.parameters.length = values.length)
    (h : does program function.body { state with locals := held ++ function.parameters.zip values }
      (fun outcome after => called outcome ≠ .deeper ∧ post (called outcome) { after with locals := state.locals })) : Calls program key values state post held := by
  obtain ⟨after, outcome, ends, ended, holds⟩ := does_meets _ h
  exact ⟨function, after, outcome, known, fits, ends, ended, holds⟩
/-- A call that is known to give this value and change nothing meets all that holds of that. -/
theorem Calls.gives {key : String} {values : List Value} {state : State} {value : Value} {held : List (String × Value)} (h : Calls program key values state (fun outcome after => outcome = .value value ∧ after = state) held) (post : Post) :
    Calls program key values state post held ↔ post (.value value) state := by
  obtain ⟨function, after, outcome, known, fits, ends, ended, is, same⟩ := h
  constructor
  · rintro ⟨function', after', outcome', known', fits', ends', ended', holds⟩
    cases known.symm.trans known'
    obtain ⟨rfl, rfl⟩ := ends.same ends'
    rwa [is, same] at holds
  · intro holds; exact ⟨function, after, outcome, known, fits, ends, ended, by rw [is, same]; exact holds⟩
end Language.Forms
