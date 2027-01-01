/- Forms of which nothing is said, whatever their code: their first step but for literals, names and what these hold is an
   operation without a meaning. -/
import forms
namespace Language.Forms
variable {program : Program} {operation : String} {values : List Value} {form : Form} {forms : List Form}

set_option maxHeartbeats 1000000 in
/-- Of an operation without a meaning nothing is said. -/
theorem unmeant_much (known : operation ∈ unmeant) (state : State) (values : List Value) : state.outgrown operation values = true := by
  simp only [unmeant, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [State.outgrown, State.operate, outside, operation, of_word, worded, wordRows, List.lookup, unmeant]
/-- Nor of one that names types, where the one type is not `int`. -/
theorem naming_much (known : operation ∈ naming) {words : List String} (some_word : words ≠ []) (other : operation = "cast" ∨ words ≠ ["int"]) (state : State) (values : List Value) :
    state.outgrown operation (values ++ words.map .text) = true := by
  rcases other with rfl | other
  · simp [State.outgrown, State.operate, outside, operation, of_word, worded, wordRows, List.lookup, unmeant, naming]
  have apart {one : Value} (ints : ∀ t, one ≠ .text t) : values ++ words.map .text ≠ [one, .text "int"] := fun is => by
    cases values with
    | nil => cases words with
      | nil => exact some_word rfl
      | cons word _ => simp only [List.nil_append, List.map_cons, List.cons.injEq] at is; exact ints _ is.1.symm
    | cons _ more => cases more with
      | nil => cases words with
        | nil => exact some_word rfl
        | cons word _ => simp only [List.nil_append, List.cons_append, List.map_cons, List.cons.injEq, Value.text.injEq, List.map_eq_nil_iff] at is; exact other (by rw [is.2.1, is.2.2])
      | cons _ _ => simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff, List.map_eq_nil_iff] at is; exact some_word is.2.2.2
  have stuck : of_word operation (values ++ words.map .text) = .stuck noMeaning ∧ state.operate operation (values ++ words.map .text) = (state, of_word operation (values ++ words.map .text)) := by
    generalize values ++ words.map .text = all at apart
    simp only [naming, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl <;> refine ⟨?_, by simp [State.operate, outside, operation]⟩ <;> unfold of_word <;> split <;>
      first | (exfalso; exact apart (fun _ is => by cases is) rfl) | simp_all [worded, wordRows, List.lookup, unmeant, naming]
  unfold State.outgrown; split <;> first | (simp [naming] at known; done) | simp [stuck.2, stuck.1]
/-- A machine says nothing of what is past its room. -/
theorem operate_much {state : State} (machine : program.room ≠ .endless) (much : state.outgrown operation values = true) : program.operate state operation values = (state, .stuck unsaid) := by
  have much : program.outgrown state operation values = true := by unfold Program.outgrown; split <;> simp_all
  simp [Program.operate, much]

/-- Whether a form is a literal or one of these names, or calls a function that is one: it gives its value at once. -/
def atomic (function : String → Option Function) (held : String → Bool) : Form → Bool
  | .number _ | .truth _ | .text _ | .nothing => true
  | .name key => held key
  | .call key [] => (function key matches some ⟨_, [], .number _⟩)
  | _ => false
/-- Whether nothing is said of the first of these forms that is no literal and no name. -/
def hushed (function : String → Option Function) (self : Form → Bool) (held : String → Bool) : List Form → Bool
  | [] => false
  | form :: forms => self form || atomic function held form && hushed function self held forms
/-- Whether an operation has no meaning for the one type it names last. -/
def meaningless (operation : String) (forms : List Form) : Bool := unmeant.contains operation || naming.contains operation && match forms.getLast? with
  | some (.text word) => operation == "cast" || word != "int"
  | _ => false
/-- Whether nothing is said of a form where these names hold something: an operation without a meaning comes before all else in it. -/
def silent (function : String → Option Function) : Nat → (String → Bool) → Form → Bool
  | 0, _, _ => false
  | fuel + 1, held, form => match form with
    | .prim operation forms => hushed function (silent function fuel held) held forms || forms.all (atomic function held) && meaningless operation forms
    | .call key forms => hushed function (silent function fuel held) held forms || forms.all (atomic function held) && match function key with
      | some ⟨_, parameters, body⟩ => parameters.length = forms.length && silent function fuel parameters.contains body
      | none => false
    | .block forms | .record _ _ forms | .case _ forms | .listed forms => hushed function (silent function fuel held) held forms
    | .choose first _ _ | .give first | .get first _ | .set _ first | .share _ first | .fits first _ _ | .sifts first _ _ | .loop first _ => silent function fuel held first
    | .other _ => true
    | _ => false

/-- What a form asks for first, one after the other, before anything of its own. -/
def Form.operands : Form → List Form
  | .prim _ forms | .call _ forms | .case _ forms | .record _ _ forms | .listed forms => forms
  | .apply what forms => what :: forms
  | .put subject _ form => [subject, form]
  | .get form _ | .set _ form | .share _ form | .give form | .choose form _ _ | .fits form _ _ | .sifts form _ _ => [form]
  | _ => []
/-- Where one of these ends without a value, so does the form. -/
theorem Stops.operands {outcome : Outcome} {state after : State} (h : Stops program state form.operands after outcome) : Stops program state [form] after outcome := by
  cases form <;> first
    | exact h.prim | exact h.call | exact h.case | exact h.record | exact h.listed | exact h.apply | exact h.put
    | exact h.get | exact h.set | exact h.share | exact h.give | exact h.choose | exact h.fits | exact h.sifts
    | exact absurd h.2.choose_spec (by simp [Form.operands, runAll])

theorem atomic_gives {state : State} {function : String → Option Function} (defined : ∀ key body, function key = some body → program.function key = some body) (known : ∀ key, held key = true → ∃ value, state.read key = some value) (h : atomic function held form = true) : ∃ value, Ends program state form state (.value value) := by
  unfold atomic at h
  split at h
  · exact ⟨_, .number⟩
  · exact ⟨_, .truth⟩
  · exact ⟨_, .text⟩
  · exact ⟨_, .nothing⟩
  · obtain ⟨_, is⟩ := known _ h; exact ⟨_, .name is⟩
  · split at h
    · next is => exact ⟨_, .call .nil (defined _ _ is) rfl .number (by simp [called])⟩
    · cases h
  · cases h
theorem atoms_give {state : State} {function : String → Option Function} (defined : ∀ key body, function key = some body → program.function key = some body) (known : ∀ key, held key = true → ∃ value, state.read key = some value) : ∀ {forms : List Form}, forms.all (atomic function held) = true → ∃ values, Give program state forms state values ∧ values.length = forms.length
  | [], _ => ⟨[], .nil, rfl⟩
  | form :: forms, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨value, one⟩ := atomic_gives defined known h.1
    obtain ⟨values, more, count⟩ := atoms_give defined known h.2
    exact ⟨value :: values, .cons one more, by simp [count]⟩
theorem hushed_stops {self : Form → Bool} {state : State} {function : String → Option Function} (defined : ∀ key body, function key = some body → program.function key = some body) (ih : ∀ form, self form = true → ∃ after, Ends program state form after (.stuck unsaid)) (known : ∀ key, held key = true → ∃ value, state.read key = some value) :
    ∀ {forms : List Form}, hushed function self held forms = true → ∃ after, Stops program state forms after (.stuck unsaid)
  | [], h => by cases h
  | form :: forms, h => by
    simp only [hushed, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨one, h⟩
    · obtain ⟨after, ends⟩ := ih form h
      exact ⟨after, (ends.stops (by simp)).here⟩
    · obtain ⟨value, one⟩ := atomic_gives defined known one
      obtain ⟨after, stops⟩ := hushed_stops defined ih known h
      exact ⟨after, .later (.cons one .nil) stops⟩
theorem meaningless_much {function : String → Option Function} (defined : ∀ key body, function key = some body → program.function key = some body) (h : meaningless operation forms = true) {state : State} (give : Give program state forms state values) (atoms : forms.all (atomic function held) = true) (known : ∀ key, held key = true → ∃ value, state.read key = some value) :
    ∃ values, Give program state forms state values ∧ state.outgrown operation values = true := by
  simp only [meaningless, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  rcases h with h | ⟨h, last⟩
  · exact ⟨values, give, unmeant_much h _ _⟩
  · split at last
    · next word is =>
      obtain ⟨first, rfl⟩ : ∃ first, forms = first ++ [.text word] := by
        obtain ⟨first, same⟩ := List.getLast?_eq_some_iff.mp is; exact ⟨first, same⟩
      simp only [List.all_append, Bool.and_eq_true] at atoms
      obtain ⟨values, gives, _⟩ := atoms_give (program := program) defined known atoms.1
      refine ⟨values ++ [word].map .text, gives.append (.cons .text .nil), naming_much h (by simp) ?_ _ _⟩
      simpa using last
    · cases last
theorem zip_reads {key : String} : ∀ {parameters : List String} {values : List Value}, parameters.length = values.length → key ∈ parameters → ∃ value, (parameters.zip values).lookup key = some value
  | [], _, _, h => by cases h
  | name :: _, [], count, _ => by simp at count
  | name :: _, value :: _, count, h => by
    rw [List.zip_cons_cons, List.lookup_cons]
    split
    · exact ⟨_, rfl⟩
    · next other => exact zip_reads (by simpa using count) ((List.mem_cons.mp h).resolve_left (by simpa using other))
/-- Of such a form nothing is said. -/
theorem silent_ends (machine : program.room ≠ .endless) {function : String → Option Function} (defined : ∀ key body, function key = some body → program.function key = some body) :
    ∀ fuel {held form} {state : State}, silent function fuel held form = true → (∀ key, held key = true → ∃ value, state.read key = some value) → ∃ after, Ends program state form after (.stuck unsaid) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro held form state h known
    have first {forms : List Form} (h : hushed function (silent function fuel held) held forms = true) := hushed_stops (program := program) (state := state) defined (fun _ h => ih h known) known h
    unfold silent at h
    split at h
    · rw [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨atoms, h⟩
      · obtain ⟨after, stops⟩ := first h; exact ⟨after, stops.prim.ends⟩
      · obtain ⟨_, give, _⟩ := atoms_give (program := program) defined known atoms
        obtain ⟨values, give, much⟩ := meaningless_much defined h give atoms known
        exact ⟨state, .prim give (operate_much machine much) (by simp)⟩
    · rw [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨atoms, h⟩
      · obtain ⟨after, stops⟩ := first h; exact ⟨after, stops.call.ends⟩
      · split at h
        · next is =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨values, give, count⟩ := atoms_give (program := program) defined known atoms
          obtain ⟨after, ends⟩ := ih (state := { state with locals := List.zip _ values }) h.2 fun key held => by
            rw [List.contains_iff_mem] at held
            exact zip_reads (by rw [h.1, count]) held
          exact ⟨_, .call give (defined _ _ is) (by rw [count]; exact h.1) ends (by simp [called])⟩
        · cases h
    · obtain ⟨after, stops⟩ := first h; exact ⟨after, stops.block.ends⟩
    · obtain ⟨after, stops⟩ := first h; exact ⟨after, stops.record.ends⟩
    · obtain ⟨after, stops⟩ := first h; exact ⟨after, stops.case.ends⟩
    · obtain ⟨after, stops⟩ := first h; exact ⟨after, stops.listed.ends⟩
    all_goals first | (cases h; done) | exact ⟨state, .other machine⟩ | obtain ⟨after, ends⟩ := ih h known
    · exact ⟨after, (ends.stops (by simp)).choose.ends⟩
    · exact ⟨after, (ends.stops (by simp)).give.ends⟩
    · exact ⟨after, (ends.stops (by simp)).get.ends⟩
    · exact ⟨after, (ends.stops (by simp)).set.ends⟩
    · exact ⟨after, (ends.stops (by simp)).share.ends⟩
    · exact ⟨after, (ends.stops (by simp)).fits.ends⟩
    · exact ⟨after, (ends.stops (by simp)).sifts.ends⟩
    · exact ⟨after, (ends.stops (by simp)).loop.ends⟩
end Language.Forms
