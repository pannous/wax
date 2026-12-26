/- A variable no form writes keeps its value through every run. -/
import forms
namespace Language.Forms
set_option maxRecDepth 100000

mutual
/-- The names a pattern gives a value. -/
def Pattern.names : Pattern → List String
  | .name key => [key]
  | .case _ parts => Pattern.allNames parts
  | _ => []
def Pattern.allNames : List Pattern → List String
  | [] => []
  | pattern :: patterns => pattern.names ++ Pattern.allNames patterns
end
mutual
/-- Whether a form's run may write this variable. -/
def Form.writes (key : String) : Form → Bool
  | .set own value => own == key || value.writes key
  | .count own limit body => own == key || limitOf own == key || limit.writes key || body.writes key
  | .fits subject patterns results => subject.writes key || (Pattern.allNames patterns).contains key || Form.anyWrites key results
  | .block forms | .call _ forms | .prim _ forms | .case _ forms | .record _ _ forms | .listed forms => Form.anyWrites key forms
  | .apply made forms => made.writes key || Form.anyWrites key forms
  | .choose condition yes no => condition.writes key || yes.writes key || no.writes key
  | .loop condition body => condition.writes key || body.writes key
  | .give form | .get form _ | .share _ form | .kept _ form => form.writes key
  | .tried body own handler => own == key || body.writes key || handler.writes key
  | .put subject _ value => subject.writes key || value.writes key
  | _ => false
def Form.anyWrites (key : String) : List Form → Bool
  | [] => false
  | form :: forms => form.writes key || Form.anyWrites key forms
end

theorem write_keeps {key name : String} {state : State} (other : name ≠ key) : (state.write name value).read key = state.read key := by
  rw [read_write, ite_eq_right (Ne.symm other)]
theorem hold_keeps {key : String} : ∀ {held : List (String × Value)} {state : State}, (∀ entry ∈ held, entry.1 ≠ key) → (state.hold held).read key = state.read key
  | [], _, _ => rfl
  | (name, value) :: held, state, others => by
    show ((state.write name value).hold held).read key = _
    rw [hold_keeps fun entry member => others entry (by simp [member]), write_keeps (others (name, value) (by simp))]

mutual
theorem held_names : ∀ (pattern : Pattern) {value held}, pattern.held value = some held → ∀ entry ∈ held, entry.1 ∈ pattern.names
  | .any, _, _, is => by cases is; simp
  | .number _, value, _, is => by cases value <;> simp only [Pattern.held, reduceCtorEq] at is; split at is <;> cases is; simp
  | .truth _, value, _, is => by cases value <;> simp only [Pattern.held, reduceCtorEq] at is; split at is <;> cases is; simp
  | .text _, value, _, is => by cases value <;> simp only [Pattern.held, reduceCtorEq] at is; split at is <;> cases is; simp
  | .name key, _, _, is => by simp only [Pattern.held, Option.some.injEq] at is; subst is; simp [Pattern.names]
  | .case word parts, value, _, is => by
    cases value <;> simp only [Pattern.held, reduceCtorEq] at is
    split at is
    · exact all_held_names parts is
    · cases is
theorem all_held_names : ∀ (patterns : List Pattern) {values held}, Pattern.allHeld patterns values = some held → ∀ entry ∈ held, entry.1 ∈ Pattern.allNames patterns
  | [], values, _, is => by cases values <;> simp_all [Pattern.allHeld]
  | pattern :: patterns, [], _, is => by simp [Pattern.allHeld] at is
  | pattern :: patterns, value :: values, _, is => by
    unfold Pattern.allHeld at is
    split at is <;> cases is
    next one more =>
    intro entry member
    simp only [Pattern.allNames, List.mem_append] at member ⊢
    exact member.imp (held_names pattern one entry) (all_held_names patterns more entry)
end
theorem chosen_keeps {key : String} : ∀ {patterns : List Pattern} {results : List Form} {value held result}, chosen patterns results value = some (held, result) →
    (∀ name ∈ Pattern.allNames patterns, name ≠ key) → Form.anyWrites key results = false → (∀ entry ∈ held, entry.1 ≠ key) ∧ result.writes key = false
  | [], _, _, _, _, is, _, _ => by simp [chosen] at is
  | _ :: _, [], _, _, _, is, _, _ => by simp [chosen] at is
  | pattern :: patterns, form :: results, value, held, result, is, others, unset => by
    simp only [Form.anyWrites, Bool.or_eq_false_iff] at unset
    simp only [Pattern.allNames, List.mem_append] at others
    unfold chosen at is
    split at is
    · next fit => cases is; exact ⟨fun entry member => others _ (.inl (held_names pattern fit entry member)), unset.1⟩
    · exact chosen_keeps is (fun name member => others name (.inr member)) unset.2

theorem State.operate_keeps {state : State} : (state.operate name values).1.locals = state.locals := by
  unfold State.operate; split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))
theorem operate_keeps {program : Program} {state : State} : (program.operate state name values).1.locals = state.locals := by
  unfold Program.operate; split <;> first | rfl | exact State.operate_keeps
theorem changed_keeps {state : State} : (state.changed field values).1.locals = state.locals := by
  unfold State.changed; split <;> first | rfl | (split <;> rfl)

/-- A run of forms that do not write the variable leaves it as it was. -/
theorem runAll_keeps {key : String} {go : State → Form → State × Outcome} (one : ∀ state form, form.writes key = false → (go state form).1.read key = state.read key) :
    ∀ {forms : List Form} {state : State}, Form.anyWrites key forms = false → (runAll go state forms).1.read key = state.read key
  | [], _, _ => rfl
  | form :: forms, state, unset => by
    simp only [Form.anyWrites, Bool.or_eq_false_iff] at unset
    have first := one state form unset.1
    unfold runAll
    split
    · next state1 value is =>
      rw [is] at first
      have more := runAll_keeps one (forms := forms) (state := state1) unset.2
      split <;> next is' => rw [is'] at more; exact more.trans first
    · next is => rw [is] at first; exact first
theorem run_keeps {program : Program} {key : String} : ∀ depth state form, Form.writes key form = false → (run program depth state form).1.read key = state.read key := by
  intro depth
  induction depth with
  | zero => intros; rfl
  | succ depth ih =>
    intro state form unset
    have all := fun forms state => runAll_keeps (key := key) ih (forms := forms) (state := state)
    unfold run
    cases form <;> simp only [Form.writes, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at unset <;> dsimp only
    case name => split <;> rfl
    case shared => split <;> rfl
    case function => split <;> rfl
    case block forms => have := all forms state unset; split <;> simp_all
    case listed forms => have := all forms state unset; split <;> simp_all [State.made, State.read]
    case case forms => have := all forms state unset; split <;> simp_all
    case record forms => have := all forms state unset; split <;> simp_all [State.made, State.read]
    case prim forms => have := all forms state unset; split <;> simp_all [State.read, operate_keeps]
    case give form => have := ih state form unset; split <;> simp_all
    case get form _ => have := ih state form unset; split <;> (try split) <;> simp_all
    case share _ form => have := ih state form unset; split <;> simp_all [State.share, State.read]
    case kept _ form => have := ih state form unset; split <;> (try split) <;> simp_all [State.share, State.read]
    case set name form =>
      have := ih state form unset.2
      generalize run program depth state form = given at this ⊢
      obtain ⟨mid, _ | _ | _ | _ | _ | _ | _ | _⟩ := given <;> try exact this
      exact (write_keeps unset.1).trans this
    case put subject _ value => have := all [subject, value] state (by simp [Form.anyWrites, unset]); split <;> simp_all [State.read, changed_keeps]
    case call forms => have := all forms state unset; split <;> (try split) <;> (try split) <;> simp_all [State.read]
    case apply function forms => have := all (function :: forms) state (by simp [Form.anyWrites, unset]); split <;> (try split) <;> (try split) <;> simp_all [State.read]
    case choose condition yes no =>
      have := ih state condition unset.1.1
      generalize run program depth state condition = asked at this ⊢
      obtain ⟨mid, _ | _ | _ | _ | _ | _ | _ | _⟩ := asked <;> try exact this
      next value =>
      cases value with
      | truth yes => 
        cases yes
        · exact (ih _ _ unset.2).trans this
        · exact (ih _ _ unset.1.2).trans this
      | _ => exact this
    case loop condition body =>
      have := ih state condition unset.1
      generalize run program depth state condition = asked at this ⊢
      obtain ⟨mid, _ | _ | _ | _ | _ | _ | _ | _⟩ := asked <;> try exact this
      next value =>
      cases value with
      | truth yes =>
        cases yes with
        | false => exact this
        | true =>
          have round := (ih mid body unset.2).trans this
          dsimp only
          split
          · exact (ih _ _ (by simp [Form.writes, unset])).trans round
          · exact round
          · exact round
      | _ => exact this
    case count other limit body =>
      have := ih state limit unset.1.2
      generalize run program depth state limit = asked at this ⊢
      obtain ⟨mid, _ | _ | _ | _ | _ | _ | _ | _⟩ := asked <;> try exact this
      next value =>
      cases value with
      | int limit =>
        dsimp only
        split
        · refine (ih _ _ (by simp [counted, Form.writes, Form.anyWrites, unset])).trans ?_
          rw [State.counting, write_keeps unset.1.1.1, write_keeps unset.1.1.2]; exact this
        · exact this
      | _ => exact this
    case tried body own handler =>
      have := ih state body unset.1.2
      split
      · exact ((ih _ _ unset.2).trans (write_keeps unset.1.1)).trans this
      · exact this
    case fits subject patterns results =>
      have := ih state subject unset.1.1
      generalize run program depth state subject = asked at this ⊢
      obtain ⟨mid, _ | _ | _ | _ | _ | _ | _ | _⟩ := asked <;> try exact this
      dsimp only
      split
      · next one =>
        obtain ⟨others, result⟩ := chosen_keeps one (fun other member same => by simp_all) unset.2
        exact ((ih _ _ result).trans (hold_keeps others)).trans this
      · exact this
theorem Ends.keeps {program : Program} {key : String} {form : Form} (h : Ends program state form after ending) (unset : form.writes key = false) : after.read key = state.read key := by
  obtain ⟨_, d, h⟩ := h; have := run_keeps (program := program) d state form unset; rwa [h] at this

/-- The rest of a block, its first form's end known. -/
theorem Ends.rest {program : Program} {first body : Form} (h : Ends program state (.block [first, body]) after ending) (one : Ends program state first mid (.value value)) : Ends program mid body after ending := by
  obtain ⟨ended, d, h⟩ := h
  cases d with
  | zero => cases h; exact absurd rfl ended
  | succ d =>
  unfold run at h
  dsimp only at h
  unfold runAll at h
  have whole : (run program d state first).2 ≠ .deeper → run program d state first = (mid, .value value) := fun no => by
    obtain ⟨a, b⟩ := Ends.same ⟨no, d, rfl⟩ one; exact Prod.ext a b
  by_cases no : (run program d state first).2 = .deeper
  · generalize run program d state first = r at h no
    obtain ⟨_, _⟩ := r; subst no; cases h; exact absurd rfl ended
  · rw [whole no] at h
    dsimp only at h
    unfold runAll at h
    refine ⟨ended, d, ?_⟩
    generalize run program d mid body = r at h ⊢
    obtain ⟨_, out⟩ := r
    cases out <;> simpa [runAll, last] using h
end Language.Forms
