/- Substitution and abstraction of the kernel's terms: `placed_all` and `bound_from`. -/
import trees
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
theorem placed_all_there : exported.function (key% "placed_all (Term, int, list<Term>) -> Term") = some (function% "placed_all (Term, int, list<Term>) -> Term") := by rfl

/-- What a walk over a term reads of it, its shape known. -/
theorem Held.read {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : ∃ shape, Shaped objects term shape ∧ ∀ state : State, state.objects = objects →
    state.part "shape" value = some shape ∧ state.part "loose" value = some (.int term.loose) ∧ state.part "holds_free" value = some (.truth term.holdsFree) := by
  obtain ⟨_, shape, _, rfl, there, shaped⟩ := Held.is.mp h
  refine ⟨shape, shaped, fun state same => ?_⟩
  subst same
  simp [State.part, there, Term.object, Object.fields, List.lookup]

/-- The value itself is what is given back. -/
theorem New.same {state : State} {holds : List Object → Value → Prop} {value : Value} (h : holds state.objects value) : New state holds (.value value) state := ⟨value, [], rfl, by simp, by simpa using h⟩

macro "placing " facts:term : tactic => `(tactic| (
  refine .of_does placed_all_there rfl ?_
  body_does [↓(at_most _ _).calls, ↓(below _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, $facts:term]
  refine ⟨fun low => ?_, fun high => ?_⟩
  · rw [Term.placed_none (by omega)]; exact New.same ‹_›))

/-- A term or a list of terms that was there before is still there. -/
syntax "still_held" : tactic
macro_rules
  | `(tactic| still_held) => `(tactic| first | assumption | (refine Held.later _ ?_; still_held) | (refine Named.later _ ?_; still_held) | (refine AllHeld.later _ ?_; still_held))
/-- Past the next call, by what is known of it. -/
macro "past " call:term : tactic => `(tactic| (refine Calls.new (state := State.mk _ _ _ _) $call ?_ <;> first | (still_held; done) | (intro _ _ _; body_does [↓(added _ _).calls])))
/-- The value the last call gave is the result. -/
macro "given_back" : tactic => `(tactic| (refine ⟨_, _, rfl, by first | rfl | (simp only [List.append_assoc]; rfl), ?_⟩; assumption))

set_option maxHeartbeats 4000000 in
theorem placed_all_is {values : List Term} {list : Value} (term : Term) : ∀ (depth : Nat) (d : Int) (_ : d = depth) (x : Value) (state : State), Held state.objects term x → AllHeld state.objects values list →
    Makes (key% "placed_all (Term, int, list<Term>) -> Term") [x, .int d, list] state (term.placed values depth) := by
  induction term with
  | apply function argument ih jh =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    placing facts
    past ih depth d at_ f _ ?_ ?_
    past jh depth d at_ a _ ?_ ?_
    past apply_made (function := function.placed values depth) (argument := argument.placed values depth) _ ?_ ?_
    given_back
  | lambda domain body ih jh =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨b, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    placing facts
    past ih depth d at_ f _ ?_ ?_
    past jh (depth + 1) _ (by omega) a _ ?_ ?_
    past lambda_made (domain := domain.placed values depth) (body := body.placed values (depth + 1)) b _ ?_ ?_
    given_back
  | pi domain body ih jh =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨b, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    placing facts
    past ih depth d at_ f _ ?_ ?_
    past jh (depth + 1) _ (by omega) a _ ?_ ?_
    past pi_made (domain := domain.placed values depth) (body := body.placed values (depth + 1)) b _ ?_ ?_
    given_back
  | letIn type value body ih jh kh =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨b, f, a, c, rfl, hf, ha, hc⟩, facts⟩ := hx.read
    placing facts
    past ih depth d at_ f _ ?_ ?_
    past jh depth d at_ a _ ?_ ?_
    past kh (depth + 1) _ (by omega) c _ ?_ ?_
    past let_in_made (type := type.placed values depth) (value := value.placed values depth) (body := body.placed values (depth + 1)) b _ ?_ ?_ ?_
    given_back
  | projection owner field of ih =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    placing facts
    past ih depth d at_ a _ ?_ ?_
    past projection_made (owner := owner) (of := of.placed values depth) field _ ?_ ?_
    given_back
  | bound index =>
    intro depth d at_ x state hx hv
    obtain ⟨_, rfl, facts⟩ := hx.read
    have count := count_is hv
    placing facts
    rename_i high
    body_does [Pattern.allHeld, ↓(subtracted _ _).calls, ↓(below _ _).calls, ↓count]
    simp only [Term.loose] at high
    refine ⟨fun inside => ?_, fun past_all => ?_⟩
    · have put : ∃ value, values[values.length - 1 - (index - depth)]? = some value := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨value, put⟩ := put
      have result : (Term.bound index).placed values depth = value := by simp only [Term.placed]; rw [ite_eq_right (by omega), ite_eq_left (by omega), put]; rfl
      rw [result, show (values.length : Int) - (index - d) = (values.length - 1 - (index - depth) : Nat) + 1 by omega]
      past item_is ?_ _ value put
      given_back
    · have result : (Term.bound index).placed values depth = .bound (index - values.length) := by
        simp only [Term.placed]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [result, show (index : Int) - values.length = (index - values.length : Nat) by omega]
      past bound_made _ _
      given_back
  | constant id levels =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨name, list, rfl, items⟩, facts⟩ := hx.read
    placing facts
    exact New.same hx
  | large limbs =>
    intro depth d at_ x state hx hv
    obtain ⟨_, ⟨number, word, list, rfl, items⟩, facts⟩ := hx.read
    placing facts
    exact New.same hx
  | _ =>
    intro depth d at_ x state hx hv
    obtain ⟨_, rfl, facts⟩ := hx.read
    placing facts
    exact New.same hx

/-! ### A free variable made a binder's own -/

/-- The term with the free variable of this id, or the constant of this id, made the variable of the binder `depth` binders out. -/
def Term.enclosed (id : Int) (constant : Bool) (depth : Nat) : Term → Term
  | .free held => if held = id ∧ constant = false then .bound depth else .free held
  | .constant held levels => if held = id ∧ constant = true then .bound depth else .constant held levels
  | .apply function argument => .apply (function.enclosed id constant depth) (argument.enclosed id constant depth)
  | .lambda domain body => .lambda (domain.enclosed id constant depth) (body.enclosed id constant (depth + 1))
  | .pi domain body => .pi (domain.enclosed id constant depth) (body.enclosed id constant (depth + 1))
  | .letIn type value body => .letIn (type.enclosed id constant depth) (value.enclosed id constant depth) (body.enclosed id constant (depth + 1))
  | .projection owner field of => .projection owner field (of.enclosed id constant depth)
  | term => term
theorem Term.enclosed_none {id : Int} : ∀ {term : Term} {depth : Nat}, term.holdsFree = false → term.enclosed id false depth = term := by
  intro term
  induction term with
  | free => intro depth h; simp [Term.holdsFree] at h
  | constant => intros; simp [Term.enclosed]
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth h; simp only [Term.holdsFree, Bool.or_eq_false_iff] at h; simp only [Term.enclosed]; rw [ih h.1, jh h.2]
  | letIn _ _ _ ih jh kh => intro depth h; simp only [Term.holdsFree, Bool.or_eq_false_iff] at h; simp only [Term.enclosed]; rw [ih h.1.1, jh h.1.2, kh h.2]
  | projection _ _ _ ih => intro depth h; simp only [Term.holdsFree] at h; simp only [Term.enclosed]; rw [ih h]
  | _ => intros; rfl

theorem bound_from_there : exported.function (key% "bound_from (Term, int, int, bool) -> Term") = some (function% "bound_from (Term, int, int, bool) -> Term") := by rfl
macro "enclosing " facts:term : tactic => `(tactic| (
  refine .of_does bound_from_there rfl ?_
  body_does [↓(inverted _).calls, ↓(same_ints _ _).calls, ↓(added _ _).calls, $facts:term]
  refine ⟨fun free_only => ⟨fun none_free => ?_, fun some_free => ?_⟩, fun by_constant => ?_⟩
  · subst free_only; rw [Term.enclosed_none none_free]; exact New.same ‹_›))
set_option maxHeartbeats 4000000 in
theorem bound_from_is {id : Int} {constant : Bool} (term : Term) : ∀ (depth : Nat) (d : Int) (_ : d = depth) (x : Value) (state : State), Held state.objects term x →
    Makes (key% "bound_from (Term, int, int, bool) -> Term") [x, .int d, .int id, .truth constant] state (term.enclosed id constant depth) := by
  induction term with
  | apply function argument ih jh =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    enclosing facts
    all_goals
      past ih depth d at_ f _ ?_
      past jh depth d at_ a _ ?_
      past apply_made (function := function.enclosed id constant depth) (argument := argument.enclosed id constant depth) _ ?_ ?_
      given_back
  | lambda domain body ih jh =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨b, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    enclosing facts
    all_goals
      past ih depth d at_ f _ ?_
      past jh (depth + 1) _ (by omega) a _ ?_
      past lambda_made (domain := domain.enclosed id constant depth) (body := body.enclosed id constant (depth + 1)) b _ ?_ ?_
      given_back
  | pi domain body ih jh =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨b, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    enclosing facts
    all_goals
      past ih depth d at_ f _ ?_
      past jh (depth + 1) _ (by omega) a _ ?_
      past pi_made (domain := domain.enclosed id constant depth) (body := body.enclosed id constant (depth + 1)) b _ ?_ ?_
      given_back
  | letIn type value body ih jh kh =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨b, f, a, c, rfl, hf, ha, hc⟩, facts⟩ := hx.read
    enclosing facts
    all_goals
      past ih depth d at_ f _ ?_
      past jh depth d at_ a _ ?_
      past kh (depth + 1) _ (by omega) c _ ?_
      past let_in_made (type := type.enclosed id constant depth) (value := value.enclosed id constant depth) (body := body.enclosed id constant (depth + 1)) b _ ?_ ?_ ?_
      given_back
  | projection owner field of ih =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    enclosing facts
    all_goals
      past ih depth d at_ a _ ?_
      past projection_made (owner := owner) (of := of.enclosed id constant depth) field _ ?_ ?_
      given_back
  | free held =>
    intro depth d at_ x state hx
    obtain ⟨_, rfl, facts⟩ := hx.read
    enclosing facts
    all_goals subst at_
    all_goals refine ⟨fun same => ⟨fun taken => ?_, fun left => ?_⟩, fun differs => ?_⟩
    all_goals first
      | exact Bool.noConfusion ((‹constant = false›).symm.trans ‹constant = true›)
      | (rw [show (Term.free held).enclosed id constant depth = Term.free held by simp [Term.enclosed, *]]; exact New.same hx)
      | (rw [show (Term.free held).enclosed id constant depth = .bound depth by simp [Term.enclosed, *]]
         past bound_made _ _
         given_back)
  | constant held levels =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨name, list, rfl, items⟩, facts⟩ := hx.read
    enclosing facts
    all_goals subst at_
    all_goals refine ⟨fun same => ⟨fun taken => ?_, fun left => ?_⟩, fun differs => ?_⟩
    all_goals first
      | exact Bool.noConfusion ((‹constant = false›).symm.trans ‹constant = true›)
      | (rw [show (Term.constant held levels).enclosed id constant depth = Term.constant held levels by simp [Term.enclosed, *]]; exact New.same hx)
      | (rw [show (Term.constant held levels).enclosed id constant depth = .bound depth by simp [Term.enclosed, *]]
         past bound_made _ _
         given_back)
  | large limbs =>
    intro depth d at_ x state hx
    obtain ⟨_, ⟨number, word, list, rfl, items⟩, facts⟩ := hx.read
    enclosing facts
    all_goals exact New.same hx
  | _ =>
    intro depth d at_ x state hx
    obtain ⟨_, rfl, facts⟩ := hx.read
    enclosing facts
    all_goals exact New.same hx
rests_on placed_all_is
rests_on bound_from_is
end Language.Kernel
