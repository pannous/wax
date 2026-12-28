/- What opens and closes a binder: values put in a body, a function type after its arguments, a free variable made a binder's. -/
import leveled
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- `instantiated` puts a closed value for the variable of a body's binder. -/
theorem instantiated_is {body value : Term} {b v : Value} (state : State) (closed : value.loose = 0) (hb : Held state.objects body b) (hv : Held state.objects value v) :
    Makes (key% "instantiated (Term, Term) -> Term") [b, v] state (body.placed [value] 0) := by
  obtain ⟨_, _, facts⟩ := hv.read
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [facts, closed, ↓(above _ _).calls]
  past placed_all_is (values := [value]) body 0 0 rfl b _ ?_ ⟨_, [v], rfl, by simp, rfl, fun
    | 0, _, is => ⟨v, rfl, by cases is; exact hv.later _⟩⟩
  given_back

/-- `instantiated_all` puts closed values for the variables of several binders, the outermost first. -/
theorem instantiated_all_is {body : Term} {values : List Term} {b list : Value} (state : State) (closed : ∀ value ∈ values, value.loose = 0) (hb : Held state.objects body b) (hv : AllHeld state.objects values list) :
    Makes (key% "instantiated_all (Term, list<Term>) -> Term") [b, list] state (body.placed values 0) := by
  obtain ⟨address, items, rfl, there, long, each⟩ := id hv
  have none_loose (now : State) (same : now.objects = state.objects) := any_term (items := items) (value := id) (state := now) (test := key% "λ (fn λ, Term) -> bool" ∈ "instantiated_all (Term, list<Term>) -> Term") (held := []) (fun _ => false)
    ⟨address, rfl, by rw [same, List.map_id]; exact there⟩ (fun item inside more now' post same' => by
      obtain ⟨place, within, rfl⟩ := List.getElem_of_mem inside
      obtain ⟨_, at_, holds⟩ := each place values[place] (by simp [List.getElem?_eq_getElem (long ▸ within)])
      rw [List.getElem?_eq_getElem within] at at_
      cases at_
      obtain ⟨_, _, facts⟩ := (holds.later more).read
      rw [same] at same'
      refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
      body_does [facts, same', closed _ (List.getElem_mem (long ▸ within)), ↓(above _ _).calls]
      cases now'; cases same'; rfl)
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (none_loose _ (by rfl) _).mpr ?_
  body_does
  past placed_all_is (values := values) body 0 0 rfl b _ ?_ ?_
  given_back

/-- The body under this many of a function type's binders, or where they end. -/
def Term.under : Nat → Term → Term
  | count + 1, .pi _ body => body.under count
  | _, term => term
theorem body_under_there : exported.function (key% "body_under (Term, int) -> Term") = some (function% "body_under (Term, int) -> Term") := by known
theorem body_under_is (count : Nat) : ∀ (term : Term) (x : Value) (state : State), Held state.objects term x → Makes (key% "body_under (Term, int) -> Term") [x, .int count] state (term.under count) := by
  induction count with
  | zero =>
    intro term x state hx
    refine Calls.of_does (function := _) body_under_there rfl ?_
    body_does [↓(at_most _ _).calls]
    exact New.same (by cases term <;> exact hx)
  | succ count ih =>
    intro term x state hx
    refine Calls.of_does (function := _) body_under_there rfl ?_
    obtain ⟨_, shape, facts⟩ := hx.read
    have more : ¬ ((count : Int) + 1 ≤ 0) := by omega
    cases term with
    | pi domain body =>
      obtain ⟨binder, f, a, rfl, hf, ha⟩ := shape
      body_does [facts, more, ↓(at_most _ _).calls, ↓(subtracted _ _).calls]
      past ih body a _ ?_
      given_back
    | apply | projection =>
      obtain ⟨_, _, rfl, _, _⟩ := shape
      body_does [facts, more, ↓(at_most _ _).calls]
      exact New.same (by exact hx)
    | lambda =>
      obtain ⟨_, _, _, rfl, _, _⟩ := shape
      body_does [facts, more, ↓(at_most _ _).calls]
      exact New.same (by exact hx)
    | letIn =>
      obtain ⟨_, _, _, _, rfl, _, _, _⟩ := shape
      body_does [facts, more, ↓(at_most _ _).calls]
      exact New.same (by exact hx)
    | constant =>
      obtain ⟨_, _, rfl, _⟩ := shape
      body_does [facts, more, ↓(at_most _ _).calls]
      exact New.same (by exact hx)
    | large =>
      obtain ⟨_, _, rfl, _⟩ := shape
      body_does [facts, more, ↓(at_most _ _).calls]
      exact New.same (by exact hx)
    | _ =>
      subst shape
      body_does [facts, more, ↓(at_most _ _).calls]
      exact New.same (by exact hx)

/-- `after_arguments` is what a function type gives after its first arguments. -/
theorem after_arguments_is {callee : Term} {values : List Term} {c list : Value} (state : State) (closed : ∀ value ∈ values, value.loose = 0) (hc : Held state.objects callee c) (hv : AllHeld state.objects values list) :
    Makes (key% "after_arguments (Term, list<Term>) -> Term") [c, list] state ((callee.under values.length).placed values 0) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine (count_is hv _ (by rfl) _).mpr ?_
  body_does
  past body_under_is values.length callee c _ ?_
  past instantiated_all_is (body := callee.under values.length) (values := values) _ closed ?_ ?_
  given_back

/-- `abstracted` makes the free variable of this id the variable of a binder around the term. -/
theorem abstracted_is {term : Term} {x : Value} (id : Int) (state : State) (hx : Held state.objects term x) :
    Makes (key% "abstracted (Term, int) -> Term") [x, .int id] state (term.enclosed id false 0) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  past bound_from_is (id := id) (constant := false) term 0 0 rfl x _ ?_
  given_back

/-- The term with this one for the free variable of the id, wherever it stands. -/
def Term.replaced (id : Int) (value : Term) : Term → Term
  | .free held => if held = id then value else .free held
  | .apply a b => .apply (Term.replaced id value a) (Term.replaced id value b)
  | .lambda a b => .lambda (Term.replaced id value a) (Term.replaced id value b)
  | .pi a b => .pi (Term.replaced id value a) (Term.replaced id value b)
  | .letIn a b c => .letIn (Term.replaced id value a) (Term.replaced id value b) (Term.replaced id value c)
  | .projection owner field of => .projection owner field (Term.replaced id value of)
  | term => term
/-- Where no variable of the term is loose, making the free variable a binder's and then putting the value in replaces it. -/
theorem Term.replaced_so {id : Int} {value : Term} (term : Term) : ∀ depth, term.loose ≤ depth → (term.enclosed id false depth).placed [value] depth = Term.replaced id value term := by
  induction term with
  | free held => intro depth _; by_cases same : held = id <;> simp [Term.enclosed, Term.replaced, Term.placed, same]
  | _ => intro depth low; simp_all [Term.enclosed, Term.replaced, Term.placed, Term.loose] <;> grind

/-- `replaced_by` puts a closed value for a free variable of a term without a loose one. -/
theorem replaced_by_is {term value : Term} {x v : Value} (id : Int) (state : State) (whole : term.loose = 0) (closed : value.loose = 0) (hx : Held state.objects term x) (hv : Held state.objects value v) :
    Makes (key% "replaced_by (Term, int, Term) -> Term") [x, .int id, v] state (Term.replaced id value term) := by
  rw [← Term.replaced_so term 0 (by omega)]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  past abstracted_is (term := term) id _ ?_
  past instantiated_is (body := term.enclosed id false 0) (value := value) _ closed ?_ ?_
  given_back
rests_on with_levels_is
rests_on instantiated_is
rests_on instantiated_all_is
rests_on body_under_is
rests_on after_arguments_is
rests_on abstracted_is
rests_on replaced_by_is
end Language.Kernel
