/- Two terms of one shape whose parts are equal, as the kernel compares them. -/
import endings
import matching
import expanding
import lasting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site}
optional_words comparer "Comparer"

/-- What a comparison of two terms comes to where the checker stands: yes only where the rules make them equal. -/
abbrev Compares (key : String) (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {one other : Term} {x y : Value}, Stands world types s state.objects → state.globals = s.shared →
  Held (s.seen state.objects) one x → Held (s.seen state.objects) other y → Fit world types 0 one → Fit world types 0 other →
  Calls (checking depth) key [.object s.checker, x, y, .nothing] state (Comes world types s state (Equals world one other))
theorem Equals.no {one other : Term} {objects : List Object} : Equals world one other types objects (.truth false) := ⟨false, rfl, by nofun⟩
theorem Since.no {one other : Term} {state : State} {types' : List Term} {objects : List Object} (since : Since world types s state.objects types' objects) :
    ∃ types'', Since world types s state.objects types'' objects ∧ Equals world one other types'' (s.seen objects) (.truth false) := ⟨types', since, .no⟩

theorem terms_equal_comes (depth : Nat) (less : Below world depth) : Compares (key% "terms_equal (Checker, Term, Term, Comparer?) -> bool") world depth := by
  intro types s state one other x y h shares hx hy fits fits'
  refine Calls.right (function := function% "terms_equal (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓comparer_absent.calls]
  onward (less depth (by omega)).equal (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (by exact hy) fits fits'
  rintro _ _ ⟨types1, objects1, rfl, since, is⟩
  straight []
  exact ⟨types1, since, is⟩
theorem levels_matched_is (depth : Nat) (a b : Level) (state : State) : Calls (checking depth) (key% "levels_matched (Level, Level, Comparer?) -> bool") [a.held, b.held, .nothing] state (Right (Yes (a.Same b) state)) := by
  refine Calls.right (function := function% "levels_matched (Level, Level, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓comparer_absent.calls]
  onward levels_equal_is depth a b _
  rintro _ _ ⟨yes, more, rfl, rfl, means⟩
  straight []
  exact ⟨yes, more, rfl, rfl, means⟩
theorem domain_entered_is (value : Value) : Gives exported (key% "domain_entered (Term, Comparer?) -> Term") [value, .nothing] value := by word_does [↓comparer_absent.calls]

/-! ### A binder's body read with a new variable -/

/-- The variable is new: no term known before names it. -/
theorem Checking.fresh {type : Term} {objects : List Object} (h : Checking world types s objects) (fits : Fit world types 0 type) {terms : List Term} (all : ∀ term ∈ terms, term.Known types) : Fresh (typedBy (types ++ [type])) (types.length + 1) type terms := by
  have known {term : Term} (is : term.Known types) {other : Int} (reached : Reached (typedBy (types ++ [type])) term other) : ∃ held, typedBy types other = some held := by
    induction reached with
    | named at_ => exact is _ at_
    | typed _ there at_ before =>
      obtain ⟨held, held_is⟩ := before
      cases (typedBy_later types [type] held_is).symm.trans there
      rw [typedBy, ite_eq_left (typedBy_cut held_is).1] at held_is
      obtain ⟨held', is'⟩ := (h.supposed.2 _ _ held_is).known _ at_
      refine ⟨held', ?_⟩
      exact (List.take_append_drop _ types) ▸ typedBy_later _ (types.drop _) is'
  refine ⟨fun term among other reached => ?_⟩
  obtain ⟨held, held_is⟩ := known (List.forall_mem_cons.mpr ⟨fits.known, all⟩ term among) reached
  exact ⟨by have := (typedBy_cut held_is).2; omega, held, typedBy_later _ _ held_is⟩
theorem typedBy_last {type : Term} : typedBy (types ++ [type]) (types.length + 1) = some type := by
  rw [typedBy, ite_eq_left (by omega), show ((types.length : Int) + 1 - 1).toNat = types.length by omega]; simp
/-- A new variable, as the kernel makes it, where the checker stands. -/
theorem hypothesis_varies {type : Term} {x : Value} (binder : String) {state : State} (h : Stands world types s state.objects) (held : Held (s.seen state.objects) type x) (fits : Fit world types 0 type) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object s.checker, .text binder, x] state (Comes world types s state fun types' objects value =>
      ∃ id, typedBy types id = none ∧ Varies objects id value ∧ Fit world types' 0 (.free id) ∧ typedBy types' id = some type ∧ ∀ terms : List Term, (∀ term ∈ terms, term.Known types) → Fresh (typedBy types') id type terms) := by
  refine (hypothesis_is binder state h.checking held fits).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨grown, next, made⟩ := given
  exact ⟨types ++ [type], after.objects, grown.after, .of (more := [type]) h grown (by simp [Site.owned]) rfl next, _, by simp [typedBy], made, ⟨type, typedBy_last⟩, typedBy_last, fun _ all => h.checking.fresh fits all⟩
/-- A new variable, where the checker stands. -/
theorem hypothesis_comes {type : Term} {x : Value} (binder : String) {state : State} (h : Stands world types s state.objects) (held : Held (s.seen state.objects) type x) (fits : Fit world types 0 type) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object s.checker, .text binder, x] state (Comes world types s state fun types' objects value =>
      ∃ id, Held objects (.free id) value ∧ Fit world types' 0 (.free id) ∧ typedBy types' id = some type ∧ ∀ terms : List Term, (∀ term ∈ terms, term.Known types) → Fresh (typedBy types') id type terms) := by
  refine (hypothesis_varies binder h held fits).then fun outcome after given => ?_
  cases outcome <;> first | exact given.elim | trivial | skip
  obtain ⟨types', objects, is, since, id, -, varies, rest⟩ := given
  exact ⟨types', objects, is, since, id, varies.held, rest⟩
/-- What the comparison of two binders comes to. -/
def Bound (world : World) (domain body domain' body' : Term) (types : List Term) (_ : List Object) (value : Value) : Prop := ∃ yes, value = .truth yes ∧ (yes = true → Equal world (typedBy types) domain domain' ∧
  ∃ id, Fresh (typedBy types) id domain [body, body'] ∧ Equal world ((typedBy types).with id domain) (body.read id) (body'.read id))
theorem bodies_equal_comes (depth : Nat) (less : Below world depth) {domain body domain' body' : Term} {x y u v : Value} (binder : String) {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (hx : Held (s.seen state.objects) domain x) (hy : Held (s.seen state.objects) body y) (hu : Held (s.seen state.objects) domain' u) (hv : Held (s.seen state.objects) body' v)
    (fx : Fit world types 0 domain) (fy : Fit world types 1 body) (fu : Fit world types 0 domain') (fv : Fit world types 1 body') :
    Calls (checking depth) (key% "bodies_equal (Checker, text, Term, Term, Term, Term, Comparer?) -> bool") [.object s.checker, .text binder, x, y, u, v, .nothing] state (Comes world types s state (Bound world domain body domain' body')) := by
  refine Calls.right (function := function% "bodies_equal (Checker, text, Term, Term, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward terms_equal_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) (by exact hu) fx fu
  rintro _ _ ⟨types1, objects1, rfl, since1, yes, rfl, domains⟩
  straight [↓(inverted _).calls, ↓(domain_entered_is _).calls]
  refine ⟨fun _ => ⟨types1, since1, false, rfl, by nofun⟩, fun is => ?_⟩
  have domains := domains is
  onward hypothesis_comes binder (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hx.seen since1.sees) (since1.fits fx)
  rintro variable_ _ ⟨types2, objects2, rfl, since2, id, held, free, known, fresh⟩
  have since := since1.then since2
  have fresh := fresh [body, body'] (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> exact (since1.fits ‹_›).known)
  straight []
  onward instantiated_comes (state := State.mk _ _ _ _) (by exact since2.stands) rfl (by exact hy.seen since.sees) (by exact held)
  rintro one _ ⟨types3, objects3, rfl, since3, held3⟩
  straight []
  onward instantiated_comes (state := State.mk _ _ _ _) (by exact since3.stands) rfl (by exact hv.seen (since.then since3).sees) (by exact held.seen since3.sees)
  rintro other _ ⟨types4, objects4, rfl, since4, held4⟩
  have opened {body : Term} (fits : Fit world types 1 body) : Fit world types4 0 (body.read id) := Fit.placed (values := [.free id]) (by simpa using (since3.then since4).fits free) (by simpa using ((since.then since3).then since4).fits fits)
  straight []
  ending terms_equal_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) (by exact held3.seen since4.sees) (by exact held4) (opened fy) (opened fv)
  rintro _ _ ⟨types5, objects5, rfl, since5, yes, rfl, bodies⟩
  have last := (since3.then since4).then since5
  exact ⟨types5, _, rfl, since.then last, yes, rfl, fun is => ⟨(since2.then last).later domains, id, fresh.later last.extends, (Hypotheses.with_known (last.extends known)).symm ▸ bodies is⟩⟩

/-! ### Two terms of one shape -/

/-- Equal heads given equal arguments. -/
theorem AllEqual.whole {one other : Term} (heads : Equal world (typedBy types) one.head other.head) (all : AllEqual world types one.arguments other.arguments) : Equal world (typedBy types) one other := by
  have := all.applied heads
  rwa [one.taken_apart, other.taken_apart] at this
theorem alike_comes (depth : Nat) : Below world depth → Compares (key% "alike (Checker, Term, Term, Comparer?) -> bool") world depth := by
  induction depth with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Calls.right (function := function% "alike (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun _ is => absurd is (by omega)
  | succ depth again =>
    intro less types s state one other x y h shares hx hy fits fits'
    have none : Since world types s state.objects types state.objects := .here h
    have less : Below world depth := less.under (by omega)
    refine Calls.right (function := function% "alike (Checker, Term, Term, Comparer?) -> bool") (by known) (by known) (by rfl) fun before is => ?_
    obtain rfl : before = depth := by omega
    obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
    obtain ⟨shape', shaped', reads'⟩ := hy.sight hide_sees
    have mismatch := none.no (one := one) (other := other)
    cases one <;> simp only [Shaped] at shaped
    case bound | letIn | large =>
      first
        | subst shaped
        | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
        | obtain ⟨_, _, rfl, _⟩ := shaped
      straight [reads]
      exact mismatch
    all_goals
      first
        | subst shaped
        | obtain ⟨name, list, rfl, there⟩ := shaped
        | obtain ⟨a, b, rfl, ha, hb⟩ := shaped
        | obtain ⟨binder, a, b, rfl, ha, hb⟩ := shaped
    all_goals
      cases other <;> simp only [Shaped] at shaped'
      all_goals
        first
          | subst shaped'
          | obtain ⟨name', list', rfl, there'⟩ := shaped'
          | obtain ⟨c, d, rfl, hc, hd⟩ := shaped'
          | obtain ⟨binder', c, d, rfl, hc, hd⟩ := shaped'
          | obtain ⟨_, _, _, _, rfl, _⟩ := shaped'
      all_goals try (straight [reads, reads']; exact mismatch)
    case free.free id id' =>
      straight [reads, reads', ↓(same_ints _ _).calls]
      exact ⟨types, none, _, rfl, fun is => by rw [of_decide_eq_true is]; exact .here _⟩
    case numeral.numeral value value' =>
      straight [reads, reads', ↓(same_ints _ _).calls]
      exact ⟨types, none, _, rfl, fun is => by rw [of_decide_eq_true is]; exact .here _⟩
    case quoted.quoted value value' =>
      straight [reads, reads', ↓(same_texts _ _).calls]
      exact ⟨types, none, _, rfl, fun is => by rw [of_decide_eq_true is]; exact .here _⟩
    case sort.sort level level' =>
      straight [reads, reads']
      ending levels_matched_is _ _ _ _
      rintro _ _ ⟨yes, more, rfl, rfl, means⟩
      exact ⟨types, _, rfl, h.beside more, yes, rfl, fun is => .sort (means is)⟩
    case constant.constant id levels id' levels' =>
      straight [reads, reads', ↓(same_ints _ _).calls]
      refine ⟨fun same => ?_, fun _ => mismatch⟩
      onward levels_paired before (as := levels) (bs := levels') (State.mk _ _ _ _) ⟨_, rfl, by exact hide_sees there (by nofun)⟩ ⟨_, rfl, by exact hide_sees there' (by nofun)⟩ (fun less a b now => by
        refine Calls.right (function := _) (by known) (by known) (by rfl) fun last _ => ?_
        straight []
        ending levels_matched_is _ _ _ _
        rintro _ _ ⟨yes, more, rfl, rfl, means⟩
        exact ⟨yes, more, rfl, rfl, means⟩)
      rintro _ _ ⟨yes, more, rfl, rfl, means⟩
      exact ⟨types, _, rfl, h.beside more, yes, rfl, fun is => by rw [same]; exact .constant (means is).1 (means is).2⟩
    case lambda.lambda domain body domain' body' =>
      straight [reads, reads']
      ending bodies_equal_comes before less binder (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact ha) (by exact hb) (by exact hc) (by exact hd) fits.1 fits.2 fits'.1 fits'.2
      rintro _ _ ⟨types1, objects1, rfl, since, yes, rfl, means⟩
      exact ⟨types1, _, rfl, since, yes, rfl, fun is => let ⟨domains, _, fresh, bodies⟩ := means is; .lambda domains fresh bodies⟩
    case pi.pi domain body domain' body' =>
      straight [reads, reads']
      ending bodies_equal_comes before less binder (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact ha) (by exact hb) (by exact hc) (by exact hd) fits.1 fits.2 fits'.1 fits'.2
      rintro _ _ ⟨types1, objects1, rfl, since, yes, rfl, means⟩
      exact ⟨types1, _, rfl, since, yes, rfl, fun is => let ⟨domains, _, fresh, bodies⟩ := means is; .pi domains fresh bodies⟩
    case projection.projection owner field of owner' field' of' =>
      straight [reads, reads', ↓(same_ints _ _).calls]
      refine ⟨fun same => ?_, fun _ => mismatch⟩
      ending terms_equal_comes before less (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact there.2) (by exact there'.2) fits.2 fits'.2
      rintro _ _ ⟨types1, objects1, rfl, since, yes, rfl, means⟩
      exact ⟨types1, _, rfl, since, yes, rfl, fun is => by rw [same]; exact .projection (means is)⟩
    case apply.apply function argument function' argument' =>
      generalize whole : Term.apply function argument = one at *
      generalize whole' : Term.apply function' argument' = other at *
      straight [reads, reads']
      onward head_is one x (State.mk _ _ _ _) (by exact hide_sees) hx
      rintro lead _ ⟨rfl, hl⟩
      straight []
      onward head_is other y (State.mk _ _ _ _) (by exact hide_sees) hy
      rintro lead' _ ⟨rfl, hl'⟩
      straight []
      onward again less (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hl) (by exact hl') (one.heads fits).1 (other.heads fits').1
      rintro _ _ ⟨types1, objects1, rfl, since1, yes, rfl, heads⟩
      straight []
      refine ⟨fun is => ?_, fun _ => since1.no⟩
      have heads := heads is
      onward arguments_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hx.seen since1.sees)
      rintro given _ ⟨types2, objects2, rfl, since2, all⟩
      straight []
      onward arguments_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by exact hy.seen (since1.then since2).sees)
      rintro given' _ ⟨types3, objects3, rfl, since3, all'⟩
      have since := (since1.then since2).then since3
      straight []
      onward pairwise_terms before (state := State.mk _ _ _ _) (by exact since.stands) (by exact all.seen since3.sees) (by exact all') (by
        intro less_ under types' now a b u v now_since same at_ at_' hu hv
        obtain ⟨locals, _, _, _⟩ := now
        refine Calls.right (function := _) (by known) (by known) (by rfl) fun last _ => ?_
        straight []
        refine Calls.ends_so (terms_equal_comes last (less.under (by omega)) (state := State.mk _ _ _ _) (by exact now_since.stands) (by exact same.trans shares) (by exact hu) (by exact hv)
          (now_since.fits (since.fits ((one.heads fits).2 a at_))) (now_since.fits (since.fits ((other.heads fits').2 b at_')))) ?_
        rintro _ _ ⟨types'', objects, rfl, next, is⟩
        exact ⟨types'', _, rfl, next, is⟩)
      rintro _ _ ⟨types4, objects4, rfl, since4, yes, rfl, means⟩
      exact ⟨types4, _, rfl, since.then since4, yes, rfl, fun is => (means is).whole (((since2.then since3).then since4).later heads)⟩
rests_on alike_comes
end Language.Kernel
