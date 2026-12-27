/- A free variable computes to itself: the kernel's `computed` leaves it as it is. -/
import unfolding
import beside
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {key : Int}

/-- This variable, as it is held. -/
def IsFree (key : Int) (_ : List Term) (objects : List Object) (value : Value) : Prop := Held objects (.free key) value

theorem unfolded_free (depth : Nat) {state : State} {x : Value} (hx : Held (s.seen state.objects) (.free key) x) :
    Calls (checking depth) (key% "unfolded (Checker, Term) -> Term?") [.object s.checker, x] state (Right fun value after => after = state ∧ value = .nothing) := by
  refine Calls.right (function := function% "unfolded (Checker, Term) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward head_is (.free key) x _ (by exact hide_sees) hx
  rintro lead _ ⟨rfl, hl⟩
  obtain ⟨shape, shaped, reads⟩ := (show Held _ (.free key) _ from hl).sight hide_sees
  simp only [Shaped] at shaped
  subst shaped
  straight [reads]
theorem computed_folded_free (depth : Nat) {state : State} {x : Value} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) (.free key) x) :
    Calls (checking depth) (key% "computed_folded (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (IsFree key)) := by
  refine Calls.right (function := function% "computed_folded (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine Meets.turns (fun now => ∃ types' objects v, Since world types s state.objects types' objects ∧ now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (computing% "c") = some (.object s.checker) ∧ now.read (computing% "result") = some v ∧ Held (s.seen objects) (.free key) v) ?_ _ ⟨types, state.objects, x, .here h, rfl, rfl, rfl, by reads, by reads, hx⟩
  rintro ⟨locals, _, _, _⟩ ⟨types1, objects1, v, since, rfl, rfl, rfl, c_is, result_is, hv⟩
  turning [read_made, write_made, c_is, result_is]
  onward head_is (.free key) v _ (by exact hide_sees) hv
  rintro lead _ ⟨rfl, hl⟩
  turning [read_made, write_made, c_is, result_is]
  onward arguments_comes (by exact since.stands) hv
  rintro given _ ⟨types2, objects2, rfl, since2, all⟩
  obtain ⟨shape, shaped, reads⟩ := (show Held _ (.free key) _ from hl.seen since2.sees).sight hide_sees
  simp only [Shaped] at shaped
  subst shaped
  have result_is : ∀ globals objects world, (State.mk locals globals objects world).read (computing% "result") = some v := fun _ _ _ => result_is
  turning [read_made, write_made, result_is, reads, ↓on_value_left, ↓on_rounds_left]
  exact ⟨types2, since.then since2, hv.seen since2.sees⟩
/-- A free variable computes to itself. -/
theorem computed_free (depth : Nat) {state : State} {x : Value} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) (.free key) x) :
    Calls (checking depth) (key% "computed (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (IsFree key)) := by
  refine Calls.right (function := function% "computed (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  obtain ⟨shape, -, reads⟩ := hx.sight hide_sees
  have free : (Term.free key).holdsFree = true := rfl
  straight [reads, free, ↓(inverted _).calls]
  onward computed_folded_free depth (by exact h) hx
  rintro first _ ⟨types2, objects2, rfl, since2, held⟩
  straight []
  refine Meets.turns (fun now => ∃ types' objects v, Since world types s state.objects types' objects ∧ now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (wholly% "c") = some (.object s.checker) ∧ now.read (wholly% "kept") = some (.truth false) ∧ now.read (wholly% "result") = some v ∧ Held (s.seen objects) (.free key) v) ?_ _
    ⟨types2, objects2, first, since2, rfl, rfl, rfl, by reads, by reads, by reads, held⟩
  rintro ⟨locals, _, _, _⟩ ⟨types3, objects3, v, since, rfl, rfl, rfl, c_is, kept_is, result_is, hv⟩
  replace kept_is : ∀ globals objects world, (State.mk locals globals objects world).read (wholly% "kept") = some (.truth false) := fun _ _ _ => kept_is
  replace result_is : ∀ globals objects world, (State.mk locals globals objects world).read (wholly% "result") = some v := fun _ _ _ => result_is
  turning [c_is, result_is]
  onward unfolded_free depth hv
  rintro found _ ⟨rfl, rfl⟩
  turning [read_made, write_made, kept_is, result_is, ↓term_absent.calls, ↓on_value_left, ↓on_rounds_left]
  exact ⟨types3, since, hv⟩
/-- What a term computes to; a free variable stays as it is. -/
def Settles (world : World) (term : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ result, Held objects result value ∧ Computes world types term result ∧ ∀ key, term = .free key → result = .free key
theorem Beside.computed_still {held : List (Nat × Object)} {depth : Nat} {state : State} {term : Term} {x : Value} (h : Beside world types s held state.objects) (kernel : Kernel world depth) (shares : state.globals = s.shared)
    (hx : Held ((s.by held).seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "computed (Checker, Term) -> Term") [.object s.checker, x] state (ComesBeside world types s held state (Settles world term)) := by
  by_cases free : ∃ key, term = .free key
  · obtain ⟨key, rfl⟩ := free
    refine h.goes fun places stands sees => (computed_free (s := s.with places) depth stands (hx.seen sees)).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types', objects', rfl, since, held⟩ := given
    exact ⟨types', objects', rfl, since, _, held, .here (since.fits fits), fun _ is => is⟩
  · refine h.goes fun places stands sees => (kernel.computed (s := s.with places) stands shares (hx.seen sees) fits).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
    obtain ⟨types', objects', rfl, since, result, held, computes⟩ := given
    exact ⟨types', objects', rfl, since, result, held, computes, fun key is => absurd ⟨key, is⟩ free⟩
rests_on Beside.computed_still
end Language.Kernel
