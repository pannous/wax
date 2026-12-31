/- A term computed step by step until its head has none: the loop over beta, zeta and the eliminations, and that over definitions. -/
import computing
import kept_results
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World}

/-- What an elimination of these arguments comes to: nothing, or a term it computes to. -/
abbrev Eliminates (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {id : Int} {levels : List Level} {given : List Term} {x list : Value}, Stands world types s state.objects → state.globals = s.shared →
  Held (s.seen state.objects) (.constant id levels) x → AllHeld (s.seen state.objects) given list → Fit world types 0 (.constant id levels) → (∀ value ∈ given, Fit world types 0 value) →
  Calls (checking depth) (key% "eliminated (Checker, Term, list<Term>) -> Term?") [.object s.checker, x, list] state (Comes world types s state (Perhaps (Result world ((Term.constant id levels).applied given))))
/-- What a projection comes to: nothing, or a term it computes to. -/
abbrev Projects (world : World) (depth : Nat) : Prop := ∀ {types : List Term} {s : Site} {state : State} {owner field : Int} {of : Term} {x y : Value}, Stands world types s state.objects → state.globals = s.shared →
  Named (s.seen state.objects) owner x → Held (s.seen state.objects) of y → 0 < field → Fit world types 0 of →
  Calls (checking depth) (key% "field_of (Checker, Term, int, Term) -> Term?") [.object s.checker, x, .int field, y] state (Comes world types s state (Perhaps (Result world (.projection owner field of))))

theorem Fit.all_closed {values : List Term} {types : List Term} (h : ∀ value ∈ values, Fit world types 0 value) : ∀ value ∈ values, value.loose = 0 := fun value at_ => (h value at_).closed
theorem Fit.zeta {types : List Term} {type value body : Term} (h : Fit world types 0 (.letIn type value body)) : Fit world types 0 (body.placed [value] 0) := Fit.placed (by simpa using h.2.1) h.2.2
theorem Since.all {types types' : List Term} {s : Site} {objects after : List Object} (h : Since world types s objects types' after) {terms : List Term} (is : ∀ value ∈ terms, Fit world types 0 value) : ∀ value ∈ terms, Fit world types' 0 value := fun value at_ => h.fits (is value at_)

macro "computing% " name:str : term => `(variable% $name ∈ "computed_folded (Checker, Term) -> Term")
theorem list_empty {objects : List Object} {terms : List Term} {list : Value} (h : AllHeld objects terms list) (state : State) (sees : Sees objects state.objects) :
    Calls exported (key% "empty (list<Term>) -> bool") [list] state (Right fun value after => after = state ∧ value = .truth terms.isEmpty) := by
  obtain ⟨address, items, rfl, there, long, -⟩ := h
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (term_list_count _ (by exact sees there (by nofun)) _).mpr ?_
  straight [↓(same_ints _ _).calls]
  cases terms <;> cases items <;> simp_all
theorem computed_folded_is (depth : Nat) (eliminates : ∀ less, less < depth → Eliminates world less) (projects : ∀ less, less < depth → Projects world less)
    {types : List Term} {s : Site} {state : State} {term : Term} {x : Value} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "computed_folded (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Result world term)) := by
  refine Calls.right (function := function% "computed_folded (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  refine Meets.turns (fun now => ∃ types' objects v result, Since world types s state.objects types' objects ∧ now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.read (computing% "c") = some (.object s.checker) ∧ now.read (computing% "result") = some v ∧ Held (s.seen objects) result v ∧ Computes world types' term result) ?_ _ ⟨types, state.objects, x, term, .here h, rfl, rfl, rfl, by reads, by reads, hx, .here fits⟩
  rintro ⟨locals, _, _, _⟩ ⟨types1, objects1, v, result, since, rfl, rfl, rfl, c_is, result_is, hv, computes⟩
  turning [read_made, write_made, c_is, result_is]
  onward head_is result v _ (by exact hide_sees) hv
  rintro lead _ ⟨rfl, hl⟩
  turning [read_made, write_made, c_is, result_is]
  onward arguments_comes (by exact since.stands) hv
  rintro given _ ⟨types2, objects2, rfl, since2, all⟩
  have parts := result.heads (since2.fits computes.2)
  have apart := result.taken_apart
  have computes := computes.since since2
  have hl := hl.seen since2.sees
  have hv := hv.seen since2.sees
  have since := since.then since2
  obtain ⟨arguments, arguments_is⟩ : ∃ given, result.arguments = given := ⟨_, rfl⟩
  obtain ⟨leading, leads⟩ : ∃ head, result.head = head := ⟨_, rfl⟩
  rw [arguments_is] at all parts apart
  rw [leads] at hl parts apart
  clear arguments_is leads
  obtain ⟨shape, shaped, reads⟩ := hl.sight hide_sees
  have c_is : ∀ globals objects world, (State.mk locals globals objects world).read (computing% "c") = some (.object s.checker) := fun _ _ _ => c_is
  have result_is : ∀ globals objects world, (State.mk locals globals objects world).read (computing% "result") = some v := fun _ _ _ => result_is
  have ended : ∃ types', Since world types s state.objects types' objects2 ∧ Result world term types' (s.seen objects2) v := ⟨types2, since, result, hv, computes⟩
  have ended_computes := computes
  have computes : Computes world types2 term (leading.applied arguments) := apart ▸ computes
  have folded : ∀ {other}, Becomes world (typedBy types2) leading other → Fit world types2 0 other → other.Within (typedBy types2) leading → ¬ leading.Idle → Computes world types2 term (other.applied arguments) := fun equal fits within busy => computes.then ⟨equal.applied, .applied parts.2 fits, within.applied, fun idle => absurd idle.of_applied busy⟩
  cases leading
  case bound | free | sort | apply | pi | numeral | large | quoted =>
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
    turning [read_made, write_made, c_is, result_is, reads, ↓on_value_left, ↓on_rounds_left]
    exact ended
  case' letIn type value body =>
    obtain ⟨binder, a, b, d, rfl, _, hvalue, hbody⟩ := shaped
    turning [read_made, write_made, c_is, result_is, reads]
    onward instantiated_comes (by exact since.stands) (parts.1.2.1.closed) hbody hvalue
    rintro placed _ ⟨types3, objects3, rfl, since3, held⟩
    turning [read_made, write_made, c_is, result_is]
    onward apply_comes (by exact since3.stands) held (all.seen since3.sees)
    rintro next _ ⟨types4, objects4, rfl, since4, held⟩
    have since := (since.then since3).then since4
    have computes := (folded .zeta parts.1.zeta (fun id at_ => .named (by
      simp only [Term.frees, List.mem_append]
      rcases frees_placed_all at_ with at_ | ⟨_, among, at_⟩
      · exact .inr at_
      · exact .inl (.inr (List.mem_singleton.mp among ▸ at_)))) fun no => no).since (since3.then since4)
  case' lambda domain body =>
    obtain ⟨binder, a, b, rfl, _⟩ := shaped
    turning [read_made, write_made, c_is, result_is, reads]
    onward list_empty all _ (by exact hide_sees)
    rintro _ _ ⟨rfl, rfl⟩
    by_cases none : arguments.isEmpty
    · turning [read_made, write_made, c_is, result_is, none, ↓on_value_left, ↓on_rounds_left]
      exact ended
    turning [read_made, write_made, c_is, result_is, none]
    onward beta_comes (by exact since.stands) (Fit.all_closed parts.2) hl all
    rintro next _ ⟨types4, objects4, rfl, since4, held⟩
    have since := since.then since4
    have computes := (computes.then ⟨(beta_steps (Fit.all_closed parts.2)).becomes, .given_all parts.1 parts.2, fun _ at_ => .named ((beta_steps (Fit.all_closed parts.2)).frees at_), fun idle => absurd idle.of_applied fun no => no⟩).since since4
  case' constant id levels =>
    obtain ⟨name, list, rfl, listed⟩ := shaped
    turning [read_made, write_made, c_is, result_is, reads]
    onward eliminates depth (by omega) (by exact since.stands) shares hl all parts.1 parts.2
    rintro found _ ⟨types4, objects4, rfl, since4, rfl | ⟨⟨address, rfl⟩, next, held, onwards⟩⟩
    · turning [read_made, write_made, c_is, result_is, ↓term_absent.calls, ↓on_value_left, ↓on_rounds_left]
      exact ⟨_, since.then since4, result, hv.seen since4.sees, ended_computes.since since4⟩
    turning [read_made, write_made, c_is, result_is, ↓(term_there _).calls]
    have since := since.then since4
    have computes := (computes.since since4).then onwards
  case' projection owner field of =>
    obtain ⟨a, b, rfl, howner, hof⟩ := shaped
    turning [read_made, write_made, c_is, result_is, reads]
    onward projects depth (by omega) (by exact since.stands) shares howner hof parts.1.1 parts.1.2
    rintro found _ ⟨types3, objects3, rfl, since3, rfl | ⟨⟨address, rfl⟩, next, held, onwards⟩⟩
    · turning [read_made, write_made, c_is, result_is, ↓term_absent.calls, ↓on_value_left, ↓on_rounds_left]
      exact ⟨_, since.then since3, result, hv.seen since3.sees, ended_computes.since since3⟩
    turning [read_made, write_made, c_is, result_is, ↓(term_there _).calls]
    onward apply_comes (by exact since3.stands) held (all.seen since3.sees)
    rintro next _ ⟨types4, objects4, rfl, since4, held⟩
    have since := (since.then since3).then since4
    have computes := ((computes.since since3).then ⟨onwards.1.applied, .applied (fun value at_ => since3.fits (parts.2 value at_)) onwards.2, onwards.3.applied, fun idle => absurd idle.of_applied fun no => no⟩).since since4
  all_goals
    turning [read_made, write_made, c_is, result_is]
    onward stepped_comes _ (by exact since4.stands)
    rintro _ _ ⟨types5, objects5, rfl, since5, -⟩
    turning [read_made, write_made, c_is, result_is]
    exact ⟨types5, objects5, since.then since5, rfl, _, held.seen since5.sees, computes.since since5⟩
rests_on computed_folded_is

macro "wholly% " name:str : term => `(variable% $name ∈ "computed (Checker, Term) -> Term")
/-- A term computed until neither a step nor a definition is left at its head. -/
theorem computed_is (depth : Nat) (whole : world.Whole) (eliminates : ∀ less, less < depth → Eliminates world less) (projects : ∀ less, less < depth → Projects world less)
    (fired : ∀ less, less < depth → Step (key% "shortcut_fired (Checker, Term) -> Term?") world less)
    {types : List Term} {s : Site} {state : State} {term : Term} {x : Value} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "computed (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Result world term)) := by
  refine Calls.right (function := function% "computed (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  obtain ⟨shape, -, reads⟩ := hx.sight hide_sees
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  cases free : term.holdsFree
  case' false =>
    straight [reads, free, fields, Site.fields, List.lookup, ↓(inverted _).calls]
    onward remembered_comes depth (by exact h) h.checking.heads hx
    rintro found _ ⟨types1, objects1, rfl, since, rfl | ⟨⟨address, rfl⟩, result, held, computes⟩⟩
    case' inr =>
      straight [↓(term_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls]
      exact ⟨types1, since, result, held, computes.since since⟩
    straight [↓(term_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
  case' true =>
    straight [reads, free, ↓(inverted _).calls]
    have since := Since.here h
  all_goals
    onward computed_folded_is depth (fun less low => eliminates less (by omega)) (fun less low => projects less (by omega)) (by exact since.stands) shares (hx.seen since.sees) (since.fits fits)
    rintro first _ ⟨types2, objects2, rfl, since2, result, held, computes⟩
    have since := since.then since2
    straight []
    refine Meets.turns (fun now => ∃ types' objects v result, Since world types s state.objects types' objects ∧ now.objects = objects ∧ now.globals = state.globals ∧ now.world = state.world ∧
      now.read (wholly% "c") = some (.object s.checker) ∧ now.read (wholly% "t") = some x ∧ now.read (wholly% "kept") = some (.truth (!term.holdsFree)) ∧ now.read (wholly% "result") = some v ∧ Held (s.seen objects) result v ∧ Computes world types' term result) ?_ _
      ⟨types2, objects2, first, result, since, rfl, rfl, rfl, by reads, by reads, by reads [free], by reads, held, computes⟩
    rintro ⟨locals, _, _, _⟩ ⟨types3, objects3, v, reached, since, rfl, rfl, rfl, c_is, t_is, kept_is, result_is, hv, computes⟩
    replace c_is : ∀ globals objects world, (State.mk locals globals objects world).read (wholly% "c") = some (.object s.checker) := fun _ _ _ => c_is
    replace t_is : ∀ globals objects world, (State.mk locals globals objects world).read (wholly% "t") = some x := fun _ _ _ => t_is
    replace kept_is : ∀ globals objects world, (State.mk locals globals objects world).read (wholly% "kept") = some (.truth (!term.holdsFree)) := fun _ _ _ => kept_is
    replace result_is : ∀ globals objects world, (State.mk locals globals objects world).read (wholly% "result") = some v := fun _ _ _ => result_is
    turning [c_is, result_is]
    onward unfolded_is depth whole (fun less low => fired less (by omega)) (by exact since.stands) shares hv (computes.2)
    rintro found _ ⟨types4, objects4, rfl, since4, rfl | ⟨⟨address, rfl⟩, next, held, onwards⟩⟩
    · obtain ⟨steps, budget, depth_, fields⟩ := since4.stands.reads
      turning [read_made, write_made, c_is, t_is, kept_is, result_is, free, fields, Site.fields, List.lookup, ↓term_absent.calls, ↓on_value_left, ↓on_rounds_left]
      have since := since.then since4
      have computes := computes.since since4
      have hv := hv.seen since4.sees
      first
        | exact ⟨types4, since, reached, hv, computes⟩
        | onward head_kept depth (by exact since4.stands) (hx.seen since.sees) hv computes
          rintro _ _ ⟨types5, objects5, rfl, since5, -⟩
          turning [read_made, write_made, result_is]
          exact ⟨types5, since.then since5, reached, hv.seen since5.sees, computes.since since5⟩
    · turning [read_made, write_made, c_is, result_is, ↓(term_there _).calls]
      onward computed_folded_is depth (fun less low => eliminates less (by omega)) (fun less low => projects less (by omega)) (by exact since4.stands) shares held onwards.2
      rintro again _ ⟨types5, objects5, rfl, since5, result, held, last⟩
      turning [read_made, write_made, c_is, t_is, kept_is, result_is]
      exact ⟨types5, objects5, (since.then since4).then since5, rfl, result, held, (((computes.since since4).then onwards).since since5).then last⟩
rests_on computed_is
end Language.Kernel
