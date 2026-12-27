/- A constant applied to arguments, taken one step: a recursor, a quotient's way out or a text row. -/
import iota
import texting
import unfolding
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

macro "quotienting% " name:str : term => `(Value.case (case% $name) [])
theorem same_parts (a b : String) : Gives exported (key% "== (QuotientPart, QuotientPart) -> bool") [.case a [], .case b []] (.truth (a = b)) := by
  have equal : Gives exported (key% "equals (QuotientPart, QuotientPart) -> bool") [.case a [], .case b []] (.truth (a = b)) := by word_does []
  word_does [↓equal.calls]
theorem lift_major : Gives exported (key% "quotient_major (QuotientPart) -> int") [quotienting% "Lift"] (.int 6) := by word_does [↓(same_parts _ _).calls]
theorem induct_major : Gives exported (key% "quotient_major (QuotientPart) -> int") [quotienting% "Induct"] (.int 5) := by word_does [↓(same_parts _ _).calls]
/-- The other parts of a quotient never compute. -/
theorem quotient_stays (depth : Nat) {part : String} {x y : Value} {state : State} (a : part ≠ case% "Lift") (b : part ≠ case% "Induct") :
    Calls (checking depth) (key% "quotient_step (Checker, QuotientPart, list<Term>) -> Term?") [y, .case part [], x] state (Right fun value after => after = state ∧ value = .nothing) := by
  have major : Gives exported (key% "quotient_major (QuotientPart) -> int") [.case part []] (.int 0) := by word_does [↓(same_parts _ _).calls, a, b]
  refine Calls.right (function := function% "quotient_step (Checker, QuotientPart, list<Term>) -> Term?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓major.calls, ↓(same_ints _ _).calls]

theorem eliminated_is (depth : Nat) (whole : world.Whole) (less : Below world depth) (computed : ∀ less, less < depth → CaseComputed world less) (standing : ∀ less, less < depth → CaseStanding world less) : Eliminates world depth := by
  intro types s state id levels given x list h shares hx hg fits all
  refine Calls.right (function := function% "eliminated (Checker, Term, list<Term>) -> Term?") (by known) (by known) (by rfl) fun depth is => ?_
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  have ids := fun locals => constant_id_is (State.mk locals state.globals state.objects state.world) hide_sees hx
  straight [fields, Site.fields, List.lookup]
  onward ids _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward declared_at_founds depth id _ (by exact hide_sees) h.tells
  rintro d _ ⟨rfl, rfl | ⟨declared, known, says, -⟩⟩
  · straight [↓declaration_absent.calls]
    exact ⟨types, .here h, .inl rfl⟩
  obtain ⟨names, type, kind⟩ := declared
  have says' := says
  obtain ⟨at_, name', names', type', kind', rfl, there, listed', -, kinded⟩ := says'
  have long := fits _ known
  straight [↓(declaration_there _).calls]
  cases naming : s.named
  case' none =>
    straight [fields, Site.fields, List.lookup, naming, ↓(noted_missing (.inl ⟨rfl, rfl⟩)).calls, ↓(inverted _).calls]
    have since := Since.here h
  case' some named =>
    obtain ⟨map, places⟩ := named
    straight [fields, Site.fields, List.lookup, naming, ↓(noted_missing (.inr ⟨⟨map, rfl⟩, rfl⟩)).calls, ↓(inverted _).calls, ↓(noted_place _).calls, ↓(noted_kept _).calls]
    onward ids _
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward note_is depth (.truth true) id _ (by exact h) naming
    rintro _ _ ⟨types', objects', rfl, since, -⟩
    straight []
  all_goals
    have part := part_is (hide_sees (since.sees there (by nofun)) (by nofun))
    straight [part, List.lookup]
    cases kinded with
    | recursor facts =>
      straight []
      onward iota_comes (state := State.mk _ _ _ _) depth whole (fun one low => computed one (by omega)) (fun one low => standing one (by omega)) known long (by exact since.stands) (by exact shares) (says.seen since.sees) (facts.seen since.sees)
        (hx.seen since.sees) (hg.seen since.sees) (fun value at_ => since.fits (all value at_))
      rintro result _ ⟨types2, objects2, rfl, since2, held⟩
      straight []
      exact ⟨types2, since.then since2, held⟩
    | lift =>
      straight []
      onward quotient_made (major := 6) (id := id) (levels := levels) (given := given) (state := State.mk _ _ _ _) depth (less.under (by omega)) (by omega) lift_major (fun _ _ _ _ _ _ _ _ made long at_ => .lifted known made (by omega) at_) (by exact since.stands) (by exact shares) (hg.seen since.sees) (fun value at_ => since.fits (all value at_))
      rintro result _ ⟨types2, objects2, rfl, since2, held⟩
      straight []
      exact ⟨types2, since.then since2, held⟩
    | induct =>
      straight []
      onward quotient_made (major := 5) (id := id) (levels := levels) (given := given) (state := State.mk _ _ _ _) depth (less.under (by omega)) (by omega) induct_major (fun _ _ _ _ _ _ _ _ made long at_ => .induced known made (by omega) at_) (by exact since.stands) (by exact shares) (hg.seen since.sees) (fun value at_ => since.fits (all value at_))
      rintro result _ ⟨types2, objects2, rfl, since2, held⟩
      straight []
      exact ⟨types2, since.then since2, held⟩
    | quotient part a b =>
      straight []
      onward quotient_stays (state := State.mk _ _ _ _) depth a b
      rintro _ _ ⟨rfl, rfl⟩
      straight []
      exact ⟨_, since, .inl rfl⟩
    | joined | compared | row =>
      straight []
      onward row_comes (id := id) (levels := levels) (given := given) (state := State.mk _ _ _ _) depth whole (less.under (by omega)) known (by first | exact .joined | exact .compared | exact .row _ ‹_› ‹_›) (by exact since.stands) (by exact shares) (hg.seen since.sees) (fun value at_ => since.fits (all value at_))
      rintro result _ ⟨types2, objects2, rfl, since2, held⟩
      straight []
      exact ⟨types2, since.then since2, held⟩
    | _ =>
      straight []
      exact ⟨_, since, .inl rfl⟩
rests_on eliminated_is
end Language.Kernel
