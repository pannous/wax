/- Typing, computing and comparing tied into one: what the kernel gives a term follows from its rules, with nothing left to assume of its functions. -/
import tying
import walking
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World}

theorem judges_terms (whole : world.Whole) (depth : Nat) : Below world depth → JudgesTerms world depth := by
  induction depth using Nat.strongRecOn with
  | _ depth ih =>
  intro less
  exact judgement_comes depth fun below under => rules_walked_comes whole below (less.under (Nat.le_of_lt under)) fun deeper low => ih deeper (Nat.lt_trans low under) (less.under (Nat.le_of_lt (Nat.lt_trans low under)))
theorem judges (whole : world.Whole) (depth : Nat) (less : Below world depth) : Judges world depth := by
  intro types s state term x h shares hx fits
  refine Calls.right (function := function% "type_of (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward judges_terms whole depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) fits.known
  rintro made _ ⟨types1, objects1, rfl, since1, judged⟩
  obtain ⟨type, one, y, z, rfl, there, hy, hz, typed, fits, fits'⟩ := judged.parts
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  exact ⟨types1, since1, type, hz, typed, fits'⟩
/-- What the kernel computes, what type it gives and what it calls equal, however deep it goes, is so by its rules. -/
theorem kernel (whole : world.Whole) (depth : Nat) : Kernel world depth := kernel_comes whole (judges whole) depth
theorem judgements (whole : world.Whole) (depth : Nat) : JudgesTerms world depth := judges_terms whole depth fun below _ => kernel whole below
/-- The variables supposed before a check are all that its terms reach. -/
theorem Stands.supposed {types : List Term} {s : Site} {objects : List Object} (h : Stands world types s objects) (more : List Term) :
    Closed (typedBy (types ++ more)) (fun id => ∃ type, typedBy types id = some type) ∧ (typedBy (types ++ more)).only (fun id => ∃ type, typedBy types id = some type) = typedBy types := by
  refine ⟨fun id type ⟨was, was_is⟩ is other at_ => ?_, ?_⟩
  · obtain rfl : was = type := Option.some.inj ((typedBy_later _ _ was_is).symm.trans is)
    exact (h.checking.supposed_fits was_is).known other at_
  · funext id
    unfold Hypotheses.only
    split
    · next is => obtain ⟨type, is⟩ := is; rw [is]; exact typedBy_later _ _ is
    · next no => cases is : typedBy types id with | none => rfl | some type => exact absurd ⟨type, is⟩ no
/-- A run of `type_of` that comes to a value gives a type the term has by the rules, of the variables supposed before alone. -/
theorem type_of_right (whole : world.Whole) {types : List Term} {s : Site} {state after : State} {term : Term} {x value : Value} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term)
    (runs : Runs exported state (key% "type_of (Checker, Term) -> Term") [.object s.checker, x] after (.value value)) :
    ∃ more type, Stands world (types ++ more) s after.objects ∧ Held (s.seen after.objects) type value ∧ Typed world (typedBy types) term type := by
  obtain ⟨types', objects', rfl, ⟨⟨more, rfl⟩, _, stands⟩, type, held, typed, _⟩ := Calls.finished (fun depth => (kernel whole depth).typed h shares hx fits) runs
  have ⟨closed, alone⟩ := h.supposed more
  exact ⟨more, type, stands, held, alone ▸ (typed.alone whole.no_variables closed fits.known).1⟩
/-- A run of `equal` that comes to yes is of terms the rules make equal. -/
theorem equal_right (whole : world.Whole) {types : List Term} {s : Site} {state after : State} {one other : Term} {x y : Value} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y)
    (fits : Fit world types 0 one) (fits' : Fit world types 0 other) (runs : Runs exported state (key% "equal (Checker, Term, Term) -> bool") [.object s.checker, x, y] after (.value (.truth true))) :
    ∃ more, Stands world (types ++ more) s after.objects ∧ Equal world (typedBy types) one other := by
  obtain ⟨types', objects', rfl, ⟨⟨more, rfl⟩, _, stands⟩, alike, is, equal⟩ := Calls.finished (fun depth => (kernel whole depth).equal h shares hx hy fits fits') runs
  cases is
  have ⟨closed, alone⟩ := h.supposed more
  exact ⟨more, stands, alone ▸ (equal rfl).alone whole.no_variables closed fits.known fits'.known⟩
rests_on type_of_right
rests_on equal_right
rests_on kernel
rests_on judgements
end Language.Kernel
