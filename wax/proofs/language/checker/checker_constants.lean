/- The constants the checker keeps from their first read on: what each makes. -/
import fresh_environment
import kept_constants
import divisions
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem worth_none {limbs : List Nat} (topped : Topped limbs) (none : worth limbs = 0) : limbs = [] := by
  by_cases empty : limbs = []
  · exact empty
  · have := worth_least topped empty; have : 0 < 1000000000 ^ (limbs.length - 1) := Nat.pow_pos (by decide); omega
theorem Bounded.rest {limb : Nat} {limbs : List Nat} (h : Bounded (limb :: limbs)) : limb < 1000000000 ∧ Bounded limbs := by simpa [Bounded] using h
theorem Topped.rest {limb : Nat} {limbs : List Nat} (h : Topped (limb :: limbs)) : Topped limbs := fun last is => h last (by cases limbs with | nil => simp at is | cons _ _ => simpa using is)
/-- One number has one list of limbs. -/
theorem limbs_once {one other : List Nat} (a : Bounded one) (b : Topped one) (c : Bounded other) (d : Topped other) (same : worth one = worth other) : one = other := by
  induction one generalizing other with
  | nil => exact (worth_none d (by rw [← same]; rfl)).symm
  | cons limb limbs ih => cases other with
    | nil => exact worth_none b same
    | cons limb' limbs' =>
      simp only [worth] at same
      have := a.rest.1; have := c.rest.1
      rw [show limb = limb' by omega, ih a.rest.2 b.rest c.rest.2 d.rest (by omega)]
theorem magnitude_of {n : Nat} {limbs : List Nat} (is : worth limbs = n) (bounded : Bounded limbs) (topped : Topped limbs) (state : State) : Calls exported (key% "magnitude (int) -> Magnitude") [.int n] state (fun outcome after => outcome = .value (.object (state.objects.length + 1)) ∧
    after = { state with objects := state.objects ++ sized_objects limbs state.objects.length }) := by
  refine (magnitude_exact n state).imp id fun ⟨function, after, outcome, known, long, ends, shallow, others, same, bounded', topped', gives⟩ => ⟨function, after, outcome, known, long, ends, shallow, ?_⟩
  rwa [limbs_once bounded topped bounded' topped' (by omega)]
open Lean Elab Term in
/-- The form of a constant that is kept from its first read on. -/
elab "kept% " signature:str : term => do
  let exported ← exportedProgram
  match (functionKey (← exportedTitles) exported signature.getString).bind exported.function with
  | some ⟨_, _, .kept _ form⟩ => return toExpr form
  | _ => throwError "no one constant {signature}"

/-- What a form does, once it is said how it ends, is how it ends. -/
theorem ends_as {form : Form} {state after : State} {value : Value} (h : does exported form state (fun outcome now => outcome = .value value ∧ now = after)) : Ends exported state form after (.value value) := by
  obtain ⟨now, outcome, ends, rfl, rfl⟩ := (does_meets form h).ends; exact ends
def sized (key : String) (form : Form) (limbs : List Nat) : Constant := ⟨key, form, sized_objects limbs, fun n => .object (n + 1)⟩
def sort_object (level : Level) : Object := (Term.sort level).object (.case (case% "Sort") [level.held]) (mixed 13 level.hash)
/-- The constants the checker's theorems speak of. -/
def checker_constants : List Constant := [
  sized (key% "ZERO () -> Magnitude") (kept% "ZERO () -> Magnitude") [],
  sized (key% "ONE () -> Magnitude") (kept% "ONE () -> Magnitude") [1],
  sized (key% "LARGEST_MAGNITUDE () -> Magnitude") (kept% "LARGEST_MAGNITUDE () -> Magnitude") [854775807, 223372036, 9],
  sized (key% "POWER_LARGEST () -> Magnitude") (kept% "POWER_LARGEST () -> Magnitude") [16777216],
  ⟨key% "PROP () -> Term", kept% "PROP () -> Term", fun _ => [sort_object .zero], .object⟩,
  ⟨key% "TYPE_LEVEL () -> Level", kept% "TYPE_LEVEL () -> Level", fun _ => [], fun _ => (Level.successor .zero).held⟩,
  ⟨key% "QUOTIENT_LEVELS () -> list<text>", kept% "QUOTIENT_LEVELS () -> list<text>", fun _ => [.list [.text "u", .text "v"]], .object⟩,
  ⟨key% "FOR_M () -> Quantified", kept% "FOR_M () -> Quantified", fun _ => [.record "Quantified" [("id", .int 1), ("binder", .text "m")]], .object⟩,
  ⟨key% "FOR_N () -> Quantified", kept% "FOR_N () -> Quantified", fun _ => [.record "Quantified" [("id", .int 2), ("binder", .text "n")]], .object⟩,
  ⟨key% "INT_CASES () -> list<text>", kept% "INT_CASES () -> list<text>", fun _ => [.list [.text "natural", .text "negative"]], .object⟩]
theorem universe_exact (level : Level) (state : State) (post : Post) (h : post (.value (.object state.objects.length)) { state with objects := state.objects ++ [sort_object level] }) : Calls exported (key% "universe (Level) -> Term") [level.held] state post := by
  have tag : Gives exported (key% "SORT_HASH () -> int") [] (.int 13) := by word_does []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓tag.calls, ↓(level_hashed _).calls, ↓(level_open_is _).calls, ↓(mixes _ _).calls]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  exact h
theorem size_ends {n : Nat} {limbs : List Nat} (is : worth limbs = n) (bounded : Bounded limbs) (topped : Topped limbs) (state : State) (post : Post) (h : post (.value (.object (state.objects.length + 1))) { state with objects := state.objects ++ sized_objects limbs state.objects.length }) :
    Calls exported (key% "magnitude (int) -> Magnitude") [.int n] state post := by
  exact (magnitude_of is bounded topped state).imp id fun ⟨function, after, outcome, known, long, ends, shallow, one, two⟩ => ⟨function, after, outcome, known, long, ends, shallow, by rw [one, two]; exact h⟩
theorem checker_ends : ∀ constant ∈ checker_constants, ∀ state, Ends exported state constant.form { state with objects := state.objects ++ constant.objects state.objects.length } (.value (constant.value state.objects.length)) := by
  simp only [checker_constants, List.forall_mem_cons, sized]
  refine ⟨fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, fun state => ?_, by simp⟩ <;> refine ends_as ?_
  iterate 2
    · straight []
      refine Calls.of_does (function := _) (by known) (by rfl) ?_
      body_does [sized_objects, digits]
      simp
  · have whole : Gives exported (key% "WHOLE_LARGEST () -> int") [] (.int 9223372036854775807) := by word_does []
    straight [↓whole.calls]
    exact size_ends (n := 9223372036854775807) (by decide) (by simp [Bounded]) (by simp [Topped]) state _ ⟨rfl, rfl⟩
  · straight []
    exact size_ends (n := 16777216) (by decide) (by simp [Bounded]) (by simp [Topped]) state _ ⟨rfl, rfl⟩
  · straight []
    exact universe_exact .zero state _ ⟨rfl, rfl⟩
  · straight []
    simp [Level.held]
  · straight []
  · straight []
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    straight []
  · straight []
    refine Calls.of_does (function := _) (by known) (by rfl) ?_
    straight []
  · straight []
rests_on checker_ends

mutual
/-- The constants whose first read stands in a form. -/
def keptKeys : Form → List String
  | .kept key form => key :: keptKeys form
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => allKeptKeys forms
  | .set _ form | .give form | .get form _ | .share _ form => keptKeys form
  | .count _ a b | .loop a b | .put a _ b | .tried a _ b => keptKeys a ++ keptKeys b
  | .choose a b c => keptKeys a ++ keptKeys b ++ keptKeys c
  | .apply form forms | .fits form _ forms | .sifts form _ forms => keptKeys form ++ allKeptKeys forms
  | _ => []
def allKeptKeys : List Form → List String
  | [] => []
  | form :: forms => keptKeys form ++ allKeptKeys forms
end
mutual
theorem fine_without {constants : List Constant} (form : Form) (h : ∀ constant ∈ constants, constant.key ∉ keptKeys form) : form.Fine constants := by
  cases form <;> unfold Form.Fine <;> simp only [keptKeys, List.mem_append, List.mem_cons, not_or] at h
  case kept key form => exact ⟨fun c among same => absurd same (h c among).1, fine_without form fun c among => (h c among).2⟩
  case block forms | call _ forms | prim _ forms | listed forms | record _ _ forms | case _ forms => exact all_fine_without forms h
  case set _ form | give form | get form _ | share _ form => exact fine_without form h
  case count _ a b | loop a b | put a _ b | tried a _ b => exact ⟨fine_without a fun c among => (h c among).1, fine_without b fun c among => (h c among).2⟩
  case choose a b c => exact ⟨fine_without a fun c among => (h c among).1.1, fine_without b fun c among => (h c among).1.2, fine_without c fun c among => (h c among).2⟩
  case apply form forms | fits form _ forms | sifts form _ forms => exact ⟨fine_without form fun c among => (h c among).1, all_fine_without forms fun c among => (h c among).2⟩
  all_goals trivial
theorem all_fine_without {constants : List Constant} (forms : List Form) (h : ∀ constant ∈ constants, constant.key ∉ allKeptKeys forms) : Form.AllFine constants forms := by
  cases forms with
  | nil => unfold Form.AllFine; trivial
  | cons form forms =>
    unfold Form.AllFine; simp only [allKeptKeys, List.mem_append, not_or] at h
    exact ⟨fine_without form fun c among => (h c among).1, all_fine_without forms fun c among => (h c among).2⟩
end
def constant_keys : List String := checker_constants.map (·.key)
/-- No function but a constant's own reads one of them first. -/
theorem kept_apart : exported.functions.all (fun function => constant_keys.contains function.key || (keptKeys function.body).all fun key => !constant_keys.contains key) = true := by decide +kernel
macro "one_constant " signature:str : tactic => `(tactic| (
  have there : exported.function (key% $signature) = some ⟨key% $signature, [], .kept (key% $signature) (kept% $signature)⟩ := by known
  rw [there]; rintro _ ⟨⟩
  unfold Form.Fine
  refine ⟨?_, fine_without (constants := checker_constants) _ ?_⟩
  · simp [checker_constants, sized]
  · simp [checker_constants, sized, keptKeys, allKeptKeys]))
theorem checker_constants_made : exported.Makes checker_constants := by
  refine ⟨rfl, fun key function known => ?_, checker_ends⟩
  have among : function ∈ exported.functions ∧ function.key = key := ⟨List.mem_of_find?_eq_some known, by simpa using List.find?_some known⟩
  have all := List.all_eq_true.mp kept_apart function among.1
  rw [Bool.or_eq_true, among.2] at all
  rcases all with mine | apart
  · clear among
    revert function; revert mine
    simp only [constant_keys, checker_constants, sized, List.map_cons, List.map_nil, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · one_constant "ZERO () -> Magnitude"
    · one_constant "ONE () -> Magnitude"
    · one_constant "LARGEST_MAGNITUDE () -> Magnitude"
    · one_constant "POWER_LARGEST () -> Magnitude"
    · one_constant "PROP () -> Term"
    · one_constant "TYPE_LEVEL () -> Level"
    · one_constant "QUOTIENT_LEVELS () -> list<text>"
    · one_constant "FOR_M () -> Quantified"
    · one_constant "FOR_N () -> Quantified"
    · one_constant "INT_CASES () -> list<text>"
  · refine fine_without _ fun constant is at_ => ?_
    have := List.all_eq_true.mp apart _ at_
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
    exact this (List.mem_map_of_mem is)
rests_on checker_constants_made
end Language.Kernel
