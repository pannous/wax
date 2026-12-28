/- A function run in stretches: its first forms followed one by one, the others as their types say. -/
import typings
import typed_sound
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem MeetsAll.append {program : Program} {some_ more : List Form} {state : State} {next : List Value → State → Prop} {post : Post} (h : MeetsAll program some_ state (fun _ between => MeetsAll program more between (fun values after => ∀ before, next (before ++ values) after) post) post) :
    MeetsAll program (some_ ++ more) state next post := by
  rcases h with ⟨reach, after, is, over⟩ | ⟨between, values, ⟨depth, ran⟩, far | ⟨after, others, ⟨depth', ran'⟩, holds⟩ | ⟨after, outcome, ⟨ended, depth', ran'⟩, holds⟩⟩ | ⟨after, outcome, ⟨ended, depth, ran⟩, holds⟩
  · exact .inl ⟨reach, after, is, by rw [runAll_after, over]⟩
  · obtain ⟨reach, after, is, over⟩ := far
    rcases Give.at_depth ⟨depth, ran⟩ reach.depth with ran | ⟨after', ran⟩
    · exact .inl ⟨reach, after, is, by rw [runAll_after, ran]; simp only [over]⟩
    · exact .inl ⟨reach, after', is, by rw [runAll_after, ran]⟩
  · refine .inr (.inl ⟨after, values ++ others, ⟨depth + depth', ?_⟩, holds values⟩)
    have two := give_from ran' depth
    rw [Nat.add_comm] at two
    rw [runAll_after, give_from ran depth']; simp only [two]
  · refine .inr (.inr ⟨after, outcome, ⟨ended, depth + depth', ?_⟩, holds⟩)
    have two := stops_from ran' ended depth
    rw [Nat.add_comm] at two
    rw [runAll_after, give_from ran depth']; simp only [two]
  · exact .inr (.inr ⟨after, outcome, ⟨ended, depth, by rw [runAll_after, ran]⟩, holds⟩)

/-- Forms that are typed do as their types say. -/
theorem stretch_does {depth : Nat} {variables : List (String × Typing.Kind)} {gives : Typing.Kind} {forms : List Form} {types : List Ty} (typed : AllTypes environment_lexicon exported variables gives forms types) (single : (variables.map (·.1)).Nodup)
    {s : Setting} {beside : List (Nat × Object)} {lists : List Filled} {state : State} (inside : Typing.Inside environment_ground variables s beside lists state) :
    MeetsAll (checking depth) forms state (fun _ after => ∃ next lists', Typing.Later environment_ground s beside lists state.objects next beside lists' after.objects ∧ Typing.Inside environment_ground variables next beside lists' after)
      (fun outcome after => outcome ≠ .deeper ∧ Typing.Comes environment_ground variables gives s beside lists state gives (after, outcome)) := by
  have hold := all_hold (holds environment_typed depth) single typed inside
  generalize ran : runAll (run exported depth) state forms = result at hold
  obtain ⟨after, values | outcome⟩ := result
  · obtain ⟨next, lists', later, inside', -⟩ := hold
    exact .inr (.inl ⟨after, values, ⟨depth, by rw [run_followed]; exact ran⟩, next, lists', later, inside'⟩)
  · by_cases over : outcome = .deeper
    · subst over; exact .inl ⟨_, after, rfl, by rw [run_followed]; exact ran⟩
    · exact .inr (.inr ⟨after, outcome, ⟨over, depth, by rw [run_followed]; exact ran⟩, over, hold gives⟩)

open Lean Elab Term in
/-- The forms of a function's body from this one up to that one, as they stand there. -/
elab "forms% " start:num ", " stop:num " from " signature:str : term => do
  let exported ← exportedProgram
  match (functionKey (← exportedTitles) exported signature.getString).bind exported.function with
  | some ⟨_, _, .block forms⟩ => return toExpr ((forms.take stop.getNat).drop start.getNat)
  | _ => throwError "no one function {signature} of several forms"

/-- A call of a typed function that ends does as its type says too. -/
theorem Calls.typed {key : String} {given : List Ty} {gives : Typing.Kind} (signed : Signed key ⟨[], given, gives⟩) {s : Setting} {beside : List (Nat × Object)} {state : State} {values : List Value} {says : Value → State → Prop} (fine : Fine environment_ground s beside state.globals state.objects)
    (is : Typing.Each ((environment_ground).is s ((environment_ground).shown s beside state.objects)) given values) (h : Calls exported key values state (Right says)) :
    Calls exported key values state (Right fun value after => says value after ∧ after.locals = state.locals ∧ Left environment_ground s beside state.objects after gives value) := by
  rcases h with ⟨_, _, none_, _⟩ | ⟨function, after, outcome, known, long, ⟨over, depth, ran⟩, ends, holds⟩
  · cases none_
  · obtain ⟨function', known', -, answers⟩ := kept_promise environment_typed signed depth
    cases known.symm.trans known'
    have kept := answers s beside [] values state.globals state.objects state.world fine (by simp [List.lookup]) is
    rw [ran] at kept
    refine .inr ⟨function, after, outcome, known, long, ⟨over, depth, ran⟩, ends, ?_⟩
    cases outcome <;> first | exact ⟨holds, rfl, kept⟩ | exact holds

theorem building_made (a b : Value) (state : State) (post : Post) : Calls exported (key% "Building (Environment, Checker) -> Building") [a, b] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Building" [("e", a), ("c", b)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- A building place: the environment, and a checker of it that supposes nothing. -/
theorem building_new {environment : Value} (state : State) : Calls exported (key% "building (Environment) -> Building") [environment] state (Right fun _ _ => True) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward checker_new (names := []) (state := State.mk _ _ _ _) (by exact List.getElem?_concat_length)
  rintro _ _ _
  exact (building_made _ _ _ _).mpr trivial

/-- A call whose body is followed for its first forms and then does as `h` says. -/
theorem Calls.stretched {depth : Nat} {key : String} {function : Function} {first more : List Form} {values : List Value} {state : State} {gives : State → Prop}
    (inside : endless.contains key = true) (known : exported.function key = some function) (fits : function.parameters.length = values.length) (body : function.body = .block (first ++ more))
    (h : ∀ before, depth = before + 1 → doesAll (checking before) first { state with locals := function.parameters.zip values }
      (fun _ between => MeetsAll (checking before) more between (fun _ after => gives { after with locals := state.locals }) (Ending (fun _ => gives) state.locals)) (Ending (fun _ => gives) state.locals)) :
    Calls (checking depth) key values state (Right fun _ => gives) := by
  have key_in : key ∈ endless := by simpa using inside
  cases depth with
  | zero => exact .inl ⟨_, function, rfl, key_in, known, fits, rfl⟩
  | succ before =>
    have all : MeetsAll (checking before) (first ++ more) { state with locals := function.parameters.zip values } (fun _ after => gives { after with locals := state.locals }) (Ending (fun _ => gives) state.locals) := by
      refine Kernel.MeetsAll.append ?_
      rcases doesAll_meets first (h before rfl) with far | ⟨between, some_, given, holds⟩ | stops
      · exact .inl far
      · refine .inr (.inl ⟨between, some_, given, ?_⟩)
        rcases holds with far | ⟨after, others, given', holds⟩ | stops
        · exact .inl far
        · exact .inr (.inl ⟨after, others, given', fun _ => holds⟩)
        · exact .inr (.inr stops)
      · exact .inr (.inr stops)
    have whole : Meets (checking before) function.body { state with locals := function.parameters.zip values } (Ending (fun _ => gives) state.locals) := by
      rw [body]
      exact all.after (fun values after given holds => .inr ⟨_, _, .block given, holds⟩) (by intro d o a ran; simp only [run, ran])
    rcases whole with ⟨_, is, over⟩ | ⟨after, outcome, ends, holds⟩
    · cases is; exact .inl ⟨_, function, rfl, key_in, known, fits, by simpa only [run_followed, Nat.add_sub_cancel, List.nil_append] using over⟩
    · refine .inr ⟨function, after, outcome, known, fits, ends_followed.mpr (ends_followed.mp ends), ?_, ?_⟩ <;> cases outcome <;> first | trivial | exact holds | simp [called] | exact holds.elim
rests_on stretch_does
rests_on Calls.stretched
rests_on Calls.typed
rests_on building_new
example : (forms% 0, 10 from "count_declared (Environment) -> int").length = 10 := rfl
end Language.Kernel
