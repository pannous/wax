/- Doors that lean on typed functions: what those do in shorter runs is given, and the run itself is followed so deep. -/
import doors
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {signed : String → Signature → Prop} {kept_ : List (String × Ty)} {given_signed : signed given_key ⟨[], [.text, tTerm], .plain .truth⟩} {apart : ∀ key of, (key, of) ∈ kept_ → ∀ other ∈ ground_keys, other ≠ key}
local notation "G" => ground signed kept_ given_signed apart
variable {s : Setting} {beside : List (Nat × Object)} {globals : List (String × Value)} {objects : List Object} {values : List Value} {world : Host.World} {key : String}

/-- A typed function that is followed leaves what its signature says. -/
theorem keeps_call {depth : Nat} {function : Function} {given : List Ty} {gives : Typing.Kind} {state : State} (known_ : exported.function key = some function) (fits : function.parameters.length = given.length) (keeps : ∀ less, less < depth → Typing.Keeps G exported less) (signed_ : signed key ⟨[], given, gives⟩) (inside : endless.contains key = true)
    (fine : Fine G s beside state.globals state.objects) (each : Typing.Each ((G).is s ((G).shown s beside state.objects)) given values) :
    Calls (checking depth) key values state (Right fun value after => after.locals = state.locals ∧ Left G s beside state.objects after gives value) := by
  have among : key ∈ endless := by simpa using inside
  cases depth with
  | zero =>
    exact .inl ⟨_, function, rfl, among, known_, fits.trans each.length, rfl⟩
  | succ before =>
    obtain ⟨function', known', fits, answers⟩ := keeps before (by omega) signed_
    cases known_.symm.trans known'
    have says := answers s beside [] values state.globals state.objects state.world fine nofun each
    generalize ran : run exported before ⟨[] ++ function.parameters.zip values, state.globals, state.objects, state.world⟩ function.body = result at says
    obtain ⟨last, ending⟩ := result
    by_cases over : ending = .deeper
    · subst over
      exact .inl ⟨_, function, rfl, among, known_, fits.trans each.length, by rw [Nat.add_sub_cancel, run_followed]; exact congrArg Prod.snd ran⟩
    · refine .inr ⟨function, last, ending, known_, fits.trans each.length, ends_followed.mpr ⟨over, before, ran⟩, ?_, ?_⟩
      · cases ending <;> simp_all [called]
      · cases ending with
        | value value => exact ⟨rfl, says⟩
        | given value => exact ⟨rfl, says⟩
        | deeper => exact absurd rfl over
        | _ => simp [called, Right]

/-- A door proven from what the typed functions do in shorter runs. -/
theorem door_deep {function : Function} {given : List Ty} {gives : Typing.Kind} (known_ : exported.function key = some function) (fits : function.parameters.length = given.length)
    (does_ : ∀ depth, (∀ less, less < depth → Typing.Hold G exported less ∧ Typing.Keeps G exported less) → ∀ (s : Setting) beside globals objects world values, Fine G s beside globals objects → Typing.Each ((G).is s ((G).shown s beside objects)) given values →
      Calls (checking (depth + 1)) key values ⟨[], globals, objects, world⟩ (Right fun value after => Left G s beside objects after gives value)) : Door G key given gives := by
  refine ⟨function, known_, fits, fun depth shorter s beside held values globals objects world fine keeps each => ?_⟩
  have none_ : held = [] := by
    cases held with
    | nil => rfl
    | cons one _ => obtain ⟨_, among, _⟩ := keeps one.1 one.2 (by simp [List.lookup]); cases among
  subst none_
  have called_ := does_ depth shorter s beside globals objects world values fine each
  generalize ran : run exported depth _ function.body = result
  obtain ⟨last, ending⟩ := result
  rcases called_ with ⟨reach, function', is, _, known', _, far⟩ | ⟨function', after', outcome', known', _, ends, _, holds⟩
  · cases is; cases known_.symm.trans known'
    simp only [run_followed, Nat.add_sub_cancel] at far
    rw [show ending = .deeper from (congrArg Prod.snd ran).symm.trans far]; trivial
  · cases known_.symm.trans known'
    by_cases over : ending = .deeper
    · subst over; trivial
    · obtain ⟨rfl, rfl⟩ := (ends_followed.mp ends).same ⟨over, depth, ran⟩
      cases outcome' with
      | value value => exact holds
      | given value => exact holds
      | _ => trivial
end
rests_on door_deep
end Language.Kernel
