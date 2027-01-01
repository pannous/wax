/- What a run does not ask for it does not depend on: a run that ends where some objects are hidden ends the same way whatever they are, and leaves them as they were. -/
import forms_meet
import names
namespace Language.Forms

/-- An object, or what stands for it where it is hidden. -/
def Object.or (there : Object) (under : Object) : Object := match there with
  | .hidden => under
  | there => there
/-- The state with these objects where it hides one. -/
def State.filled (under : Nat → Object) (state : State) : State := { state with objects := state.objects.mapIdx fun address object => object.or (under address) }
/-- An ending that is no fault of the run's. -/
def Outcome.clear : Outcome → Prop
  | .stuck _ => False
  | _ => True

variable {under : Nat → Object} {state : State}
theorem filled_read {key : String} : (state.filled under).read key = state.read key := rfl
theorem filled_write {key : String} {value : Value} : (state.filled under).write key value = (state.write key value).filled under := rfl
theorem filled_share {key : String} {value : Value} : (state.filled under).share key value = (state.share key value).filled under := rfl
theorem filled_globals : (state.filled under).globals = state.globals := rfl
theorem filled_locals : (state.filled under).locals = state.locals := rfl
theorem filled_world : (state.filled under).world = state.world := rfl
theorem filled_length : (state.filled under).objects.length = state.objects.length := by simp [State.filled]
theorem filled_hold (held : List (String × Value)) : ∀ state : State, (state.filled under).hold held = (state.hold held).filled under := by
  induction held with
  | nil => intro _; rfl
  | cons one held ih => intro state; simp only [State.hold, List.foldl_cons] at ih ⊢; rw [filled_write]; exact ih _
theorem filled_with {locals : List (String × Value)} : { state.filled under with locals } = ({ state with locals } : State).filled under := rfl
theorem filled_counting {key : String} {limit : Int} : (state.filled under).counting key limit = (state.counting key limit).filled under := rfl
theorem filled_made {object : Object} (seen : object ≠ .hidden) : (state.filled under).objects ++ [object] = (State.filled under { state with objects := state.objects ++ [object] }).objects := by
  simp only [State.filled, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil]
  cases object <;> first | rfl | exact absurd rfl seen
theorem filled_takes (taken : List (String × Taken)) : ∀ state : State, (state.filled under).takes taken = (state.takes taken).filled under := by
  have one : ∀ (state : State) key (taken : Taken), (state.filled under).take key taken = (state.take key taken).filled under := by
    rintro state key (_ | items)
    · rfl
    · simp only [State.take, State.made]; rw [filled_length, filled_made (by simp)]; rfl
  induction taken with
  | nil => intro _; rfl
  | cons first taken ih => intro state; simp only [State.takes, List.foldl_cons] at ih ⊢; rw [one]; exact ih _
theorem filled_there {address : Nat} {object : Object} (there : state.objects[address]? = some object) (seen : object ≠ .hidden) : (state.filled under).objects[address]? = some object := by
  simp only [State.filled, List.getElem?_mapIdx, there, Option.map_some]
  cases object <;> first | rfl | exact absurd rfl seen
theorem filled_set {address : Nat} {object : Object} (seen : object ≠ .hidden) : (state.filled under).objects.set address object = (State.filled under { state with objects := state.objects.set address object }).objects := by
  apply List.ext_getElem?
  intro place
  simp only [State.filled, List.getElem?_set, List.getElem?_mapIdx, List.length_mapIdx]
  split
  · split
    · cases object <;> first | rfl | exact absurd rfl seen
    · rfl
  · rfl
theorem filled_items {address : Nat} {items : List Value} (there : state.items address = some items) : (state.filled under).items address = some items := by
  unfold State.items at there ⊢
  split at there
  · next is => cases there; rw [filled_there is (by simp)]
  · cases there
theorem filled_itemsAt {value : Value} {items : List Value} (there : itemsAt state.objects value = some items) : itemsAt (state.filled under).objects value = some items := by
  cases value <;> simp only [itemsAt, reduceCtorEq] at there ⊢
  split at there <;> cases there
  next is => rw [filled_there is (by simp)]
/-- A sieve that says how a value fits says the same whatever is hidden. -/
def Fitting.same (one two : Fitting) : Prop := one = .unsaid ∨ two = one
theorem Fitting.same.and {one two one' two' : Fitting} (h : one.same one') (g : two.same two') : (one.and two).same (one'.and two') := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases one' <;> first | exact .inr rfl | skip
    rcases g with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
mutual
theorem filled_sieve : ∀ (sieve : Sieve) (value : Value), (sieve.held state.objects value).same (sieve.held (state.filled under).objects value)
  | .whole _, _ => by simp only [Sieve.held]; exact .inr rfl
  | .case word inside parts, value => by
    simp only [Sieve.held]
    split
    · split
      · exact filled_sieves parts _
      · exact .inr rfl
    · exact .inr rfl
  | .list before rest after, value => by
    simp only [Sieve.held]
    cases is : itemsAt state.objects value with
    | none => exact .inl rfl
    | some items =>
      rw [filled_itemsAt is]; dsimp only
      split
      · exact (filled_sieves before _).and (.and (.inr rfl) (filled_sieves after _))
      · exact .inr rfl
theorem filled_sieves : ∀ (sieves : List Sieve) (values : List Value), (Sieve.allHeld state.objects sieves values).same (Sieve.allHeld (state.filled under).objects sieves values)
  | [], [] => .inr (by simp only [Sieve.allHeld])
  | [], _ :: _ => .inr (by simp only [Sieve.allHeld])
  | _ :: _, [] => .inr (by simp only [Sieve.allHeld])
  | sieve :: sieves, value :: values => by simp only [Sieve.allHeld]; exact (filled_sieve sieve value).and (filled_sieves sieves values)
end
theorem filled_sifted {value : Value} : ∀ {sieves : List Sieve} {results : List Form}, (sifted state.objects sieves results value).1 = .unsaid ∨ sifted (state.filled under).objects sieves results value = sifted state.objects sieves results value
  | [], _ => .inr rfl
  | _ :: _, [] => .inr rfl
  | sieve :: sieves, result :: results => by
    simp only [sifted]
    rcases filled_sieve (under := under) (state := state) sieve value with is | is
    · rw [is]; exact .inl rfl
    · rw [is]; split
      · exact filled_sifted
      · exact .inr rfl
theorem filled_part {field : String} {value part : Value} (there : state.part field value = some part) : (state.filled under).part field value = some part := by
  cases value with
  | object address =>
    simp only [State.part] at there ⊢
    cases is : state.objects[address]? with
    | none => simp [is] at there
    | some object => rw [filled_there is (by rintro rfl; simp [is, Object.fields] at there)]; rwa [is] at there
  | _ => cases there
theorem filled_changed {field : String} {values : List Value} (clear : (state.changed field values).2.clear) :
    (state.filled under).changed field values = ((state.changed field values).1.filled under, (state.changed field values).2) := by
  unfold State.changed at clear ⊢
  split
  · next address value =>
    dsimp only at clear ⊢
    split at clear
    · next is => rw [filled_there is (by simp)]; simp only [is]; rw [filled_set (by simp)]; rfl
    · exact clear.elim
  · split at clear
    · next no => exact absurd rfl (no _ _)
    · exact clear.elim
/-- The operations on lists, and the rest, which ask only for the world. -/
theorem operate_ways (name : String) (values : List Value) :
    (∃ a, name = "list_count" ∧ values = [.object a]) ∨ (∃ a i, name = "list_item" ∧ values = [.object a, .int i]) ∨ (∃ a v, name = "list_add" ∧ values = [.object a, v]) ∨
    (∃ a i v, name = "list_set" ∧ values = [.object a, .int i, v]) ∨ (∃ a i n, name = "list_slice" ∧ values = [.object a, .int i, .int n]) ∨ (∃ a, name = "list_pop" ∧ values = [.object a]) ∨
    ∀ state : State, state.operate name values = ({ state with world := (outside state.world name values).1 }, (outside state.world name values).2) := by
  by_cases count : ∃ a, name = "list_count" ∧ values = [.object a]
  · exact .inl count
  by_cases item : ∃ a i, name = "list_item" ∧ values = [.object a, .int i]
  · exact .inr (.inl item)
  by_cases add : ∃ a v, name = "list_add" ∧ values = [.object a, v]
  · exact .inr (.inr (.inl add))
  by_cases set_ : ∃ a i v, name = "list_set" ∧ values = [.object a, .int i, v]
  · exact .inr (.inr (.inr (.inl set_)))
  by_cases slice : ∃ a i n, name = "list_slice" ∧ values = [.object a, .int i, .int n]
  · exact .inr (.inr (.inr (.inr (.inl slice))))
  by_cases pop : ∃ a, name = "list_pop" ∧ values = [.object a]
  · exact .inr (.inr (.inr (.inr (.inr (.inl pop)))))
  refine .inr (.inr (.inr (.inr (.inr (.inr fun state => ?_)))))
  unfold State.operate
  split
  · exact absurd ⟨_, rfl, rfl⟩ count
  · exact absurd ⟨_, _, rfl, rfl⟩ item
  · exact absurd ⟨_, _, rfl, rfl⟩ add
  · exact absurd ⟨_, _, _, rfl, rfl⟩ set_
  · exact absurd ⟨_, rfl, rfl⟩ pop
  · exact absurd ⟨_, _, _, rfl, rfl⟩ slice
  · rfl
theorem filled_operate {name : String} {values : List Value} (clear : (state.operate name values).2.clear) :
    (state.filled under).operate name values = ((state.operate name values).1.filled under, (state.operate name values).2) := by
  rcases operate_ways name values with ⟨a, rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ | ⟨a, v, rfl, rfl⟩ | ⟨a, i, v, rfl, rfl⟩ | ⟨a, i, n, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | other
  case inr.inr.inr.inr.inr.inr => rw [other, other]; rfl
  all_goals
    simp only [State.operate] at clear ⊢
    cases is : state.items a with
    | none => simp only [is] at clear; exact clear.elim
    | some items =>
      rw [filled_items is] <;> first
      | rfl
      | (simp only [filled_set (object := .list _) Object.noConfusion]; rfl)
      | (dsimp only; split <;> first | rfl | (rw [filled_set (by simp)]; rfl) | (simp only [State.made]; rw [filled_length, filled_made (by simp)]; rfl))

theorem runAll_filled (one two : State → Form → State × Outcome)
    (same : ∀ state form, (one state form).2.clear → two (state.filled under) form = ((one state form).1.filled under, (one state form).2)) (forms : List Form) :
    ∀ state, (∀ ending, (runAll one state forms).2 = .inr ending → ending.clear) → runAll two (state.filled under) forms = ((runAll one state forms).1.filled under, (runAll one state forms).2) := by
  induction forms with
  | nil => intro state _; rfl
  | cons form forms ih =>
    intro state h
    have first : (one state form).2.clear := by
      generalize is : (one state form).2 = ending
      cases ending <;> first | trivial | (exact h _ (by unfold runAll; split <;> simp_all))
    unfold runAll; rw [same state form first]
    unfold runAll at h
    cases is : one state form with
    | mk now ending =>
      simp only [is] at h ⊢
      cases ending <;> try rfl
      dsimp only at h ⊢
      rw [ih now (by intro ending e; apply h; rw [show runAll one now forms = ((runAll one now forms).1, .inr ending) from by rw [← e]])]
      generalize runAll one now forms = rest
      rcases rest with ⟨rest, _ | _⟩ <;> rfl

set_option hygiene false in
/-- The first run of a form, where it gives a value; elsewhere the form ends as it does. -/
local macro "first_run " state:term:max form:term:max : tactic => `(tactic| (
  have first := ih $state $form
  generalize run program depth $state $form = result at h first ⊢
  rcases result with ⟨now, ending⟩
  cases ending <;> first
    | exact h.elim
    | (dsimp only at first ⊢; rw [first trivial]; done)
    | (dsimp only at h first ⊢; rw [first trivial]; try dsimp only)))
/-- **What a run does not ask for it does not depend on.** -/
theorem run_filled (program : Program) (whole : program.room = .endless) (depth : Nat) : ∀ (state : State) form,
    (run program depth state form).2.clear → run program depth (state.filled under) form = ((run program depth state form).1.filled under, (run program depth state form).2) := by
  induction depth with
  | zero => intro state form _; rfl
  | succ depth ih =>
    have all := fun state forms => runAll_filled (under := under) (run program depth) (run program depth) ih forms state
    intro state form h
    rw [run.eq_def program (depth + 1) (state.filled under), run.eq_def program (depth + 1) state]
    rw [run.eq_def program (depth + 1) state] at h
    cases form <;> dsimp only at h ⊢
    case name key => rw [filled_read]; split <;> rfl
    case shared key => rw [filled_globals]; split <;> rfl
    case function key captured =>
      rw [show (state.filled under).read = state.read from rfl]; split <;> rfl
    case block statements =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h <;> simp_all
    case prim name arguments =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      have open_ : ∀ state name values, program.operate state name values = state.operate name values := by
        intro state name values; unfold Program.operate Program.outgrown; rw [whole]; rfl
      split at h
      · next is => simp only [open_] at h ⊢; simp only [is]; exact filled_operate h
      · simp_all
    case case word parts =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h <;> simp_all
    case record word fields parts =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h
      · next is => simp only [is, State.made]; rw [filled_length, filled_made (by simp)]; rfl
      · simp_all
    case listed items =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h
      · next is => simp only [is, State.made]; rw [filled_length, filled_made (by simp)]; rfl
      · simp_all
    case put subject field value =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h
      · next is => simp only [is]; exact filled_changed h
      · simp_all
    case get subject field =>
      first_run state subject
      split at h
      · next there => rw [filled_part there]
      · exact h.elim
    case tried body key handler =>
      have first := ih state body
      generalize run program depth state body = result at h first ⊢
      rcases result with ⟨now, ending⟩
      have clear : ending.clear := by cases ending <;> first | trivial | exact h
      rw [first clear]
      dsimp only at h ⊢
      split at h
      · next is => rw [filled_write]; exact ih _ _ h
      · next is => rfl
    case set key value => first_run state value; rfl
    case share key value => first_run state value; rfl
    case give value => first_run state value
    case kept key value =>
      rw [filled_globals]
      cases there : state.globals.lookup key with
      | some => rfl
      | none => simp only [there] at h ⊢; first_run state value; rfl
    case fits subject patterns results =>
      first_run state subject
      split at h
      · next found => rw [filled_hold]; exact ih _ _ h
      · next no => rfl
    case sifts subject sieves results =>
      first_run state subject
      next value =>
      rcases filled_sifted (under := under) (state := now) (value := value) (sieves := sieves) (results := results) with is | is
      · split at h <;> simp_all [Outcome.clear]
      rw [is]
      split at h
      · rw [filled_takes]; exact ih _ _ h
      · rfl
      · exact h.elim
    case choose condition yes no =>
      first_run state condition
      split at h <;> first | exact h.elim | skip
      · next is => cases is; exact ih _ _ h
      · next is => cases is; exact ih _ _ h
      all_goals simp_all
    case count key limit body =>
      first_run state limit
      split at h <;> first | exact h.elim | skip
      · next is =>
        cases is
        dsimp only
        split at h
        · next fits => rw [ite_eq_left fits, ite_eq_left fits, filled_counting]; exact ih _ _ h
        · exact h.elim
      all_goals simp_all
    case loop condition body =>
      first_run state condition
      split at h <;> first | exact h.elim | skip
      · next is => cases is; rfl
      · next is =>
        cases is
        dsimp only at h ⊢
        have second := ih now body
        generalize run program depth now body = result at h second ⊢
        rcases result with ⟨after, ending⟩
        cases ending <;> first
          | exact h.elim
          | (dsimp only at second ⊢; rw [second trivial]; first | done | rfl | exact ih _ _ h)
      all_goals simp_all
    case call key arguments =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h
      · simp_all
      · next is =>
        simp only [is]
        split at h
        · exact h.elim
        · next found =>
          try simp only [found]
          split at h
          · next fits =>
            rw [ite_eq_left fits, ite_eq_left fits, filled_with, ih _ _ (by generalize run program depth _ _ = r at h ⊢; rcases r with ⟨_, _ | _⟩ <;> first | trivial | exact h)]
            rfl
          · exact h.elim
    case apply function arguments =>
      rw [all _ _ (by intro ending e; revert h; split <;> simp_all)]
      split at h
      · simp_all
      · next is =>
        simp only [is]
        split at h
        · exact h.elim
        · next found =>
          try simp only [found]
          split at h
          · next fits =>
            rw [ite_eq_left fits, ite_eq_left fits, filled_with, ih _ _ (by generalize run program depth _ _ = r at h ⊢; rcases r with ⟨_, _ | _⟩ <;> first | trivial | exact h)]
            rfl
          · exact h.elim
      · exact h.elim

/-- Other objects have the same wherever these show one. -/
def Sees (objects others : List Object) : Prop := ∀ {address : Nat} {object : Object}, objects[address]? = some object → object ≠ .hidden → others[address]? = some object
theorem Sees.more {objects : List Object} (more : List Object) : Sees objects (objects ++ more) := fun there _ => by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there
theorem Sees.then {one two three : List Object} (first : Sees one two) (next : Sees two three) : Sees one three := fun there seen => next (first there seen) seen

/-- The objects but these. -/
def hide (places : Nat → Bool) (objects : List Object) : List Object := objects.mapIdx fun address object => if places address then .hidden else object
/-- The state with these of its objects hidden. -/
def State.hiding (places : Nat → Bool) (state : State) : State := { state with objects := hide places state.objects }
theorem State.hiding_sees {places : Nat → Bool} {state : State} : Sees (state.hiding places).objects state.objects := by
  intro address object there seen
  simp only [State.hiding, hide, List.getElem?_mapIdx, Option.map_eq_some_iff] at there
  obtain ⟨_, at_, is⟩ := there
  split at is
  · exact absurd is.symm seen
  · exact is ▸ at_
/-- A state is what it hides put back. -/
theorem State.hiding_filled (places : Nat → Bool) (state : State) : (state.hiding places).filled (fun address => state.objects[address]?.getD .hidden) = state := by
  have : ((state.hiding places).filled (fun address => state.objects[address]?.getD .hidden)).objects = state.objects := by
    apply List.ext_getElem?
    intro address
    simp only [State.hiding, hide, State.filled, List.getElem?_mapIdx]
    cases state.objects[address]? with
    | none => rfl
    | some object => simp only [Option.map_some, Option.getD_some]; split <;> first | rfl | (cases object <;> rfl)
  exact congrArg (fun objects => { state with objects }) this
/-- A change of what is hidden is not seen. -/
theorem State.hiding_set {places : Nat → Bool} {state : State} {address : Nat} {object : Object} (there : places address = true) :
    ({ state with objects := state.objects.set address object } : State).hiding places = state.hiding places := by
  have : (({ state with objects := state.objects.set address object } : State).hiding places).objects = (state.hiding places).objects := by
    apply List.ext_getElem?
    intro place
    simp only [State.hiding, hide, List.getElem?_mapIdx]
    by_cases is : address = place
    · subst is
      by_cases low : address < state.objects.length
      · simp [there, low]
      · simp [low]
    · rw [List.getElem?_set_ne is]
  exact congrArg (fun objects => { state with objects }) this
/-- What a call does where some objects are hidden it does where they are not. -/
theorem Calls.beside {program : Program} {key : String} {values : List Value} {state : State} {post : Post} {held : List (String × Value)} (h : Calls program key values state post held)
    (clear : ∀ outcome after, post outcome after → outcome.clear) (room : program.room = .endless := by rfl) [Whole program] :
    Calls program key values (state.filled under) (fun outcome after => ∃ inner, after = inner.filled under ∧ post outcome inner) held := by
  obtain ⟨function, after, outcome, known, fits, ⟨ended, depth, ran⟩, over, holds⟩ := h.ends
  have open_ : outcome.clear := by
    have := clear _ _ holds
    cases outcome <;> first | trivial | exact this
  refine .inr ⟨function, after.filled under, outcome, known, fits, ⟨ended, depth, ?_⟩, over, _, rfl, holds⟩
  rw [filled_with, run_filled program room depth _ _ (by rw [ran]; exact open_), ran]
rests_on Calls.beside
end Language.Forms
