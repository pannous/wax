/- A program starts without the constants the checker keeps: each is made at its first read. What holds where all of them stand holds
   of the program as it runs: it makes a new environment, and each statement that ends leaves one from which the next may start. -/
import mirrored
import fresh_environment
import whole_environment
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {r : Roll} {places : List Nat} {theirs : String → List Nat} {state other after : State}

/-! ### Runs alike -/

theorem _root_.Language.Forms.EndsLike.shallow {one two : Outcome} (h : EndsLike places one two) (deep : one ≠ .deeper) (sound : ∀ why, one ≠ .stuck why) : two ≠ .deeper := by
  cases h <;> first | exact absurd rfl (sound _) | exact absurd rfl deep | (intro is; cases is)
/-- A form that ends in one of two alike states ends alike in the other. -/
theorem ends_like {form : Form} {outcome : Outcome} (h : Forms.Alike checker_constants theirs places state other) (fine : form.Fine checker_constants) (ends : Ends exported state form after outcome) (sound : ∀ why, outcome ≠ .stuck why) :
    ∃ more after' outcome', Ends exported other form after' outcome' ∧ Forms.Alike checker_constants theirs (places ++ more) after after' ∧ EndsLike (places ++ more) outcome outcome' := by
  obtain ⟨deep, depth, gives⟩ := ends
  have follows := run_like checker_constants_made depth form h fine
  rw [gives] at follows
  obtain ⟨why, stuck⟩ | deeper | ⟨more, alike, like⟩ := follows
  · exact absurd stuck (sound why)
  · exact absurd deeper deep
  · refine ⟨more, _, _, ⟨like.shallow deep sound, depth, rfl⟩, alike, like⟩
/-- So does a call of a function. -/
theorem runs_like {key : String} {values others : List Value} {outcome : Outcome} (h : Forms.Alike checker_constants theirs places state other) (all : AllLike places values others) (runs : Runs exported state key values after outcome) (sound : ∀ why, outcome ≠ .stuck why) :
    ∃ more after' outcome', Runs exported other key others after' outcome' ∧ Forms.Alike checker_constants theirs (places ++ more) after after' ∧ EndsLike (places ++ more) outcome outcome' := by
  obtain ⟨deep, depth, function, last, ending, known, long, gives, rfl, rfl⟩ := runs
  have follows := (run_like checker_constants_made depth function.body (h.localed (HeldLike.zip function.parameters all)) (checker_constants_made.fine _ _ known)).called h.locals
  rw [gives] at follows
  obtain ⟨why, stuck⟩ | deeper | ⟨more, alike, like⟩ := follows
  · exact absurd stuck (sound why)
  · exact absurd deeper deep
  · refine ⟨more, _, _, ⟨like.shallow deep sound, depth, function, _, _, known, long.trans all.length.symm, rfl, rfl, rfl⟩, alike, like⟩
rests_on runs_like

/-! ### The constants made -/

theorem range_at {n count at_ : Nat} (low : at_ < count) : (places ++ List.range' n count)[places.length + at_]? = some (n + at_) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; simp [low]
theorem Level.held_itself (level : Level) : Like places level.held level.held := by
  induction level with
  | zero => exact .case _ .nil
  | successor _ ih => exact .case _ (.cons ih .nil)
  | max _ _ ih jh | imax _ _ ih jh => exact .case _ (.cons ih (.cons jh .nil))
  | parameter _ => exact .case _ (.cons (.text _) .nil)
theorem AllLike.itself {values : List Value} (all : values.all Value.plain) : AllLike places values values := by
  induction values with
  | nil => exact .nil
  | cons _ _ ih => simp only [List.all_cons, Bool.and_eq_true] at all; exact .cons (Like.itself all.1) (ih all.2)
theorem sized_even (key : String) (form : Form) (limbs : List Nat) : (sized key form limbs).Even := by
  refine ⟨fun n => rfl, fun places n => .object ?_, fun places n at_ low => ?_⟩
  · exact range_at (by simp [sized, sized_objects])
  · match at_, low with
    | 0, _ => exact ⟨_, _, rfl, rfl, .list (AllLike.itself (by simp [digits, Value.plain]))⟩
    | 1, _ => exact ⟨_, _, rfl, rfl, .record _ (.cons (.object (range_at (at_ := 0) (by simp [sized, sized_objects]))) .nil)⟩
    | n + 2, low => exact absurd low (by simp [sized, sized_objects])
theorem constants_even : ∀ constant ∈ checker_constants, constant.Even := by
  simp only [checker_constants, List.forall_mem_cons]
  refine ⟨sized_even _ _ _, sized_even _ _ _, sized_even _ _ _, ⟨fun n => rfl, fun places n => .object (range_at (at_ := 0) (by simp)), fun places n at_ low => ?_⟩, ⟨fun n => rfl, fun places n => Level.held_itself _, fun places n at_ low => absurd low (by simp)⟩,
    ⟨fun n => rfl, fun places n => .object (range_at (at_ := 0) (by simp)), fun places n at_ low => ?_⟩, by simp⟩
  · match at_, low with
    | 0, _ => exact ⟨_, _, rfl, rfl, .record _ (.cons (.case _ (.cons (Level.held_itself _) .nil)) (.cons (.int _) (.cons (.int _) (.cons (.truth _) (.cons (.truth _) .nil)))))⟩
    | n + 1, low => simp at low
  · match at_, low with
    | 0, _ => exact ⟨_, _, rfl, rfl, .list (AllLike.itself rfl)⟩
    | n + 1, low => simp at low
theorem constants_single : (checker_constants.map (·.key)).Nodup := by decide
rests_on constants_even

/-! ### A program's start -/

/-- What a program has when it makes its first environment: the zero and the table of rows, which its first statements share, and none of
the constants yet. -/
structure Primed (state : State) : Prop where
  bounded : state.bounded
  none : ∃ value, state.globals.lookup (shared% "ZERO" ∈ "divided (Magnitude, Magnitude) -> Division") = some value ∧ Whole state.objects 0 value
  rows : ∃ rows, state.globals.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows state.objects rows
  unset : ∀ constant ∈ checker_constants, state.globals.lookup constant.key = .none
theorem Primed.warm (h : Primed state) : (∃ theirs, Forms.Alike checker_constants theirs (List.range state.objects.length) state (state.warm checker_constants)) ∧
    Constants (state.warm checker_constants).objects (state.warm checker_constants).globals ∧ LevelsKept (state.warm checker_constants).objects (state.warm checker_constants).globals ∧
    ∃ rows, (state.warm checker_constants).globals.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows (state.warm checker_constants).objects rows := by
  obtain ⟨alike, others, ⟨more, grown⟩, each⟩ := (Forms.Alike.itself (constants := checker_constants) h.bounded).warms checker_constants (fun _ is => is) constants_even constants_single fun c is => ⟨h.unset c is, h.unset c is⟩
  have sees : Sees state.objects (state.warm checker_constants).objects := by rw [grown]; exact Sees.more _
  generalize state.warm checker_constants = warm at *
  obtain ⟨zero, zero_is, zero_⟩ := h.none
  obtain ⟨rows, rows_is, rows_⟩ := h.rows
  have whole : ∀ {n : Nat} {limbs : List Nat} {at_ : Nat}, worth limbs = n → Bounded limbs → Topped limbs → (∀ (place : Nat) object, (sized_objects limbs at_)[place]? = some object → warm.objects[at_ + place]? = some object) → Whole warm.objects n (.object (at_ + 1)) :=
    fun is bounded topped there => ⟨_, ⟨_, _, rfl, there 1 _ rfl, there 0 _ rfl, trivial⟩, is, bounded, topped⟩
  simp only [checker_constants, List.forall_mem_cons, sized] at each
  obtain ⟨⟨a, a_is, a_⟩, ⟨b, b_is, b_⟩, ⟨c, c_is, c_⟩, ⟨d, d_is, d_⟩, ⟨e, e_is, e_⟩, ⟨f, f_is, f_⟩, -⟩ := each
  refine ⟨alike, ⟨⟨zero, (others _ (by decide)).trans zero_is, zero_.seen sees⟩, ⟨_, a_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) a_⟩, ⟨_, b_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) b_⟩,
    ⟨_, c_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) c_⟩, ⟨_, d_is, ⟨_, _, _, rfl, d_ 0 _ rfl, rfl⟩⟩, e_is⟩, ⟨_, f_is, f_ 0 _ rfl⟩, rows, (others _ (by decide)).trans rows_is, rows_.seen sees⟩
rests_on Primed.warm

/-- The program's environment tells of this world. Its objects stand at `places` where `r` says what each of the environment's is, in the
state that had the checker's constants from the start. -/
def Started (world : World) (r : Roll) (places : List Nat) (state : State) : Prop := ∃ theirs warm, Forms.Alike checker_constants theirs places state warm ∧ Upright world r warm
/-- The program's objects but the environment's own. -/
def Roll.across (r : Roll) (places : List Nat) (objects : List Object) : List Object := hide (fun address => places[address]?.any r.own) objects
theorem _root_.Language.Forms.Alike.mirrors (h : Forms.Alike checker_constants theirs places state other) : Mirrors places (r.across places state.objects) (r.seen other.objects) := by
  intro address object there shown
  obtain ⟨open_, there⟩ := hidden_at there shown
  have low := (List.getElem?_eq_some_iff.mp there).1
  rw [← h.long] at low
  have at_ : places[address]? = some places[address] := List.getElem?_eq_getElem low
  obtain ⟨one, two, a, b, like⟩ := h.objects _ _ at_
  rw [there] at a; cases a
  rw [at_] at open_
  exact ⟨_, two, at_, shown_at b (by simpa using open_), like⟩
/-- An object the program has stands somewhere in the other state too. -/
theorem _root_.Language.Forms.Alike.stands (h : Forms.Alike checker_constants theirs places state other) {address : Nat} {object : Object} (there : (r.across places state.objects)[address]? = some object) (shown : object ≠ .hidden) : ∃ value, Like places (.object address) value :=
  let ⟨_, _, at_, _⟩ := h.mirrors address object there shown; ⟨_, .object at_⟩
theorem Offers.stands {declared : Declared} {law : Bool} {offered : Option Term} {d : Value} (h : Offers (r.across places state.objects) declared law offered d) (alike : Forms.Alike checker_constants theirs places state other) : ∃ value, Like places d value :=
  let ⟨_, _, _, _, _, is, there, _⟩ := h; is ▸ alike.stands there (by nofun)
theorem Writes.stands {block : WrittenBlock} {w : Value} (h : Writes (r.across places state.objects) block w) (alike : Forms.Alike checker_constants theirs places state other) : ∃ value, Like places w value :=
  let ⟨_, _, _, is, there, _⟩ := h; is ▸ alike.stands there (by nofun)
theorem Held.stands {term : Term} {x : Value} (h : Held (r.across places state.objects) term x) (alike : Forms.Alike checker_constants theirs places state other) : ∃ value, Like places x value := by
  unfold Held at h; obtain ⟨_, _, _, is, there, _⟩ := h; exact is ▸ alike.stands there (by nofun)
theorem new_apart {n : Nat} {waits : Bool} {objects : List Object} (long : objects.length = n) : Sees objects ((Roll.new n waits).seen objects) := by
  intro address object there _
  have low := (List.getElem?_eq_some_iff.mp there).1
  refine shown_at there (Bool.eq_false_iff.mpr fun own => ?_)
  obtain ⟨p, among⟩ := Roll.own_is.mp own
  cases p <;> simp [Roll.places, Roll.new, spread] at among <;> omega

/-- The program makes its environment: it tells of the empty world. -/
theorem environment_started (waits : Bool) {value : Value} (h : Primed state) (ends : Ends exported state (called% "Environment") after (.value value)) :
    ∃ r places, r.waits = waits ∧ Like places value (.object r.record) ∧ Started World.empty r places after := by
  obtain ⟨⟨theirs, alike⟩, constants, levels, rows, rows_is, rows_⟩ := h.warm
  obtain ⟨more, after', outcome', ends', alike', like⟩ := ends_like alike (fine_without _ (by decide)) ends (by nofun)
  have apart : Sees (state.warm checker_constants).objects ((Roll.new (state.warm checker_constants).objects.length waits).seen (state.warm checker_constants).objects) := new_apart (waits := waits) (rfl : (state.warm checker_constants).objects.length = _)
  obtain ⟨last, outcome, ends'', gives⟩ := (does_meets _ (environment_new waits _ ⟨⟨rows, rows_is, rows_.seen apart⟩, constants.seen apart⟩ (let ⟨place, is, there⟩ := levels; ⟨place, is, apart there (by nofun)⟩))).ends
  obtain ⟨rfl, rfl⟩ := ends_once ends' ends''
  cases like with | value like =>
    obtain ⟨rfl, upright, -⟩ := gives
    exact ⟨_, _, rfl, like, theirs, _, alike', upright⟩
rests_on environment_started

/-! ### Each statement leaves a start for the next -/

variable {names : List String} {written : WrittenBlock} {equality : Int} {declared : Declared} {law : Bool} {offered : Option Term} {d e value : Value}
/-- A declaration checked by itself that ends is let in where the rules license it, and the next statement may start. -/
theorem declared_started (core : Bool) (h : Started world r places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (runs : Runs exported state (key% "declared (Environment, Declaration, bool) -> int") [e, d, .truth core] after (.value value)) :
    ∃ (id : Int) (more : List Nat), value = .int id ∧ world.Free id declared ∧ Licensed world .none declared.type law offered ∧ world.Within (world.with id declared) ∧ Started (world.with id declared) r (places ++ more) after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨d', like⟩ := offers.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like (.cons (.truth core) .nil))) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨id, rfl, ⟨free, licensed, -⟩, within, goes⟩ := declared_onward core upright (offers.like alike.mirrors like) runs'
    exact ⟨id, more, by cases same; rfl, free, licensed, within, theirs, _, alike', goes⟩
rests_on declared_started
/-- So is what is promised. -/
theorem promise_started (waits : r.waits = true) (core named : Bool) (assumed : declared.kind = .postulate) (h : Started world r places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (runs : Runs exported state (key% "promise (Environment, Declaration, bool, bool) -> ø") [e, d, .truth core, .truth named] after (.value value)) :
    ∃ (id : Int) (more : List Nat), world.Free id declared ∧ Licensed world .none declared.type law offered ∧ world.Within (world.with id declared) ∧ Started (world.with id declared) r (places ++ more) after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨d', like⟩ := offers.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like (.cons (.truth core) (.cons (.truth named) .nil)))) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨id, ⟨free, licensed, -⟩, within, goes⟩ := promise_onward waits core named assumed upright (offers.like alike.mirrors like) runs'
    exact ⟨id, more, free, licensed, within, theirs, _, alike', goes⟩
rests_on promise_started
/-- A block of types is let in with all its cases and recursors, as the rules make them. -/
theorem inductive_started {w levels : Value} (calm : r.waits = false) (core : Bool) (h : Started world r places state) (env : Like places e (.object r.record)) (writes : Writes (r.across places state.objects) written w) (levelled : Levelled (r.across places state.objects) levels w)
    (named : Items (r.across places state.objects) (names.map .text) levels) (runs : Runs exported state (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [e, w, .truth core] after (.value value)) :
    ∃ (larger : World) (more : List Nat) (warm warm' : State), BlockLetIn world r names written warm warm' ∧ world.Within larger ∧ Started larger r (places ++ more) after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨w', like⟩ := writes.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like (.cons (.truth core) .nil))) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨levels', levelled', like'⟩ := levelled.like alike.mirrors like
    obtain ⟨let_in, larger, within, goes⟩ := inductive_onward calm core upright (writes.like alike.mirrors like) levelled' (alike.mirrors.plain (by simp [Value.plain]) named like') runs'
    exact ⟨larger, more, _, _, let_in, within, theirs, _, alike', goes⟩
rests_on inductive_started
/-- And so are the quotients. -/
theorem quotients_started {others : List Level} {x : Value} (calm : r.waits = false) (h : Started world r places state) (env : Like places e (.object r.record)) (hx : Held (r.across places state.objects) (.constant equality others) x)
    (runs : Runs exported state (key% "quotients_declared (Environment, Term) -> ø") [e, x] after (.value value)) :
    ∃ (larger : World) (more : List Nat) (warm warm' : State), QuotientsLetIn world r equality warm warm' ∧ world.Within larger ∧ Started larger r (places ++ more) after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨x', like⟩ := hx.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like .nil)) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨let_in, larger, within, goes⟩ := quotients_onward calm upright (hx.like alike.mirrors like) runs'
    exact ⟨larger, more, _, _, let_in, within, theirs, _, alike', goes⟩
rests_on quotients_started
end Language.Kernel
