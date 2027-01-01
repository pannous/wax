/- A program starts without the constants the checker keeps: each is made at its first read. What holds where all of them stand holds
   of the program as it runs: it makes a new environment, and each statement that ends leaves one from which the next may start. -/
import mirrored
import fresh_environment
import whole_environment
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {r : Roll} {waits : Int → Prop} {all : Dependences} {places : List Nat} {theirs : String → List Nat} {state other after : State}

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
theorem quantified_even (key : String) (form : Form) (id : Int) (binder : String) : Constant.Even ⟨key, form, fun _ => [.record "Quantified" [("id", .int id), ("binder", .text binder)]], .object⟩ := by
  refine ⟨fun n => rfl, fun places n => .object (range_at (at_ := 0) (by simp)), fun places n at_ low => ?_⟩
  match at_, low with
  | 0, _ => exact ⟨_, _, rfl, rfl, .record _ (.cons (.int _) (.cons (.text _) .nil))⟩
  | n + 1, low => simp at low
theorem constants_even : ∀ constant ∈ checker_constants, constant.Even := by
  simp only [checker_constants, List.forall_mem_cons]
  refine ⟨sized_even _ _ _, sized_even _ _ _, sized_even _ _ _, sized_even _ _ _, ⟨fun n => rfl, fun places n => .object (range_at (at_ := 0) (by simp)), fun places n at_ low => ?_⟩, ⟨fun n => rfl, fun places n => Level.held_itself _, fun places n at_ low => absurd low (by simp)⟩,
    ⟨fun n => rfl, fun places n => .object (range_at (at_ := 0) (by simp)), fun places n at_ low => ?_⟩, quantified_even _ _ _ _, quantified_even _ _ _ _, ⟨fun n => rfl, fun places n => .object (range_at (at_ := 0) (by simp)), fun places n at_ low => ?_⟩, by simp⟩
  · match at_, low with
    | 0, _ => exact ⟨_, _, rfl, rfl, .record _ (.cons (.case _ (.cons (Level.held_itself _) .nil)) (.cons (.int _) (.cons (.int _) (.cons (.truth _) (.cons (.truth _) .nil)))))⟩
    | n + 1, low => simp at low
  · match at_, low with
    | 0, _ => exact ⟨_, _, rfl, rfl, .list (AllLike.itself rfl)⟩
    | n + 1, low => simp at low
  · match at_, low with
    | 0, _ => exact ⟨_, _, rfl, rfl, .list (AllLike.itself rfl)⟩
    | n + 1, low => simp at low
theorem constants_single : (checker_constants.map (·.key)).Nodup := by decide
rests_on constants_even

/-! ### A program's start -/

/-- What a program has when it makes its first environment: the table of rows, which its first statements share, and none of
the constants yet. -/
structure Primed (state : State) : Prop where
  bounded : state.bounded
  rows : ∃ rows, state.globals.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows state.objects rows
  unset : ∀ constant ∈ checker_constants, state.globals.lookup constant.key = .none
theorem Primed.warm (h : Primed state) : (∃ theirs, Forms.Alike checker_constants theirs (List.range state.objects.length) state (state.warm checker_constants)) ∧
    Constants (state.warm checker_constants).objects (state.warm checker_constants).globals ∧ ListsKept (state.warm checker_constants).objects (state.warm checker_constants).globals ∧
    ∃ rows, (state.warm checker_constants).globals.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows (state.warm checker_constants).objects rows := by
  obtain ⟨alike, others, ⟨more, grown⟩, each⟩ := (Forms.Alike.itself (constants := checker_constants) h.bounded).warms checker_constants (fun _ is => is) constants_even constants_single fun c is => ⟨h.unset c is, h.unset c is⟩
  have sees : Sees state.objects (state.warm checker_constants).objects := by rw [grown]; exact Sees.more _
  generalize state.warm checker_constants = warm at *
  obtain ⟨rows, rows_is, rows_⟩ := h.rows
  have whole : ∀ {n : Nat} {limbs : List Nat} {at_ : Nat}, worth limbs = n → Bounded limbs → Topped limbs → (∀ (place : Nat) object, (sized_objects limbs at_)[place]? = some object → warm.objects[at_ + place]? = some object) → Whole warm.objects n (.object (at_ + 1)) :=
    fun is bounded topped there => ⟨_, ⟨_, _, rfl, there 1 _ rfl, there 0 _ rfl, trivial⟩, is, bounded, topped⟩
  simp only [checker_constants, List.forall_mem_cons, sized] at each
  obtain ⟨⟨z, z_is, z_⟩, ⟨a, a_is, a_⟩, ⟨b, b_is, b_⟩, ⟨c, c_is, c_⟩, ⟨d, d_is, d_⟩, ⟨e, e_is, e_⟩, ⟨f, f_is, f_⟩, ⟨g, g_is, g_⟩, ⟨i, i_is, i_⟩, ⟨j, j_is, j_⟩, -⟩ := each
  refine ⟨alike, ⟨⟨_, z_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) z_⟩, ⟨_, a_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) a_⟩, ⟨_, b_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) b_⟩,
    ⟨_, c_is, whole (by decide) (by simp [Bounded]) (by simp [Topped]) c_⟩, ⟨_, d_is, ⟨_, _, _, rfl, d_ 0 _ rfl, rfl⟩⟩, e_is, ⟨_, g_is, ⟨_, rfl, g_ 0 _ rfl⟩⟩, ⟨_, i_is, ⟨_, rfl, i_ 0 _ rfl⟩⟩⟩, ⟨⟨_, f_is, f_ 0 _ rfl⟩, _, j_is, j_ 0 _ rfl⟩, rows, (others _ (by decide)).trans rows_is, rows_.seen sees⟩
rests_on Primed.warm

/-- The program's environment tells of this world. Its objects stand at `places` where `r` says what each of the environment's is, in the
state that had the checker's constants from the start. These ids are promises whose declarations may come, and this is what each declaration depends on. -/
def Started (world : World) (r : Roll) (waits : Int → Prop) (all : Dependences) (places : List Nat) (state : State) : Prop := ∃ theirs warm, Forms.Alike checker_constants theirs places state warm ∧ Upright world r waits all warm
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
theorem new_apart {n : Nat} {objects : List Object} (long : objects.length = n) : Sees objects ((Roll.new n).seen objects) := by
  intro address object there _
  have low := (List.getElem?_eq_some_iff.mp there).1
  refine shown_at there (Bool.eq_false_iff.mpr fun own => ?_)
  obtain ⟨p, among⟩ := Roll.own_is.mp own
  cases p <;> simp [Roll.places, Roll.new, spread] at among <;> omega

/-- This value is an environment that tells of the empty world, from which a first statement may start. -/
def EnvironmentStarts (after : State) (value : Value) : Prop := ∃ r places, Like places value (.object r.record) ∧ Started World.empty r (fun _ => False) (fun _ => none) places after
/-- The program makes its environment: it tells of the empty world. -/
theorem environment_started {value : Value} (h : Primed state) (ends : Ends exported state (called% "Environment") after (.value value))  : EnvironmentStarts after value := by
  obtain ⟨⟨theirs, alike⟩, constants, levels, rows, rows_is, rows_⟩ := h.warm
  obtain ⟨more, after', outcome', ends', alike', like⟩ := ends_like alike (fine_without _ (by decide)) ends (by nofun)
  have apart : Sees (state.warm checker_constants).objects ((Roll.new (state.warm checker_constants).objects.length).seen (state.warm checker_constants).objects) := new_apart (rfl : (state.warm checker_constants).objects.length = _)
  obtain ⟨last, outcome, ends'', gives⟩ := (does_meets _ (environment_new _ ⟨⟨rows, rows_is, rows_.seen apart⟩, constants.seen apart⟩ (levels.seen apart))).ends
  obtain ⟨rfl, rfl⟩ := ends_once ends' ends''
  cases like with | value like =>
    obtain ⟨rfl, upright, -⟩ := gives
    exact ⟨_, _, like, theirs, _, alike', upright⟩
rests_on environment_started

/-! ### Each statement leaves a start for the next -/

/-- The log of this environment calls this id's declaration Fail. -/
def Fails (objects : List Object) (e : Value) (id : Int) : Prop := ∃ (record log address : Nat) (parts fields : List (String × Value)) (items : List Value), e = .object record ∧ objects[record]? = some (.record "Environment" parts) ∧ parts.lookup "log" = some (.object log) ∧ objects[log]? = some (.list items) ∧
  items[(id - 1).toNat]? = some (.object address) ∧ objects[address]? = some (.record "Declaration" fields) ∧ fields.lookup "name" = some (.text "Fail")
theorem axiomatic_like {objects others : List Object} {declared : Declared} {law : Bool} {offered : Option Term} {d d' : Value} (h : Mirrors places objects others) (offers : Offers objects declared law offered d) (like : Like places d d') : Axiomatic objects d ↔ Axiomatic others d' := by
  obtain ⟨address, name, levels, type, kind, rfl, there, -⟩ := offers
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  constructor
  · rintro ⟨_, _, ⟨⟩, at_, is⟩
    cases there.symm.trans at_
    rcases fields.lookup "kind" with ⟨none_, -⟩ | ⟨_, _, a, b, same⟩
    · rw [none_] at is; cases is
    · cases a.symm.trans is; cases same with | case _ items => cases items; exact ⟨_, _, rfl, here, b⟩
  · rintro ⟨_, _, ⟨⟩, at_, is⟩
    cases here.symm.trans at_
    rcases fields.lookup "kind" with ⟨-, none_⟩ | ⟨_, _, a, b, same⟩
    · rw [none_] at is; cases is
    · cases b.symm.trans is; cases same with | case _ items => cases items; exact ⟨_, _, rfl, there, a⟩
theorem fails_like {e : Value} {id : Int} {declared : Declared} (h : Forms.Alike checker_constants theirs places state other) (env : Like places e (.object r.record)) (enrolled : Enrolled world r other.objects) (known : world.declared id = some declared) : Fails state.objects e id ↔ r.Fails other.objects id := by
  obtain ⟨parts, record_there, told⟩ := enrolled.facts .record
  obtain ⟨items, list_there, each, long, -⟩ := enrolled.facts .log
  have low := (long id declared known).1
  cases env with | @object record _ at_ =>
  obtain ⟨_, _, a, b, same⟩ := h.objects _ _ at_
  cases record_there.symm.trans b
  cases same with | record _ fields =>
  obtain ⟨-, none_⟩ | ⟨log, _, log_is, c, same⟩ := fields.lookup "log"
  · rw [told.log] at none_; cases none_
  cases c.symm.trans told.log
  cases same with | object log_at =>
  obtain ⟨_, _, a', b, same⟩ := h.objects _ _ log_at
  cases list_there.symm.trans b
  cases same with | list alike =>
  have each := each id
  constructor
  · rintro ⟨_, _, address, _, named, _, ⟨⟩, x, y, z, item, there, fail⟩
    cases a.symm.trans x; cases log_is.symm.trans y; cases a'.symm.trans z
    obtain ⟨none_, -⟩ | ⟨_, _, one, two, same⟩ := alike.at (id - 1).toNat
    · rw [item] at none_; cases none_
    cases one.symm.trans item
    obtain ⟨_, _, ⟨address', _, _, _, _, is, seen, -⟩, -⟩ := each _ low two
    subst is
    cases same with | object at_' =>
    obtain ⟨_, _, a, b, same⟩ := h.objects _ _ at_'
    cases a.symm.trans there
    cases (hidden_at seen (by nofun)).2.symm.trans b
    cases same with | record _ fields =>
    obtain ⟨none_, -⟩ | ⟨_, _, one, is, same⟩ := fields.lookup "name"
    · rw [fail] at none_; cases none_
    cases one.symm.trans fail; cases same
    exact ⟨_, _, _, list_there, two, seen, is⟩
  · rintro ⟨_, _, named, z, item, seen, fail⟩
    cases list_there.symm.trans z
    obtain ⟨-, none_⟩ | ⟨_, _, one, two, same⟩ := alike.at (id - 1).toNat
    · rw [item] at none_; cases none_
    cases two.symm.trans item
    cases same with | object at_' =>
    obtain ⟨_, _, there, b, same⟩ := h.objects _ _ at_'
    cases (hidden_at seen (by nofun)).2.symm.trans b
    cases same with | record _ fields =>
    obtain ⟨-, none_⟩ | ⟨_, _, is, two, same⟩ := fields.lookup "name"
    · rw [fail] at none_; cases none_
    cases two.symm.trans fail; cases same
    exact ⟨_, _, _, _, _, _, rfl, a, log_is, a', one, there, is⟩
rests_on fails_like

/-- Where the environment that stands has an id under a name, the program's own has it there. -/
theorem under_like {e : Value} {name : String} {id : Int} (h : Forms.Alike checker_constants theirs places state other) (env : Like places e (.object r.record)) (is : Under other.objects (.object r.record) name id) : Under state.objects e name id := by
  obtain ⟨field, one_, _, parts, map, keys, values, slots, ks, vs, place, ⟨⟩, there, reads, map_there, keys_there, values_there, key, value⟩ := is
  cases env with | @object record _ at_ =>
  obtain ⟨_, _, a, b, same⟩ := h.objects _ _ at_
  cases there.symm.trans b
  cases same with | record _ fields =>
  obtain ⟨-, none_⟩ | ⟨_, _, map_is, c, same⟩ := fields.lookup field
  · rw [reads] at none_; cases none_
  cases c.symm.trans reads
  cases same with | object map_at =>
  obtain ⟨_, _, a', b, same⟩ := h.objects _ _ map_at
  cases map_there.symm.trans b
  cases same with | record _ fields =>
  cases fields with | cons one rest => cases rest with | cons two rest => cases rest with | cons three rest =>
  cases rest
  cases one with | object keys_at =>
  cases two with | object values_at =>
  obtain ⟨_, _, k, b, same⟩ := h.objects _ _ keys_at
  cases keys_there.symm.trans b
  cases same with | list keys_like =>
  obtain ⟨_, _, v, b, same⟩ := h.objects _ _ values_at
  cases values_there.symm.trans b
  cases same with | list values_like =>
  obtain ⟨-, none_⟩ | ⟨_, _, key', c, same⟩ := keys_like.at place
  · rw [key] at none_; cases none_
  cases c.symm.trans key; cases same
  obtain ⟨-, none_⟩ | ⟨_, _, value', c, same⟩ := values_like.at place
  · rw [value] at none_; cases none_
  cases c.symm.trans value; cases same
  exact ⟨field, one_, _, _, _, _, _, _, _, _, place, rfl, a, map_is, a', k, v, key', value'⟩
rests_on under_like
/-- The name the declaration stands under in the program's own store is the one it has where the environment stands. -/
theorem Bears.unlike {objects others : List Object} {declared : Declared} {law : Bool} {offered : Option Term} {d d' : Value} {name : String} (is : Bears others d' name) (offers : Offers objects declared law offered d) (h : Mirrors places objects others) (like : Like places d d') : Bears objects d name := by
  obtain ⟨address, _, _, _, _, rfl, there, -⟩ := offers
  obtain ⟨place, kept, rfl, here, fields⟩ := h.record there like
  obtain ⟨_, _, ⟨⟩, at_, is⟩ := is
  cases here.symm.trans at_
  rcases fields.lookup "name" with ⟨-, none_⟩ | ⟨_, _, a, b, same⟩
  · rw [none_] at is; cases is
  · cases b.symm.trans is; cases same; exact ⟨_, _, rfl, there, a⟩

variable {names : List String} {written : WrittenBlock} {equality : Int} {declared : Declared} {law : Bool} {offered : Option Term} {d e value : Value}
/-- The declaration `d` stands under its id in the environment `e`, licensed by the rules, and the next statement may start. -/
def DeclaredStarts (world : World) (r : Roll) (waits : Int → Prop) (all : Dependences) (places : List Nat) (state : State) (declared : Declared) (law : Bool) (offered : Option Term) (d e : Value) (after : State) (value : Value) : Prop :=
  ∃ (id : Int) (more : List Nat), value = .int id ∧ world.Free id declared ∧ Licensed world .none declared law offered ∧ world.Within (world.with id declared) ∧ world.Became all waits (world.with id declared) (all.with id ⟨Uses (declared.type :: offered.toList), Axiomatic (r.across places state.objects) d ∨ Fails after.objects e id⟩) (fun other => waits other ∧ other ≠ id) ∧
    Started (world.with id declared) r (fun other => waits other ∧ other ≠ id) (all.with id ⟨Uses (declared.type :: offered.toList), Axiomatic (r.across places state.objects) d ∨ Fails after.objects e id⟩) (places ++ more) after
/-- A declaration checked by itself that ends is let in where the rules license it, and the next statement may start. -/
theorem declared_started (core : Bool) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d)
    (runs : Runs exported state (key% "declared (Environment, Declaration, bool) -> int") [e, d, .truth core] after (.value value)) : DeclaredStarts world r waits all places state declared law offered d e after value := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨d', like⟩ := offers.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like (.cons (.truth core) .nil))) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨id, rfl, ⟨free, licensed, -⟩, within, became, goes⟩ := declared_onward core upright (offers.like alike.mirrors like) runs'
    have own := show (Axiomatic (r.across places state.objects) d ∨ Fails after.objects e id) = (Axiomatic (r.seen warm.objects) d' ∨ r.Fails after'.objects id) from propext (or_congr (axiomatic_like alike.mirrors offers like) (fails_like (r := r.rooted _ _ _) alike' env.on goes.enrolled World.with_here))
    exact ⟨id, more, by cases same; rfl, free, licensed, within, own ▸ became, theirs, _, alike', own ▸ goes⟩
rests_on declared_started
/-- What is promised stands under its id, an axiom that waits for its declaration, and the next statement may start. -/
def PromiseStarts (world : World) (r : Roll) (waits : Int → Prop) (all : Dependences) (places : List Nat) (declared : Declared) (law : Bool) (offered : Option Term) (after : State) : Prop :=
  ∃ (id : Int) (more : List Nat), world.Free id declared ∧ Licensed world .none declared law offered ∧ world.Within (world.with id declared) ∧ world.Became all waits (world.with id declared) (all.with id ⟨Uses [declared.type], True⟩) (fun other => waits other ∨ other = id) ∧ Started (world.with id declared) r (fun other => waits other ∨ other = id) (all.with id ⟨Uses [declared.type], True⟩) (places ++ more) after
/-- So is what is promised. -/
theorem promise_started (core named : Bool) (axiomatic : Axiomatic (r.across places state.objects) d) (bare : offered = none) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (offers : Offers (r.across places state.objects) declared law offered d) (promisable : ∀ name, Bears (r.across places state.objects) d name → Promisable name)
    (runs : Runs exported state (key% "promise (Environment, Declaration, bool, bool) -> ø") [e, d, .truth core, .truth named] after (.value value)) : PromiseStarts world r waits all places declared law offered after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨d', like⟩ := offers.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like (.cons (.truth core) (.cons (.truth named) .nil)))) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨id, ⟨free, licensed, -⟩, within, became, goes⟩ := promise_onward core named ((axiomatic_like alike.mirrors offers like).mp axiomatic) bare upright (offers.like alike.mirrors like) (fun name is => promisable name (is.unlike offers alike.mirrors like)) runs'
    exact ⟨id, more, free, licensed, within, became, theirs, _, alike', goes⟩
rests_on promise_started
/-- The block's types, cases and recursors stand in the environment as the rules make them, and the next statement may start. -/
def InductiveStarts (world : World) (r : Roll) (waits : Int → Prop) (all : Dependences) (places : List Nat) (names : List String) (written : WrittenBlock) (after : State) : Prop :=
  ∃ (added : List (Int × Entry)) (larger : World) (larger_all : Dependences) (more : List Nat) (value' : Value) (warm warm' : State), BlockLetIn world (r.rooted world waits all) names written value' warm warm' ∧ world.Within larger ∧ all.Blocked world names written added larger larger_all ∧ world.Became all waits larger larger_all (Unkept waits added) ∧ Started larger r (Unkept waits added) larger_all (places ++ more) after
/-- A block of types is let in with all its cases and recursors, as the rules make them, where only words for types wait under the name of a case: a type may keep a promise. -/
theorem inductive_started {called : String → Prop} {w levels : Value} (core : Bool) (h : Started world r waits all places state) (env : Like places e (.object r.record)) (writes : Writes (r.across places state.objects) written w) (called_ : BlockCalled called (r.across places state.objects) w) (clear_ : ∀ name id, called name → waits id → Under state.objects e name id → world.Word id) (levelled : Levelled (r.across places state.objects) levels w)
    (named : Items (r.across places state.objects) (names.map .text) levels) (runs : Runs exported state (key% "inductive_declared (Environment, InductiveBlock, bool) -> InductiveFacts") [e, w, .truth core] after (.value value)) : InductiveStarts world r waits all places names written after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨w', like⟩ := writes.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like (.cons (.truth core) .nil))) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨levels', levelled', like'⟩ := levelled.like alike.mirrors like
    obtain ⟨let_in, added, larger, between, within, blocked, became, goes⟩ := inductive_onward core upright (writes.like alike.mirrors like) (called_.like alike.mirrors like) (fun name id is waited under => clear_ name id is waited (under_like alike env under)) levelled' (alike.mirrors.plain (by simp [Value.plain]) named like') runs'
    exact ⟨added, larger, between, more, _, _, _, let_in, within, blocked, became, theirs, _, alike', goes⟩
rests_on inductive_started
/-- The quotients stand in the environment, and the next statement may start. -/
def QuotientsStart (world : World) (r : Roll) (waits : Int → Prop) (all : Dependences) (places : List Nat) (equality : Int) (after : State) : Prop :=
  ∃ (larger : World) (larger_all : Dependences) (more : List Nat) (warm warm' : State), QuotientsLetIn world (r.rooted world waits all) equality warm warm' ∧ world.Within larger ∧ (∃ added, all.Joined world Entry.Rests added larger_all) ∧ world.Became all waits larger larger_all waits ∧ Started larger r waits larger_all (places ++ more) after
/-- And so are the quotients. -/
theorem quotients_started {others : List Level} {x : Value} (h : Started world r waits all places state) (env : Like places e (.object r.record)) (hx : Held (r.across places state.objects) (.constant equality others) x)
    (runs : Runs exported state (key% "quotients_declared (Environment, Term) -> ø") [e, x] after (.value value)) : QuotientsStart world r waits all places equality after := by
  obtain ⟨theirs, warm, alike, upright⟩ := h
  obtain ⟨x', like⟩ := hx.stands alike
  obtain ⟨more, after', outcome', runs', alike', ends⟩ := runs_like alike (.cons env (.cons like .nil)) runs (by nofun)
  cases ends with | value same =>
    obtain ⟨let_in, larger, between, within, joined, became, goes⟩ := quotients_onward upright (hx.like alike.mirrors like) runs'
    exact ⟨larger, between, more, _, _, let_in, within, joined, became, theirs, _, alike', goes⟩
rests_on quotients_started
end Language.Kernel
