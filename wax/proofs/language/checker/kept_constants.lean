/- Where an object stands changes nothing about a run, nor does when a constant is made: a run that makes a constant at its first read
   ends as one that had it from the start. -/
import forms
import names
namespace Language.Forms
set_option maxHeartbeats 1000000

/-! ### Values that differ only in where their objects stand -/

mutual
/-- The second value is the first with the objects where `places` has them: `places[a]` is where the object at `a` stands. -/
inductive Like (places : List Nat) : Value → Value → Prop
  | int (n : Int) : Like places (.int n) (.int n)
  | bare (n : Int) : Like places (.bare n) (.bare n)
  | truth (truth : Bool) : Like places (.truth truth) (.truth truth)
  | text (text : String) : Like places (.text text) (.text text)
  | nothing : Like places .nothing .nothing
  | object {address other : Nat} : places[address]? = some other → Like places (.object address) (.object other)
  | case (word : String) {parts others : List Value} : AllLike places parts others → Like places (.case word parts) (.case word others)
  | function (key : String) {held others : List (String × Value)} : HeldLike places held others → Like places (.function key held) (.function key others)
inductive AllLike (places : List Nat) : List Value → List Value → Prop
  | nil : AllLike places [] []
  | cons {value other : Value} {values others : List Value} : Like places value other → AllLike places values others → AllLike places (value :: values) (other :: others)
inductive HeldLike (places : List Nat) : List (String × Value) → List (String × Value) → Prop
  | nil : HeldLike places [] []
  | cons {key : String} {value other : Value} {values others : List (String × Value)} : Like places value other → HeldLike places values others → HeldLike places ((key, value) :: values) ((key, other) :: others)
end
inductive ObjectLike (places : List Nat) : Object → Object → Prop
  | record (word : String) {fields others : List (String × Value)} : HeldLike places fields others → ObjectLike places (.record word fields) (.record word others)
  | list {items others : List Value} : AllLike places items others → ObjectLike places (.list items) (.list others)
  | hidden : ObjectLike places .hidden .hidden

variable {places more : List Nat} {program : Program}
mutual
theorem Like.on {value other : Value} (h : Like places value other) : Like (places ++ more) value other := match h with
  | .int n => .int n
  | .bare n => .bare n
  | .truth t => .truth t
  | .text t => .text t
  | .nothing => .nothing
  | .object is => .object (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp is).1]; exact is)
  | .case word parts => .case word parts.on
  | .function key held => .function key held.on
theorem AllLike.on {values others : List Value} (h : AllLike places values others) : AllLike (places ++ more) values others := match h with
  | .nil => .nil
  | .cons one rest => .cons one.on rest.on
theorem HeldLike.on {values others : List (String × Value)} (h : HeldLike places values others) : HeldLike (places ++ more) values others := match h with
  | .nil => .nil
  | .cons one rest => .cons one.on rest.on
end
theorem ObjectLike.on {object other : Object} (h : ObjectLike places object other) : ObjectLike (places ++ more) object other := match h with
  | .record word fields => .record word fields.on
  | .list items => .list items.on
  | .hidden => .hidden

/-! ### Lists of such values -/

theorem AllLike.length {values others : List Value} (h : AllLike places values others) : others.length = values.length := by
  induction values generalizing others with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ rest => simp [ih rest]
theorem AllLike.append {values others values' others' : List Value} (h : AllLike places values others) (g : AllLike places values' others') : AllLike places (values ++ values') (others ++ others') := by
  induction values generalizing others with
  | nil => cases h; exact g
  | cons _ _ ih => cases h with | cons one rest => exact .cons one (ih rest)
theorem AllLike.at {values others : List Value} (h : AllLike places values others) (n : Nat) : (values[n]? = none ∧ others[n]? = none) ∨ ∃ value other, values[n]? = some value ∧ others[n]? = some other ∧ Like places value other := by
  induction values generalizing others n with
  | nil => cases h; exact .inl (by simp)
  | cons _ _ ih => cases h with
    | cons one rest => cases n with
      | zero => exact .inr ⟨_, _, rfl, rfl, one⟩
      | succ n => simpa using ih rest n
theorem AllLike.drop {values others : List Value} (h : AllLike places values others) (n : Nat) : AllLike places (values.drop n) (others.drop n) := by
  induction n generalizing values others with
  | zero => exact h
  | succ n ih => cases h with | nil => exact .nil | cons _ rest => exact ih rest
theorem AllLike.take {values others : List Value} (h : AllLike places values others) (n : Nat) : AllLike places (values.take n) (others.take n) := by
  induction n generalizing values others with
  | zero => exact .nil
  | succ n ih => cases h with | nil => exact .nil | cons one rest => exact .cons one (ih rest)
theorem AllLike.set {values others : List Value} (h : AllLike places values others) (n : Nat) {value other : Value} (g : Like places value other) : AllLike places (values.set n value) (others.set n other) := by
  induction n generalizing values others with
  | zero => cases h with | nil => exact .nil | cons _ rest => exact .cons g rest
  | succ n ih => cases h with | nil => exact .nil | cons one rest => exact .cons one (ih rest)
theorem AllLike.last {values others : List Value} (h : AllLike places values others) : Like places (last values) (last others) := by
  simp only [Forms.last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h.length]
  obtain ⟨a, b⟩ | ⟨_, _, a, b, is⟩ := h.at (values.length - 1) <;> rw [a, b]
  · exact .nothing
  · exact is
theorem HeldLike.append {values others values' others' : List (String × Value)} (h : HeldLike places values others) (g : HeldLike places values' others') : HeldLike places (values ++ values') (others ++ others') := by
  induction values generalizing others with
  | nil => cases h; exact g
  | cons _ _ ih => cases h with | cons one rest => exact .cons one (ih rest)
theorem HeldLike.zip (names : List String) {values others : List Value} (h : AllLike places values others) : HeldLike places (names.zip values) (names.zip others) := by
  induction names generalizing values others with
  | nil => exact .nil
  | cons _ _ ih => cases h with | nil => exact .nil | cons one rest => exact .cons one (ih rest)
theorem HeldLike.lookup {values others : List (String × Value)} (h : HeldLike places values others) (key : String) :
    (values.lookup key = none ∧ others.lookup key = none) ∨ ∃ value other, values.lookup key = some value ∧ others.lookup key = some other ∧ Like places value other := by
  induction values generalizing others with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons _ _ ih => cases h with
    | @cons k _ _ _ _ one rest =>
      simp only [List.lookup_cons]
      cases key == k
      · exact ih rest
      · exact .inr ⟨_, _, rfl, rfl, one⟩
theorem HeldLike.replaced {values others : List (String × Value)} (h : HeldLike places values others) (key : String) {value other : Value} (g : Like places value other) : HeldLike places (replaced key value values) (replaced key other others) := by
  refine .cons g ?_
  induction values generalizing others with
  | nil => cases h; exact .nil
  | cons _ _ ih => cases h with
    | @cons k _ _ _ _ one rest =>
      simp only [List.filter_cons]
      split
      · exact .cons one (ih rest)
      · exact ih rest

/-! ### Patterns -/

/-- Of two values that are alike each pattern takes both or neither, and what its names hold is alike. -/
def HeldAlike (places : List Nat) : Option (List (String × Value)) → Option (List (String × Value)) → Prop
  | none, none => True
  | some held, some others => HeldLike places held others
  | _, _ => False
mutual
theorem Pattern.held_like (pattern : Pattern) {value other : Value} (h : Like places value other) : HeldAlike places (pattern.held value) (pattern.held other) := match pattern with
  | .any => by simp only [Pattern.held]; exact .nil
  | .name key => by simp only [Pattern.held]; exact .cons h .nil
  | .number _ | .truth _ | .text _ => by cases h <;> simp only [Pattern.held] <;> first | trivial | (split <;> first | exact .nil | trivial)
  | .case word patterns => by
    cases h <;> simp only [Pattern.held] <;> try trivial
    split
    · apply Pattern.allHeld_like patterns; assumption
    · trivial
theorem Pattern.allHeld_like (patterns : List Pattern) {values others : List Value} (h : AllLike places values others) : HeldAlike places (Pattern.allHeld patterns values) (Pattern.allHeld patterns others) := match patterns, h with
  | [], .nil => by simp only [Pattern.allHeld]; exact .nil
  | [], .cons _ _ => by simp only [Pattern.allHeld]; trivial
  | _ :: _, .nil => by simp only [Pattern.allHeld]; trivial
  | pattern :: patterns, .cons one rest => by
    have a := Pattern.held_like pattern one
    have b := Pattern.allHeld_like patterns rest
    simp only [Pattern.allHeld]
    revert a b
    cases pattern.held _ <;> cases pattern.held _ <;> cases Pattern.allHeld patterns _ <;> cases Pattern.allHeld patterns _ <;> simp only [HeldAlike] <;> first | trivial | exact fun a b => a.append b | (intros; trivial) | (intros; contradiction)
end
theorem chosen_like (patterns : List Pattern) (results : List Form) {value other : Value} (h : Like places value other) :
    (chosen patterns results value = none ∧ chosen patterns results other = none) ∨ ∃ held others result, chosen patterns results value = some (held, result) ∧ chosen patterns results other = some (others, result) ∧ HeldLike places held others := by
  induction patterns generalizing results with
  | nil => exact .inl (by simp [chosen])
  | cons pattern patterns ih => cases results with
    | nil => exact .inl (by simp [chosen])
    | cons result results =>
      have a := Pattern.held_like pattern h
      simp only [chosen]
      revert a
      cases pattern.held value <;> cases pattern.held other <;> intro a
      · exact ih results
      · exact a.elim
      · exact a.elim
      · exact .inr ⟨_, _, _, rfl, rfl, a⟩

/-! ### Operations -/

/-- How two runs end alike. Of a run that is stuck or goes deeper nothing is said. -/
inductive EndsLike (places : List Nat) : Outcome → Outcome → Prop
  | value {value other : Value} : Like places value other → EndsLike places (.value value) (.value other)
  | given {value other : Value} : Like places value other → EndsLike places (.given value) (.given other)
  | raised {value other : Value} : Like places value other → EndsLike places (.raised value) (.raised other)
  | left : EndsLike places .left .left
  | next : EndsLike places .next .next
  | stopped (why : String) : EndsLike places (.stopped why) (.stopped why)
  | stuck (why : String) (other : Outcome) : EndsLike places (.stuck why) other
  | deeper (other : Outcome) : EndsLike places .deeper other

/-- A value without an object in it, a function or a case. -/
def Value.plain : Value → Bool
  | .int _ | .bare _ | .truth _ | .text _ | .nothing => true
  | _ => false
theorem Like.plain {value other : Value} (h : Like places value other) (is : value.plain) : other = value := by cases h <;> first | rfl | simp [Value.plain] at is
theorem Like.itself {value : Value} (is : value.plain) : Like places value value := by cases value <;> first | (simp [Value.plain] at is; done) | constructor
theorem AllLike.plain {values others : List Value} (h : AllLike places values others) (all : values.all Value.plain) : others = values := by
  induction values generalizing others with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with
    | cons one rest => simp only [List.all_cons, Bool.and_eq_true] at all; rw [one.plain all.1, ih rest all.2]
theorem worded_like (name : String) (values : List Value) : EndsLike places (worded name values) (worded name values) := by
  unfold worded
  split
  · split
    · refine .value (Like.itself ?_)
      unfold ofWord; split <;> rfl
    · exact .stuck _ _
  · exact .stuck _ _
theorem of_word_itself (name : String) {values : List Value} (all : values.all Value.plain = true) : EndsLike places (of_word name values) (of_word name values) := by
  unfold of_word
  split <;> first
    | exact .value (Like.itself rfl)
    | exact .stuck _ _
    | exact worded_like _ _
    | (split <;> first | exact .value (Like.itself rfl) | exact .stuck _ _)
theorem operation_itself (name : String) {values : List Value} (all : values.all Value.plain = true) : EndsLike places (operation name values) (operation name values) := by
  unfold operation
  split <;> first
    | exact .value (Like.itself rfl)
    | exact .stopped _
    | exact .value (Like.itself (by simpa using all))
    | exact .raised (Like.itself rfl)
    | exact of_word_itself _ all
    | (split <;> first | exact .stopped _ | exact .stuck _ _ | exact .value (Like.itself rfl) | (split <;> first | exact .value (Like.itself rfl) | exact .stuck _ _))
theorem worded_stuck (name : String) {values : List Value} (all : values.all Value.plain = false) : ∃ why, worded name values = .stuck why := by
  unfold worded
  split
  · next a b _ =>
    split
    · next one other =>
      cases a <;> simp [Value.inside] at one <;> cases b <;> simp [Value.inside] at other <;> simp [Value.plain] at all
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem of_word_stuck (name : String) {values : List Value} (all : values.all Value.plain = false) : (∃ why, of_word name values = .stuck why) ∨ name = "same_object" ∧ ∃ a b, values = [.object a, .object b] ∨ values = [.object a, .nothing] ∨ values = [.nothing, .object a] := by
  unfold of_word
  split <;> first | exact .inl (worded_stuck _ all) | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, _, 0, .inr (.inl rfl)⟩ | exact .inr ⟨rfl, _, 0, .inr (.inr rfl)⟩ | exact .inr ⟨rfl, _, _, .inl rfl⟩ | simp [Value.plain] at all
theorem same_object_like (single : places.Nodup) {a b c d : Nat} (one : places[a]? = some c) (other : places[b]? = some d) : (a = b) = (c = d) :=
  propext ⟨fun same => by subst same; exact Option.some.inj (one.symm.trans other),
    fun same => by subst same; exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp one).1 single).mp (one.trans other.symm)⟩
theorem of_word_like (single : places.Nodup) (name : String) {values others : List Value} (h : AllLike places values others) (all : values.all Value.plain = false) : EndsLike places (of_word name values) (operation name others) := by
  rcases of_word_stuck name all with ⟨_, is⟩ | ⟨rfl, a, b, rfl | rfl | rfl⟩
  · rw [is]; exact .stuck _ _
  · cases h with | cons one rest => cases rest with | cons two rest =>
    cases rest
    cases one with | object one => cases two with | object two =>
    simp only [operation, of_word, same_object_like single one two]
    exact .value (.truth _)
  all_goals
    cases h with | cons one rest => cases rest with | cons two rest =>
    cases rest; cases one; cases two
    exact .value (.truth _)
theorem operation_like (single : places.Nodup) (name : String) {values others : List Value} (h : AllLike places values others) : EndsLike places (operation name values) (operation name others) := by
  cases all : values.all Value.plain with
  | true => rw [h.plain all]; exact operation_itself name all
  | false =>
    generalize is : operation name values = ending
    unfold operation at is
    split at is <;> subst is <;> first
      | (simp [Value.plain] at all; done)
      | exact of_word_like single name h all
      | (cases h with | cons one rest => cases rest; cases one <;> first | (simp [Value.plain] at all; done) | (simp only [operation]; first | exact .value (.truth _) | exact .value (by constructor; assumption)))
      | (cases h with | cons one rest => cases rest with | cons other rest => cases rest; cases one with | case _ a => cases a; cases other with | case _ b => cases b; exact .value (.truth _))
theorem low_like {world : Host.World} {n : Int} {go : UInt32 → Host.World × Outcome} (h : ∀ word, EndsLike places (go word).2 (go word).2) : EndsLike places (low world n go).2 (low world n go).2 := by
  unfold low; split
  · exact h _
  · exact .stuck _ _
theorem met_like {world : Host.World} {after : Option Host.World} : EndsLike places (met world after).2 (met world after).2 := by
  cases after
  · exact .stuck _ _
  · exact .value .nothing
theorem outside_itself (world : Host.World) (name : String) {values : List Value} (all : values.all Value.plain = true) : EndsLike places (outside world name values).2 (outside world name values).2 := by
  unfold outside
  split
  · exact low_like fun _ => by split <;> first | exact .value (.int _) | exact .stuck _ _
  · exact low_like fun _ => by split <;> first | exact .value (.int _) | exact .stuck _ _
  · exact low_like fun _ => by split <;> first | exact met_like | exact .stuck _ _
  · exact low_like fun _ => by split <;> first | exact met_like | exact .stuck _ _
  · split <;> first | exact .value .nothing | exact .stuck _ _
  · exact low_like fun _ => low_like fun _ => low_like fun _ => low_like fun _ => by split <;> first | exact .value (.int _) | exact .stuck _ _
  · exact low_like fun _ => .stopped _
  · exact operation_itself _ all
/-- What an operation does with the memory asks for no object. -/
theorem outside_like (single : places.Nodup) (world : Host.World) (name : String) {values others : List Value} (h : AllLike places values others) :
    EndsLike places (outside world name values).2 (outside world name others).2 ∧ ((∃ why, (outside world name values).2 = .stuck why) ∨ (outside world name others).1 = (outside world name values).1) := by
  cases all : values.all Value.plain with
  | true => rw [h.plain all]; exact ⟨outside_itself world name all, .inr rfl⟩
  | false =>
    have alone : ∀ {values : List Value}, values.all Value.plain = false → outside world name values = (world, operation name values) := by
      intro values all; unfold outside; split <;> first | rfl | (simp [Value.plain] at all)
    have other : others.all Value.plain = false := by
      rw [← all]; clear all alone
      induction values generalizing others with
      | nil => cases h; rfl
      | cons _ _ ih => cases h with | cons one rest => simp only [List.all_cons, ih rest]; congr 1; cases one <;> rfl
    rw [alone all, alone other]; exact ⟨operation_like single name h, .inr rfl⟩

/-! ### Two states -/

/-- A constant the program keeps from its first read on: the objects its form makes where `n` objects stand, and its value then. -/
structure Constant where
  key : String
  form : Form
  objects : Nat → List Object
  value : Nat → Value
/-- These places hold the objects of a constant that one run has made and the other has not. -/
structure Constant.Stands (constant : Constant) (objects : List Object) (theirs : List Nat) (kept : Value) : Prop where
  long : ∀ n, (constant.objects n).length = theirs.length
  value : ∀ places : List Nat, Like (places ++ theirs) (constant.value places.length) kept
  there : ∀ (places : List Nat) (n address : Nat), theirs[n]? = some address → ∃ one other, (constant.objects places.length)[n]? = some one ∧ objects[address]? = some other ∧ ObjectLike (places ++ theirs) one other
theorem Constant.Stands.still {constant : Constant} {objects others : List Object} {theirs : List Nat} {kept : Value} (h : constant.Stands objects theirs kept) (same : ∀ address ∈ theirs, others[address]? = objects[address]?) : constant.Stands others theirs kept :=
  ⟨h.long, h.value, fun places n address is => let ⟨one, other, a, b, c⟩ := h.there places n address is; ⟨one, other, a, (same _ (List.mem_of_getElem? is)).trans b, c⟩⟩

variable {constants : List Constant} {theirs : String → List Nat} {state other : State}
/-- The second state is the first with its objects at `places`, and with some of the constants already made, the objects of each at the places `theirs` says. -/
structure Alike (constants : List Constant) (theirs : String → List Nat) (places : List Nat) (state other : State) : Prop where
  world : other.world = state.world
  locals : HeldLike places state.locals other.locals
  long : places.length = state.objects.length
  single : places.Nodup
  objects : ∀ address place : Nat, places[address]? = some place → ∃ one two, state.objects[address]? = some one ∧ other.objects[place]? = some two ∧ ObjectLike places one two
  found : ∀ key value, state.globals.lookup key = some value → ∃ kept, other.globals.lookup key = some kept ∧ Like places value kept
  missing : ∀ key, state.globals.lookup key = none → other.globals.lookup key = none ∨ ∃ constant ∈ constants, constant.key = key ∧ ∃ kept, other.globals.lookup key = some kept ∧ constant.Stands other.objects (theirs key) kept
  inside : ∀ key, state.globals.lookup key = none → (theirs key).Nodup ∧ ∀ place ∈ theirs key, place < other.objects.length ∧ place ∉ places
  apart : ∀ key another, state.globals.lookup key = none → state.globals.lookup another = none → key ≠ another → ∀ place ∈ theirs key, place ∉ theirs another

theorem Alike.within (h : Alike constants theirs places state other) {place : Nat} (is : place ∈ places) : place < other.objects.length := by
  obtain ⟨address, is⟩ := List.mem_iff_getElem?.mp is
  obtain ⟨_, _, _, there, _⟩ := h.objects _ _ is
  exact (List.getElem?_eq_some_iff.mp there).1
theorem Alike.localed (h : Alike constants theirs places state other) {locals others : List (String × Value)} (is : HeldLike places locals others) : Alike constants theirs places { state with locals := locals } { other with locals := others } :=
  { h with locals := is }
theorem Alike.write (h : Alike constants theirs places state other) (key : String) {value kept : Value} (is : Like places value kept) : Alike constants theirs places (state.write key value) (other.write key kept) := h.localed (h.locals.replaced key is)
theorem Alike.hold (h : Alike constants theirs places state other) {held others : List (String × Value)} (is : HeldLike places held others) : Alike constants theirs places (state.hold held) (other.hold others) := by
  induction held generalizing others state other with
  | nil => cases is; exact h
  | cons _ _ ih => cases is with | cons one rest => exact ih (h.write _ one) rest
theorem Alike.share (h : Alike constants theirs places state other) (key : String) {value kept : Value} (is : Like places value kept) : Alike constants theirs places (state.share key value) (other.share key kept) := by
  have old : ∀ {another}, (state.share key value).globals.lookup another = none → another ≠ key ∧ state.globals.lookup another = none := by
    intro another unset
    rw [State.share, lookup_replaced] at unset; split at unset
    · cases unset
    · next apart => exact ⟨apart, unset⟩
  refine { h with found := fun another held known => ?_, missing := fun another unset => ?_, inside := fun another unset => h.inside _ (old unset).2, apart := fun a b one two => h.apart a b (old one).2 (old two).2 }
  · rw [State.share, lookup_replaced] at known ⊢
    split at known
    · next same => cases known; exact ⟨kept, by simp [same], is⟩
    · next apart => simpa [apart] using h.found another held known
  · simpa only [State.share, lookup_replaced, (old unset).1, if_false] using h.missing another (old unset).2
/-- An object changed in both. -/
theorem Alike.put (h : Alike constants theirs places state other) {address place : Nat} (is : places[address]? = some place) {one two : Object} (like : ObjectLike places one two) :
    Alike constants theirs places { state with objects := state.objects.set address one } { other with objects := other.objects.set place two } := by
  have mine : place ∈ places := List.mem_of_getElem? is
  refine { h with long := by simp [h.long], objects := fun a b at_ => ?_, missing := fun key unset => ?_, inside := fun key unset => by simpa using h.inside key unset }
  · obtain ⟨x, y, there, here, alike⟩ := h.objects a b at_
    by_cases same : a = address
    · subst same; cases is.symm.trans at_
      exact ⟨one, two, by simp [(List.getElem?_eq_some_iff.mp there).1], by simp [(List.getElem?_eq_some_iff.mp here).1], like⟩
    · have apart : place ≠ b := fun e => same ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp at_).1 h.single).mp (at_.trans (e ▸ is.symm)))
      exact ⟨x, y, by rw [List.getElem?_set_ne (Ne.symm same)]; exact there, by rw [List.getElem?_set_ne apart]; exact here, alike⟩
  · refine (h.missing key unset).imp id fun ⟨constant, among, named, kept, known, stands⟩ => ⟨constant, among, named, kept, known, stands.still fun b at_ => ?_⟩
    exact List.getElem?_set_ne (by rintro rfl; exact ((h.inside key unset).2 _ at_).2 mine)
/-- An object made in both. -/
theorem Alike.made (h : Alike constants theirs places state other) {one two : Object} (like : ObjectLike places one two) :
    Alike constants theirs (places ++ [other.objects.length]) (state.made one).1 (other.made two).1 ∧ EndsLike (places ++ [other.objects.length]) (state.made one).2 (other.made two).2 := by
  refine ⟨⟨h.world, h.locals.on, by simp [State.made, h.long], ?_, fun a b at_ => ?_, fun key value known => ?_, fun key unset => ?_, fun key unset => ?_, h.apart⟩, .value (.object (by simp [← h.long]))⟩
  · exact List.nodup_append.mpr ⟨h.single, by simp, fun a at_ b is e => by simp at is; have := h.within at_; omega⟩
  · rw [List.getElem?_append] at at_
    split at at_
    · obtain ⟨x, y, there, here, alike⟩ := h.objects a b at_
      exact ⟨x, y, by simp only [State.made]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there, by simp only [State.made]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here, alike.on⟩
    · have := List.getElem?_eq_some_iff.mp at_
      obtain ⟨low, e⟩ := this
      simp at low e
      obtain rfl : a = state.objects.length := by have := h.long; omega
      exact ⟨one, two, by simp [State.made], by simp [State.made, ← e], like.on⟩
  · obtain ⟨kept, is, like⟩ := h.found key value known; exact ⟨kept, is, like.on⟩
  · refine (h.missing key unset).imp id fun ⟨constant, among, named, kept, known, stands⟩ => ⟨constant, among, named, kept, known, stands.still fun b at_ => ?_⟩
    exact List.getElem?_append_left ((h.inside key unset).2 b at_).1
  · refine ⟨(h.inside key unset).1, fun b at_ => ?_⟩
    have := (h.inside key unset).2 b at_
    simp only [State.made, List.length_append, List.mem_append, List.mem_singleton]
    exact ⟨by omega, by rintro (is | is); exact this.2 is; omega⟩
/-- A constant made in the first run that the second had. -/
theorem Alike.keeps (h : Alike constants theirs places state other) {constant : Constant} {kept : Value} (unset : state.globals.lookup constant.key = none) (known : other.globals.lookup constant.key = some kept) (stands : constant.Stands other.objects (theirs constant.key) kept) :
    Alike constants theirs (places ++ theirs constant.key) (State.share { state with objects := state.objects ++ constant.objects state.objects.length } constant.key (constant.value state.objects.length)) other := by
  have old : ∀ {another}, (State.share { state with objects := state.objects ++ constant.objects state.objects.length } constant.key (constant.value state.objects.length)).globals.lookup another = none → another ≠ constant.key ∧ state.globals.lookup another = none := by
    intro another unset
    rw [State.share, lookup_replaced] at unset; split at unset
    · cases unset
    · next apart => exact ⟨apart, unset⟩
  have mine := h.inside _ unset
  refine ⟨h.world, h.locals.on, by simp [State.share, h.long, stands.long], ?_, fun a b at_ => ?_, fun key value is => ?_, fun key unset => h.missing key (old unset).2, fun key unset' => ?_, fun a b one two => h.apart a b (old one).2 (old two).2⟩
  · exact List.nodup_append.mpr ⟨h.single, mine.1, fun a at_ b is e => (mine.2 b is).2 (e ▸ at_)⟩
  · simp only [State.share]
    rw [List.getElem?_append] at at_
    split at at_
    · obtain ⟨x, y, there, here, alike⟩ := h.objects a b at_
      exact ⟨x, y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]; exact there, here, alike.on⟩
    · obtain ⟨x, y, there, here, alike⟩ := stands.there places _ b at_
      exact ⟨x, y, by rw [List.getElem?_append_right (by have := h.long; omega), ← h.long]; exact there, here, alike⟩
  · rw [State.share, lookup_replaced] at is
    split at is
    · next same => cases is; exact ⟨kept, same ▸ known, h.long ▸ stands.value places⟩
    · obtain ⟨kept, is, like⟩ := h.found key value is; exact ⟨kept, is, like.on⟩
  · refine ⟨(h.inside key (old unset').2).1, fun b at_ => ⟨((h.inside key (old unset').2).2 b at_).1, fun is => ?_⟩⟩
    rcases List.mem_append.mp is with is | is
    · exact ((h.inside key (old unset').2).2 b at_).2 is
    · exact h.apart _ _ (old unset').2 unset (old unset').1 b at_ is

/-- How two runs from alike states end: alike, with the new objects of the second at more places. Of a first run that is stuck or goes deeper nothing is said. -/
def Follows (constants : List Constant) (theirs : String → List Nat) (places : List Nat) (one two : State × Outcome) : Prop :=
  (∃ why, one.2 = .stuck why) ∨ one.2 = .deeper ∨ ∃ more, Alike constants theirs (places ++ more) one.1 two.1 ∧ EndsLike (places ++ more) one.2 two.2
theorem Follows.here (h : Alike constants theirs places state other) {one two : Outcome} (ends : EndsLike places one two) : Follows constants theirs places (state, one) (other, two) := .inr (.inr ⟨[], by simpa using h, by simpa using ends⟩)
theorem Alike.items (h : Alike constants theirs places state other) {address place : Nat} (is : places[address]? = some place) :
    (state.items address = none) ∨ ∃ items others, state.items address = some items ∧ other.items place = some others ∧ AllLike places items others := by
  obtain ⟨one, two, there, here, like⟩ := h.objects _ _ is
  unfold State.items; rw [there, here]
  cases like with
  | list all => exact .inr ⟨_, _, rfl, rfl, all⟩
  | _ => exact .inl rfl
theorem noItem_like : EndsLike places noItem noItem := .raised (.text _)
/-- The operations on lists, and all others, end alike from alike states. -/
theorem operate_like (h : Alike constants theirs places state other) (name : String) {values others : List Value} (all : AllLike places values others) : Follows constants theirs places (state.operate name values) (other.operate name others) := by
  generalize is : state.operate name values = ending
  unfold State.operate at is
  split at is
  · cases all with | cons one rest => cases rest; cases one with | object at_ =>
    simp only [State.operate]
    obtain unset | ⟨items, others, a, b, like⟩ := h.items at_
    · rw [unset] at is; subst is; exact .inl ⟨_, rfl⟩
    · rw [a] at is; rw [b]; subst is; exact .here h (by rw [like.length]; exact .value (.int _))
  · cases all with | cons one rest => cases rest with | cons place rest => cases rest; cases place; cases one with | object at_ =>
    simp only [State.operate]
    obtain unset | ⟨items, others, a, b, like⟩ := h.items at_
    · rw [unset] at is; subst is; exact .inl ⟨_, rfl⟩
    · rw [a] at is; rw [b]; subst is
      refine .here h ?_
      split
      · exact noItem_like
      · obtain ⟨c, d⟩ | ⟨_, _, c, d, like⟩ := like.at (Int.toNat _) <;> rw [c, d]
        · exact noItem_like
        · exact .value like
  · cases all with | cons one rest => cases rest with | cons added rest => cases rest; cases one with | object at_ =>
    simp only [State.operate]
    obtain unset | ⟨items, others, a, b, like⟩ := h.items at_
    · rw [unset] at is; subst is; exact .inl ⟨_, rfl⟩
    · rw [a] at is; rw [b]; subst is
      exact .here (h.put at_ (.list (like.append (.cons added .nil)))) (.value .nothing)
  · cases all with | cons one rest => cases rest with | cons place rest => cases rest with | cons set_ rest => cases rest; cases place; cases one with | object at_ =>
    simp only [State.operate]
    obtain unset | ⟨items, others, a, b, like⟩ := h.items at_
    · rw [unset] at is; subst is; exact .inl ⟨_, rfl⟩
    · rw [a] at is; rw [b]; subst is; dsimp only; rw [like.length]
      split
      · exact .here h noItem_like
      · exact .here (h.put at_ (.list (like.set _ set_))) (.value .nothing)
  · cases all with | cons one rest => cases rest; cases one with | object at_ =>
    simp only [State.operate]
    obtain unset | ⟨items, others, a, b, like⟩ := h.items at_
    · rw [unset] at is; subst is; exact .inl ⟨_, rfl⟩
    · rw [a] at is; rw [b]; subst is; dsimp only
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, like.length, List.dropLast_eq_take, List.dropLast_eq_take, like.length]
      obtain ⟨c, d⟩ | ⟨_, _, c, d, last⟩ := like.at (items.length - 1) <;> rw [c, d]
      · exact .here h (.raised (.text _))
      · exact .here (h.put at_ (.list (like.take _))) (.value last)
  · cases all with | cons one rest => cases rest with | cons start rest => cases rest with | cons count rest => cases rest; cases start; cases count; cases one with | object at_ =>
    simp only [State.operate]
    obtain unset | ⟨items, others, a, b, like⟩ := h.items at_
    · rw [unset] at is; subst is; exact .inl ⟨_, rfl⟩
    · rw [a] at is; rw [b]; subst is; dsimp only; rw [like.length]
      split
      · exact .inr (.inr ⟨_, h.made (.list ((like.drop _).take _))⟩)
      · exact .here h noItem_like
  · next n1 n2 n3 n4 n5 n6 =>
    subst is
    have same : other.operate name others = ({ other with world := (outside other.world name others).1 }, (outside other.world name others).2) := by
      unfold State.operate
      split <;> first
        | rfl
        | (exfalso; cases all with | cons one rest => cases rest; cases one; exact n1 _ rfl rfl)
        | (exfalso; cases all with | cons one rest => cases rest; cases one; exact n5 _ rfl rfl)
        | (exfalso; cases all with | cons one rest => cases rest with | cons two rest => cases rest; cases two; cases one; exact n2 _ _ rfl rfl)
        | (exfalso; cases all with | cons one rest => cases rest with | cons two rest => cases rest; cases one; exact n3 _ _ rfl rfl)
        | (exfalso; cases all with | cons one rest => cases rest with | cons two rest => cases rest with | cons three rest => cases rest; cases two; cases one; exact n4 _ _ _ rfl rfl)
        | (exfalso; cases all with | cons one rest => cases rest with | cons two rest => cases rest with | cons three rest => cases rest; cases three; cases two; cases one; exact n6 _ _ _ rfl rfl)
    rw [same, h.world]
    obtain ⟨ends, stuck | now⟩ := outside_like h.single state.world name all
    · exact .inl stuck
    · have after : Alike constants theirs places { state with world := (outside state.world name values).1 } { other with world := (outside state.world name others).1 } :=
        ⟨now, h.locals, h.long, h.single, h.objects, h.found, h.missing, h.inside, h.apart⟩
      exact .here after ends
theorem changed_like (h : Alike constants theirs places state other) (field : String) {values others : List Value} (all : AllLike places values others) : Follows constants theirs places (state.changed field values) (other.changed field others) := by
  generalize is : state.changed field values = ending
  unfold State.changed at is
  split at is
  · cases all with | cons one rest => cases rest with | cons value rest => cases rest; cases one with | object at_ =>
    obtain ⟨one, two, there, here, like⟩ := h.objects _ _ at_
    rw [there] at is; simp only [State.changed, here]
    cases like with
    | record word fields => subst is; exact .here (h.put at_ (.record word (fields.replaced field value))) (.value value)
    | list _ => subst is; exact .inl ⟨_, rfl⟩
    | hidden => subst is; exact .inl ⟨_, rfl⟩
  · subst is; exact .inl ⟨_, rfl⟩
theorem Alike.part (h : Alike constants theirs places state other) (field : String) {value kept : Value} (is : Like places value kept) : state.part field value = none ∨ ∃ one two, state.part field value = some one ∧ other.part field kept = some two ∧ Like places one two := by
  cases is with
  | object at_ =>
    obtain ⟨one, two, there, here, like⟩ := h.objects _ _ at_
    simp only [State.part, there, here, Option.bind_some]
    cases like with
    | record word fields => 
      obtain ⟨a, b⟩ | found := fields.lookup field
      · exact .inl a
      · exact .inr found
    | _ => exact .inl rfl
  | _ => exact .inl rfl

/-! ### Runs -/

mutual
/-- Each kept value of this form that is one of the constants is computed by that constant's form. -/
def Form.Fine (constants : List Constant) : Form → Prop
  | .kept key form => (∀ constant ∈ constants, constant.key = key → constant.form = form) ∧ form.Fine constants
  | .block forms | .call _ forms | .prim _ forms | .listed forms | .record _ _ forms | .case _ forms => Form.AllFine constants forms
  | .set _ form | .give form | .get form _ | .share _ form => form.Fine constants
  | .count _ a b | .loop a b | .put a _ b | .tried a _ b => a.Fine constants ∧ b.Fine constants
  | .choose a b c => a.Fine constants ∧ b.Fine constants ∧ c.Fine constants
  | .apply form forms | .fits form _ forms | .sifts form _ forms => form.Fine constants ∧ Form.AllFine constants forms
  | _ => True
def Form.AllFine (constants : List Constant) : List Form → Prop
  | [] => True
  | form :: forms => form.Fine constants ∧ Form.AllFine constants forms
end
/-- What a program's constants are: each function computes them by their own forms, and such a form makes its objects and does nothing else. -/
structure Program.Makes (program : Program) (constants : List Constant) : Prop where
  room : program.room = .endless
  fine : ∀ key function, program.function key = some function → function.body.Fine constants
  ends : ∀ constant ∈ constants, ∀ state, Ends program state constant.form { state with objects := state.objects ++ constant.objects state.objects.length } (.value (constant.value state.objects.length))

/-- What names of a sieve hold, alike. -/
inductive TakenLike (places : List Nat) : List (String × Taken) → List (String × Taken) → Prop
  | nil : TakenLike places [] []
  | value : Like places one two → TakenLike places taken others → TakenLike places ((key, .value one) :: taken) ((key, .value two) :: others)
  | rest : AllLike places items items' → TakenLike places taken others → TakenLike places ((key, .rest items) :: taken) ((key, .rest items') :: others)
theorem TakenLike.append (h : TakenLike places taken others) (g : TakenLike places taken' others') : TakenLike places (taken ++ taken') (others ++ others') := by
  induction h with
  | nil => exact g
  | value one _ ih => exact .value one ih
  | rest all _ ih => exact .rest all ih
theorem TakenLike.on (h : TakenLike places taken others) : TakenLike (places ++ more) taken others := by
  induction h with
  | nil => exact .nil
  | value one _ ih => exact .value one.on ih
  | rest all _ ih => exact .rest all.on ih
theorem HeldLike.taken {held others : List (String × Value)} (h : HeldLike places held others) : TakenLike places (held.map fun one => (one.1, .value one.2)) (others.map fun one => (one.1, .value one.2)) := by
  induction held generalizing others with
  | nil => cases h; exact .nil
  | cons _ _ ih => cases h with | cons one rest => exact .value one (ih rest)
/-- Two values that are alike fit a sieve alike, or nothing is said of the first. -/
inductive FitLike (places : List Nat) : Fitting → Fitting → Prop
  | unsaid : FitLike places .unsaid two
  | no : FitLike places .no .no
  | fits : TakenLike places taken others → FitLike places (.fits taken) (.fits others)
theorem FitLike.and (h : FitLike places one two) (g : FitLike places one' two') : FitLike places (one.and one') (two.and two') := by
  cases h with
  | unsaid => exact .unsaid
  | no => exact .no
  | fits taken => cases g with
    | unsaid => exact .unsaid
    | no => exact .no
    | fits more => exact .fits (taken.append more)
mutual
theorem Like.unwrapped {word : String} : ∀ {value other : Value}, Like places value other → Like places (value.unwrapped word) (other.unwrapped word)
  | .case found parts, _, .case _ all => by
    simp only [Value.unwrapped]; split
    · exact all.firstUnwrapped
    · exact .case _ all
  | .int _, _, h | .bare _, _, h | .truth _, _, h | .text _, _, h | .object _, _, h | .function _ _, _, h | .nothing, _, h => by cases h <;> (simp only [Value.unwrapped]; constructor <;> assumption)
theorem AllLike.firstUnwrapped {word : String} : ∀ {values others : List Value}, AllLike places values others → Like places (Value.firstUnwrapped word values) (Value.firstUnwrapped word others)
  | [], _, .nil => by simp only [Value.firstUnwrapped]; exact .nothing
  | _ :: _, _, .cons one _ => by simp only [Value.firstUnwrapped]; exact one.unwrapped
end
theorem Like.within {inside : Option String} {value other : Value} (h : Like places value other) : Like places (value.within inside) (other.within inside) := by
  cases inside with
  | none => exact h
  | some => exact h.unwrapped
theorem Alike.itemsAt (h : Alike constants theirs places state other) {value kept : Value} (is : Like places value kept) :
    itemsAt state.objects value = none ∨ ∃ items others, Forms.itemsAt state.objects value = some items ∧ Forms.itemsAt other.objects kept = some others ∧ AllLike places items others := by
  cases is <;> first | exact .inl rfl | skip
  next at_ =>
  obtain ⟨one, two, there, here, like⟩ := h.objects _ _ at_
  simp only [Forms.itemsAt, there, here]
  cases like with
  | list all => exact .inr ⟨_, _, rfl, rfl, all⟩
  | _ => exact .inl rfl
theorem rests_like {items others : List Value} (h : AllLike places items others) : ∀ rest : Option Pattern, TakenLike places (Pattern.rests rest items) (Pattern.rests rest others)
  | none => .nil
  | some (.name _) => .rest h .nil
  | some .any | some (.number _) | some (.truth _) | some (.text _) | some (.case _ _) => .nil
mutual
theorem Sieve.held_like (h : Alike constants theirs places state other) : ∀ (sieve : Sieve) {value kept : Value}, Like places value kept → FitLike places (sieve.held state.objects value) (sieve.held other.objects kept)
  | .whole pattern, value, kept, is => by
    have like := pattern.held_like is
    simp only [Sieve.held]
    revert like
    cases pattern.held value <;> cases pattern.held kept <;> intro like
    · exact .no
    · exact like.elim
    · exact like.elim
    · exact .fits (HeldLike.taken like)
  | .case word inside parts, value, kept, is => by
    have like := is.within (inside := inside)
    simp only [Sieve.held]
    generalize value.within inside = seen at like ⊢
    generalize kept.within inside = seen' at like ⊢
    cases like <;> first | exact .no | skip
    next all => dsimp only; split
                · exact Sieve.allHeld_like h parts all
                · exact .no
  | .list before rest after, value, kept, is => by
    simp only [Sieve.held]
    obtain unset | ⟨items, others, a, b, all⟩ := h.itemsAt is
    · rw [unset]; exact .unsaid
    rw [a, b]; dsimp only; rw [all.length]
    split
    · exact (Sieve.allHeld_like h before (all.take _)).and (.and (.fits (rests_like ((all.drop _).take _) rest)) (Sieve.allHeld_like h after (all.drop _)))
    · exact .no
theorem Sieve.allHeld_like (h : Alike constants theirs places state other) : ∀ (sieves : List Sieve) {values kept : List Value}, AllLike places values kept → FitLike places (Sieve.allHeld state.objects sieves values) (Sieve.allHeld other.objects sieves kept)
  | [], _, _, .nil => by simp only [Sieve.allHeld]; exact .fits .nil
  | [], _, _, .cons _ _ => by simp only [Sieve.allHeld]; exact .no
  | _ :: _, _, _, .nil => by simp only [Sieve.allHeld]; exact .no
  | sieve :: sieves, _, _, .cons one rest => by simp only [Sieve.allHeld]; exact (Sieve.held_like h sieve one).and (Sieve.allHeld_like h sieves rest)
end
theorem sifted_like (h : Alike constants theirs places state other) {value kept : Value} (is : Like places value kept) : ∀ (sieves : List Sieve) (results : List Form),
    FitLike places (sifted state.objects sieves results value).1 (sifted other.objects sieves results kept).1 ∧
      (∀ taken, (sifted state.objects sieves results value).1 = .fits taken → (sifted state.objects sieves results value).2 = (sifted other.objects sieves results kept).2)
  | [], _ => ⟨.no, nofun⟩
  | _ :: _, [] => ⟨.no, nofun⟩
  | sieve :: sieves, result :: results => by
    have like := Sieve.held_like h sieve is
    simp only [sifted]
    revert like
    generalize sieve.held state.objects value = one
    generalize sieve.held other.objects kept = two
    intro like
    cases like
    · exact ⟨.unsaid, nofun⟩
    · exact sifted_like h is sieves results
    · next all => exact ⟨.fits all, fun _ _ => rfl⟩
/-- Names that hold alike, a rest at one more place. -/
theorem Alike.takes (h : Alike constants theirs places state other) {taken others : List (String × Taken)} (is : TakenLike places taken others) :
    ∃ more, Alike constants theirs (places ++ more) (state.takes taken) (other.takes others) := by
  induction taken generalizing places state other others with
  | nil => cases is; exact ⟨[], by rw [List.append_nil]; exact h⟩
  | cons first taken ih =>
    cases is with
    | value one rest => exact ih (h.write _ one) rest
    | rest all rest =>
      obtain ⟨made, new⟩ := h.made (.list all)
      cases new with | value at_ =>
      obtain ⟨more, alike⟩ := ih (made.write _ at_) rest.on
      exact ⟨_ :: more, by rw [← List.singleton_append, ← List.append_assoc]; exact alike⟩
theorem Follows.on {more : List Nat} {one two : State × Outcome} (h : Follows constants theirs (places ++ more) one two) : Follows constants theirs places one two :=
  h.imp id fun h => h.imp id fun ⟨others, a, b⟩ => ⟨more ++ others, by rw [← List.append_assoc]; exact a, by rw [← List.append_assoc]; exact b⟩
/-- What the forms of a list give in turn. -/
def FollowsAll (constants : List Constant) (theirs : String → List Nat) (places : List Nat) (one two : State × (List Value ⊕ Outcome)) : Prop :=
  (∃ why, one.2 = .inr (.stuck why)) ∨ one.2 = .inr .deeper ∨ ∃ more, Alike constants theirs (places ++ more) one.1 two.1 ∧
    ((∃ values others, one.2 = .inl values ∧ two.2 = .inl others ∧ AllLike (places ++ more) values others) ∨ ∃ ending other, one.2 = .inr ending ∧ two.2 = .inr other ∧ EndsLike (places ++ more) ending other ∧ ∀ value, ending ≠ .value value)
set_option hygiene false in
/-- What a part of the form gave: only where it is a value the rest is still to run. -/
macro "following " f:term:max : tactic => `(tactic| (
  have follows := $f
  revert follows
  generalize run program depth _ _ = first
  generalize run program depth _ _ = second
  obtain ⟨state, ending⟩ := first
  obtain ⟨other, ending'⟩ := second
  rintro (⟨why, stuck⟩ | deep | ⟨more, alike, ends⟩)
  · dsimp only at stuck; subst stuck; exact .inl ⟨_, rfl⟩
  · dsimp only at deep; subst deep; exact .inr (.inl rfl)
  dsimp only at alike ends
  refine Follows.on (more := more) ?_
  cases ends
  case stuck => exact .inl ⟨_, rfl⟩
  case deeper => exact .inr (.inl rfl)
  case left => exact .here alike .left
  case next => exact .here alike .next
  case stopped => exact .here alike (.stopped _)
  case given like => exact .here alike (.given like)
  case raised like => exact .here alike (.raised like)))
theorem runAll_like {one : State → Form → State × Outcome} (step : ∀ {places state other} form, Alike constants theirs places state other → form.Fine constants → Follows constants theirs places (one state form) (one other form))
    {places : List Nat} {state other : State} (forms : List Form) (h : Alike constants theirs places state other) (fine : Form.AllFine constants forms) : FollowsAll constants theirs places (runAll one state forms) (runAll one other forms) := by
  induction forms generalizing places state other with
  | nil => exact .inr (.inr ⟨[], by simpa [runAll] using h, .inl ⟨[], [], rfl, rfl, .nil⟩⟩)
  | cons form forms ih =>
    have follows := step form h (by unfold Form.AllFine at fine; exact fine.1)
    have fine : Form.AllFine constants forms := by unfold Form.AllFine at fine; exact fine.2
    unfold runAll
    revert follows
    generalize one state form = first
    generalize one other form = second
    obtain ⟨state, ending⟩ := first
    obtain ⟨other, ending'⟩ := second
    rintro (⟨why, stuck⟩ | deep | ⟨more, alike, ends⟩)
    · dsimp only at stuck; subst stuck; exact .inl ⟨_, rfl⟩
    · dsimp only at deep; subst deep; exact .inr (.inl rfl)
    dsimp only at alike ends
    cases ends
    case stuck => exact .inl ⟨_, rfl⟩
    case deeper => exact .inr (.inl rfl)
    case left => exact .inr (.inr ⟨more, alike, .inr ⟨_, _, rfl, rfl, .left, by nofun⟩⟩)
    case next => exact .inr (.inr ⟨more, alike, .inr ⟨_, _, rfl, rfl, .next, by nofun⟩⟩)
    case stopped => exact .inr (.inr ⟨more, alike, .inr ⟨_, _, rfl, rfl, .stopped _, by nofun⟩⟩)
    case given like => exact .inr (.inr ⟨more, alike, .inr ⟨_, _, rfl, rfl, .given like, by nofun⟩⟩)
    case raised like => exact .inr (.inr ⟨more, alike, .inr ⟨_, _, rfl, rfl, .raised like, by nofun⟩⟩)
    case value like =>
    have rest := ih alike fine
    revert rest
    dsimp only
    generalize runAll one state forms = first
    generalize runAll one other forms = second
    obtain ⟨state, ending⟩ := first
    obtain ⟨other, ending'⟩ := second
    rintro (⟨why, stuck⟩ | deep | ⟨more', alike, ⟨values, others, a, b, all_⟩ | ⟨ending, other_, a, b, ends, no⟩⟩)
    · dsimp only at stuck; subst stuck; exact .inl ⟨_, rfl⟩
    · dsimp only at deep; subst deep; exact .inr (.inl rfl)
    · dsimp only at a b alike; subst a b
      exact .inr (.inr ⟨more ++ more', by rw [← List.append_assoc]; exact alike, .inl ⟨_, _, rfl, rfl, by rw [← List.append_assoc]; exact .cons like.on all_⟩⟩)
    · dsimp only at a b alike; subst a b
      exact .inr (.inr ⟨more ++ more', by rw [← List.append_assoc]; exact alike, .inr ⟨_, _, rfl, rfl, by rw [← List.append_assoc]; exact ends, no⟩⟩)
set_option hygiene false in
macro "following_all " f:term:max : tactic => `(tactic| (
  have follows := $f
  revert follows
  generalize runAll (run program depth) _ _ = first
  generalize runAll (run program depth) _ _ = second
  obtain ⟨state, ending⟩ := first
  obtain ⟨other, ending'⟩ := second
  rintro (⟨why, stuck⟩ | deep | ⟨more, alike, ⟨values, others, a, b, all_⟩ | ⟨ending, other_, a, b, ends, no⟩⟩)
  · dsimp only at stuck; subst stuck; exact .inl ⟨_, rfl⟩
  · dsimp only at deep; subst deep; exact .inr (.inl rfl)
  rotate_left
  · dsimp only at a b alike; subst a b; exact .inr (.inr ⟨more, alike, ends⟩)
  dsimp only at a b alike; subst a b
  refine Follows.on (more := more) ?_))
theorem EndsLike.called {one two : Outcome} (h : EndsLike places one two) : EndsLike places (called one) (called two) := by
  cases h <;> first | (constructor; assumption) | constructor
/-- The end of a call is that of the function's body, the caller's variables as they were. -/
theorem Follows.called {one two : State × Outcome} (h : Follows constants theirs places one two) {locals others : List (String × Value)} (is : HeldLike places locals others) :
    Follows constants theirs places ({ one.1 with locals := locals }, called one.2) ({ two.1 with locals := others }, called two.2) := by
  obtain ⟨why, stuck⟩ | deep | ⟨more, alike, ends⟩ := h
  · exact .inl ⟨why, by rw [stuck]; rfl⟩
  · exact .inr (.inl (by rw [deep]; rfl))
  · exact .inr (.inr ⟨more, alike.localed is.on, ends.called⟩)
theorem chosen_among {patterns : List Pattern} {results : List Form} {value : Value} {held : List (String × Value)} {result : Form} (h : chosen patterns results value = some (held, result)) : result ∈ results := by
  induction patterns generalizing results with
  | nil => simp [chosen] at h
  | cons pattern patterns ih => cases results with
    | nil => simp [chosen] at h
    | cons one results =>
      simp only [chosen] at h; split at h
      · cases h; simp
      · exact List.mem_cons_of_mem _ (ih h)
theorem sifted_among {objects : List Object} {sieves : List Sieve} {results : List Form} {value : Value} {taken : List (String × Taken)} {result : Form} (h : sifted objects sieves results value = (.fits taken, result)) : result ∈ results := by
  induction sieves generalizing results with
  | nil => simp [sifted] at h
  | cons sieve sieves ih => cases results with
    | nil => simp [sifted] at h
    | cons one results =>
      simp only [sifted] at h; split at h
      · exact List.mem_cons_of_mem _ (ih h)
      · cases (Prod.mk.inj h).2; simp
theorem Form.AllFine.each {forms : List Form} (h : Form.AllFine constants forms) : ∀ form ∈ forms, form.Fine constants := by
  induction forms with
  | nil => simp
  | cons _ _ ih => unfold Form.AllFine at h; simpa using ⟨h.1, ih h.2⟩
theorem HeldLike.captured {values others : List (String × Value)} (h : HeldLike places values others) (keys : List String) :
    keys.mapM (values.lookup ·) = none ∨ ∃ held theirs, keys.mapM (values.lookup ·) = some held ∧ keys.mapM (others.lookup ·) = some theirs ∧ AllLike places held theirs := by
  induction keys with
  | nil => exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | cons key keys ih =>
    simp only [List.mapM_cons]
    obtain ⟨a, b⟩ | ⟨_, _, a, b, one⟩ := h.lookup key
    · rw [a]; exact .inl rfl
    · rw [a, b]
      obtain c | ⟨_, _, c, d, rest⟩ := ih
      · rw [c]; exact .inl rfl
      · rw [c, d]; exact .inr ⟨_, _, rfl, rfl, .cons one rest⟩

/-- Alike states run alike, whichever constants the second already has. -/
theorem run_like (makes : program.Makes constants) (depth : Nat) : ∀ {places state other} form, Alike constants theirs places state other → form.Fine constants → Follows constants theirs places (run program depth state form) (run program depth other form) := by
  induction depth with
  | zero => intro _ _ _ _ _ _; exact .inr (.inl rfl)
  | succ depth ih =>
    intro places state other form h fine
    have all := fun {places state other} forms => runAll_like (constants := constants) (theirs := theirs) (places := places) (state := state) (other := other) ih forms
    rw [run.eq_def program (depth + 1) state, run.eq_def program (depth + 1) other]
    cases form <;> unfold Form.Fine at fine <;> dsimp only
    case number => exact .here h (.value (.int _))
    case truth => exact .here h (.value (.truth _))
    case text => exact .here h (.value (.text _))
    case nothing => exact .here h (.value .nothing)
    case leave => exact .here h .left
    case again => exact .here h .next
    case other => exact .inl ⟨_, rfl⟩
    case name key =>
      obtain ⟨a, b⟩ | ⟨_, _, a, b, like⟩ := h.locals.lookup key <;> simp only [State.read, a, b]
      · exact .inl ⟨_, rfl⟩
      · exact .here h (.value like)
    case block forms =>
      following_all (all forms h fine)
      exact .here alike (.value all_.last)
    case set key form =>
      following (ih form h fine)
      next like => exact .here (alike.write key like) (.value like)
    case call key arguments =>
      following_all (all arguments h fine)
      dsimp only
      cases known : program.function key with
      | none => exact .inl ⟨_, rfl⟩
      | some function =>
        dsimp only; rw [all_.length]
        split
        · exact (ih function.body (alike.localed (HeldLike.zip _ all_)) (makes.fine _ _ known)).called alike.locals
        · exact .inl ⟨_, rfl⟩
    case apply function arguments =>
      following_all (all (function :: arguments) h (by unfold Form.AllFine; exact fine))
      cases all_ with
      | nil => exact .inl ⟨_, rfl⟩
      | cons one rest => cases one with
        | function key held =>
          dsimp only
          cases known : program.function key with
          | none => exact .inl ⟨_, rfl⟩
          | some function =>
            dsimp only; rw [rest.length]
            split
            · exact (ih function.body (alike.localed (held.append (HeldLike.zip _ rest))) (makes.fine _ _ known)).called alike.locals
            · exact .inl ⟨_, rfl⟩
        | _ => exact .inl ⟨_, rfl⟩
    case choose condition yes no =>
      following (ih condition h fine.1)
      next like => cases like with
        | truth truth => cases truth
                         · exact ih no alike fine.2.2
                         · exact ih yes alike fine.2.1
        | _ => exact .inl ⟨_, rfl⟩
    case loop condition body =>
      following (ih condition h fine.1)
      next like => cases like with
        | truth truth =>
          cases truth
          · exact .here alike (.value .nothing)
          · dsimp only
            have follows := ih body alike fine.2
            revert follows
            generalize run program depth _ body = first
            generalize run program depth _ body = second
            obtain ⟨state, ending⟩ := first
            obtain ⟨other, ending'⟩ := second
            rintro (⟨why, stuck⟩ | deep | ⟨more, alike, ends⟩)
            · dsimp only at stuck; subst stuck; exact .inl ⟨_, rfl⟩
            · dsimp only at deep; subst deep; exact .inr (.inl rfl)
            dsimp only at alike ends
            refine Follows.on (more := more) ?_
            have again := ih (.loop condition body) alike (by unfold Form.Fine; exact fine)
            cases ends
            case stuck => exact .inl ⟨_, rfl⟩
            case deeper => exact .inr (.inl rfl)
            case value => exact again
            case next => exact again
            case left => exact .here alike (.value .nothing)
            case stopped => exact .here alike (.stopped _)
            case given like => exact .here alike (.given like)
            case raised like => exact .here alike (.raised like)
        | _ => exact .inl ⟨_, rfl⟩
    case count key limit body =>
      following (ih limit h fine.1)
      next like => cases like with
        | int n =>
          dsimp only
          split
          · exact ih _ ((alike.write _ (.int n)).write key (.int 0)) (by simp [counted, Form.Fine, Form.AllFine, fine.2])
          · exact .inl ⟨_, rfl⟩
        | _ => exact .inl ⟨_, rfl⟩
    case give form =>
      following (ih form h fine)
      next like => exact .here alike (.given like)
    case prim name arguments =>
      following_all (all arguments h fine)
      have free : ∀ (state : State) values, program.operate state name values = state.operate name values := fun _ _ => by simp [Program.operate, Program.outgrown, makes.room]
      dsimp only; rw [free, free]
      exact operate_like alike name all_
    case case word parts =>
      following_all (all parts h fine)
      exact .here alike (.value (.case word all_))
    case record word fields parts =>
      following_all (all parts h fine)
      exact .inr (.inr ⟨_, alike.made (.record word (HeldLike.zip fields all_))⟩)
    case listed items =>
      following_all (all items h fine)
      exact .inr (.inr ⟨_, alike.made (.list all_)⟩)
    case get subject field =>
      following (ih subject h fine)
      next like =>
        dsimp only
        obtain a | ⟨_, _, a, b, like⟩ := alike.part field like
        · rw [a]; exact .inl ⟨_, rfl⟩
        · rw [a, b]; exact .here alike (.value like)
    case put subject field value =>
      following_all (all [subject, value] h (by simp only [Form.AllFine]; exact ⟨fine.1, fine.2, trivial⟩))
      exact changed_like alike field all_
    case fits subject patterns results =>
      following (ih subject h fine.1)
      next like =>
        dsimp only
        obtain ⟨a, b⟩ | ⟨_, _, _, a, b, held⟩ := chosen_like patterns results like
        · rw [a, b]; exact .here alike (.value .nothing)
        · rw [a, b]; exact ih _ (alike.hold held) (fine.2.each _ (chosen_among a))
    case sifts subject sieves results =>
      following (ih subject h fine.1)
      next like =>
        dsimp only
        obtain ⟨fits, same⟩ := sifted_like alike like sieves results
        generalize one_is : sifted _ sieves results _ = one at fits same ⊢
        generalize sifted _ sieves results _ = two at fits same ⊢
        obtain ⟨one, result⟩ := one
        obtain ⟨two, result'⟩ := two
        cases fits with
        | unsaid => exact .inl ⟨_, rfl⟩
        | no => exact .here alike (.value .nothing)
        | fits taken =>
          cases same _ rfl
          obtain ⟨more, alike⟩ := alike.takes taken
          exact Follows.on (ih _ alike (fine.2.each _ (sifted_among one_is)))
    case function key captured =>
      obtain a | ⟨_, _, a, b, held⟩ := h.locals.captured captured
      · have a : captured.mapM state.read = none := a
        rw [a]; exact .inl ⟨_, rfl⟩
      · have a : captured.mapM state.read = some _ := a
        have b : captured.mapM other.read = some _ := b
        rw [a, b]; exact .here h (.value (.function key (HeldLike.zip captured held)))
    case shared key =>
      cases known : state.globals.lookup key with
      | none => exact .inl ⟨_, rfl⟩
      | some value => obtain ⟨_, b, like⟩ := h.found key value known; rw [b]; exact .here h (.value like)
    case share key form =>
      following (ih form h fine)
      next like => exact .here (alike.share key like) (.value like)
    case kept key form =>
      cases known : state.globals.lookup key with
      | some value => obtain ⟨_, b, like⟩ := h.found key value known; rw [b]; exact .here h (.value like)
      | none =>
        obtain b | ⟨constant, among, named, kept, b, stands⟩ := h.missing key known
        · rw [b]
          following (ih form h fine.2)
          next like => exact .here (alike.share key like) (.value like)
        · rw [b]; subst named
          obtain rfl := fine.1 constant among rfl
          dsimp only
          by_cases deep : (run program depth state constant.form).2 = .deeper
          · generalize run program depth state constant.form = first at deep ⊢
            obtain ⟨_, _⟩ := first; dsimp only at deep; subst deep; exact .inr (.inl rfl)
          · obtain ⟨a, b'⟩ := ends_once (program := program) ⟨deep, depth, rfl⟩ (makes.ends constant among state)
            have both : run program depth state constant.form = (_, _) := Prod.ext a b'
            rw [both]
            exact .inr (.inr ⟨theirs constant.key, h.keeps known b stands, .value (by have := stands.value places; rwa [h.long] at this)⟩)
    case tried body key handler =>
      have follows := ih body h fine.1
      revert follows
      generalize run program depth state body = first
      generalize run program depth other body = second
      obtain ⟨state, ending⟩ := first
      obtain ⟨other, ending'⟩ := second
      rintro (⟨why, stuck⟩ | deep | ⟨more, alike, ends⟩)
      · dsimp only at stuck; subst stuck; exact .inl ⟨_, rfl⟩
      · dsimp only at deep; subst deep; exact .inr (.inl rfl)
      dsimp only at alike ends
      refine Follows.on (more := more) ?_
      cases ends
      case stuck => exact .inl ⟨_, rfl⟩
      case deeper => exact .inr (.inl rfl)
      case value like => exact .here alike (.value like)
      case left => exact .here alike .left
      case next => exact .here alike .next
      case stopped => exact .here alike (.stopped _)
      case given like => exact .here alike (.given like)
      case raised like => cases like with
        | text said => exact ih handler (alike.write key (.text said)) fine.2
        | _ => refine .here alike (.raised ?_); constructor <;> assumption
rests_on run_like
end Language.Forms
