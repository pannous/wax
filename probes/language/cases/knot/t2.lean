/- Whether a universe level is at most another, or the same, whatever is put for their parameters. -/
import zero
import leveled
import pairs
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- One level is at most the other, whatever their parameters are. -/
def Level.AtMost (one other : Level) : Prop := ∀ given, one.value given ≤ other.value given
/-- A name that may be missing. -/
def perhaps_named : Option String → Value
  | none => .nothing
  | some name => .text name
theorem no_name : Gives exported (key% "missing (text?) -> bool") [.nothing] (.truth true) := by word_does []
theorem some_name (name : String) : Gives exported (key% "missing (text?) -> bool") [.text name] (.truth false) := by word_does []
theorem none_there : Gives exported (key% "present (text?) -> bool") [.nothing] (.truth false) := by
  word_does [↓no_name.calls, ↓(inverted _).calls]
theorem name_there (name : String) : Gives exported (key% "present (text?) -> bool") [.text name] (.truth true) := by
  have fails (value : Value) : Gives exported (key% "failed (text) -> bool") [value] (.truth false) := by word_does []
  word_does [↓(some_name _).calls, ↓(inverted _).calls, ↓(fails _).calls]

theorem optional_text {name : String} {state : State} : state.operate "optional_value" [.text name] = (state, .value (.text name)) := rfl

/-! ### Levels without an Imax -/

/-- The level is at least a parameter, or 0, and so much more. -/
def Level.atLeast (parameter : Option String) : Level → Int → Bool
  | .zero, added => parameter.isNone && decide (added ≤ 0)
  | .successor of, added => of.atLeast parameter (added - 1)
  | .max left right, added => left.atLeast parameter added || right.atLeast parameter added
  | .imax _ _, _ => false
  | .parameter name, added => decide (added ≤ 0) && (parameter.isNone || decide (some name = parameter))
theorem at_least_is (parameter : Option String) (level : Level) (added : Int) : Gives exported (key% "at_least (Level, text?, int) -> bool") [level.held, perhaps_named parameter, .int added] (.truth (level.atLeast parameter added)) := by
  induction level generalizing added with
  | zero => cases parameter <;> word_does [Level.held, Level.atLeast, perhaps_named, ↓no_name.calls, ↓(some_name _).calls, ↓(at_most _ _).calls]
  | successor of ih => word_does [Level.held, Level.atLeast, ↓(subtracted _ _).calls, ↓(ih _).calls]
  | max left right ih jh => word_does [Level.held, Level.atLeast, ↓(ih _).calls, ↓(jh _).calls]; cases left.atLeast parameter added <;> simp
  | imax left right => word_does [Level.held, Level.atLeast]
  | parameter name =>
    cases parameter with
    | none => word_does [Level.held, Level.atLeast, perhaps_named, ↓no_name.calls, ↓(at_most _ _).calls]
    | some other => word_does [Level.held, Level.atLeast, perhaps_named, ↓(some_name _).calls, ↓(at_most _ _).calls, ↓(same_texts _ _).calls]; omega
/-- What a parameter is assigned, 0 where there is none. -/
def assigned (given : String → Nat) : Option String → Nat
  | none => 0
  | some name => given name
theorem Level.at_least {parameter : Option String} {level : Level} {added : Int} (is : level.atLeast parameter added = true) (given : String → Nat) : assigned given parameter + added ≤ level.value given := by
  induction level generalizing added with
  | zero => cases parameter <;> simp_all [atLeast, assigned, value]
  | successor of ih => have := ih is; simp only [value]; omega
  | max left right ih jh =>
    rcases Bool.or_eq_true_iff.mp is with is | is
    · exact Int.le_trans (ih is) (Int.ofNat_le.mpr (Nat.le_max_left _ _))
    · exact Int.le_trans (jh is) (Int.ofNat_le.mpr (Nat.le_max_right _ _))
  | imax => simp [atLeast] at is
  | parameter name =>
    cases parameter with
    | none => simp [atLeast] at is; simp only [assigned, value]; omega
    | some other => simp [atLeast] at is; obtain ⟨low, rfl⟩ := is; simp only [assigned, value]; omega

/-- A level and so much more is at most the other. -/
def Level.plain : Level → Int → Level → Bool
  | .zero, added, other => other.atLeast none added
  | .successor of, added, other => of.plain (added + 1) other
  | .max left right, added, other => left.plain added other && right.plain added other
  | .imax _ _, _, _ => false
  | .parameter name, added, other => other.atLeast (some name) added
theorem plain_at_most_is (level : Level) (added : Int) (other : Level) : Gives exported (key% "plain_at_most (Level, int, Level) -> bool") [level.held, .int added, other.held] (.truth (level.plain added other)) := by
  induction level generalizing added with
  | zero => have is := at_least_is none other added; simp only [perhaps_named] at is; word_does [Level.held, Level.plain, ↓is.calls]
  | successor of ih => word_does [Level.held, Level.plain, ↓(Kernel.added _ _).calls, ↓(ih _).calls]
  | max left right ih jh => word_does [Level.held, Level.plain, ↓(ih _).calls, ↓(jh _).calls]; cases left.plain added other <;> simp
  | imax left right => word_does [Level.held, Level.plain]
  | parameter name => have is := at_least_is (some name) other added; simp only [perhaps_named] at is; word_does [Level.held, Level.plain, ↓is.calls]
theorem Level.plain_at_most {level other : Level} {added : Int} (is : level.plain added other = true) (given : String → Nat) : level.value given + added ≤ other.value given := by
  induction level generalizing added with
  | zero => simpa [value, assigned] using Level.at_least is given
  | successor of ih => have := ih is; simp only [value]; omega
  | max left right ih jh =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp is
    have := ih a; have := jh b
    show ((Nat.max _ _ : Nat) : Int) + _ ≤ _
    rcases Nat.le_total (left.value given) (right.value given) with less | less
    · rw [show Nat.max _ _ = _ from Nat.max_eq_right less]; assumption
    · rw [show Nat.max _ _ = _ from Nat.max_eq_left less]; assumption
  | imax => simp [plain] at is
  | parameter name => exact Level.at_least is given

/-! ### Levels split by a parameter -/

theorem deciding_is (level : Level) : ∃ found, Gives exported (key% "deciding (Level) -> text?") [level.held] (perhaps_named found) := by
  induction level with
  | zero | successor => exact ⟨none, by word_does [Level.held, perhaps_named]⟩
  | parameter name => exact ⟨some name, by word_does [Level.held, perhaps_named]⟩
  | max left right ih jh =>
    obtain ⟨a, ha⟩ := ih; obtain ⟨b, hb⟩ := jh
    cases a with
    | none => exact ⟨b, by word_does [Level.held, ↓ha.calls, ↓hb.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]⟩
    | some name => exact ⟨some name, by word_does [Level.held, ↓ha.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]⟩
  | imax left right ih jh => obtain ⟨b, hb⟩ := jh; exact ⟨b, by word_does [Level.held, ↓hb.calls]⟩
theorem undecided_is (level : Level) : ∃ found, Gives exported (key% "undecided (Level) -> text?") [level.held] (perhaps_named found) := by
  induction level with
  | zero | parameter => exact ⟨none, by word_does [Level.held, perhaps_named]⟩
  | successor of ih => obtain ⟨a, ha⟩ := ih; exact ⟨a, by word_does [Level.held, ↓ha.calls]⟩
  | max left right ih jh =>
    obtain ⟨a, ha⟩ := ih; obtain ⟨b, hb⟩ := jh
    cases a with
    | none => exact ⟨b, by word_does [Level.held, ↓ha.calls, ↓hb.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]⟩
    | some name => exact ⟨some name, by word_does [Level.held, ↓ha.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]⟩
  | imax left right ih jh =>
    obtain ⟨a, ha⟩ := ih; obtain ⟨b, hb⟩ := jh; obtain ⟨c, hc⟩ := deciding_is right
    cases c with
    | some name => exact ⟨some name, by word_does [Level.held, ↓hc.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]⟩
    | none => cases a with
      | none => exact ⟨b, by word_does [Level.held, ↓ha.calls, ↓hb.calls, ↓hc.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]⟩
      | some name => exact ⟨some name, by word_does [Level.held, ↓ha.calls, ↓hc.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named]; rfl⟩
theorem Level.value_given (name : String) (put : Level) (given : String → Nat) (level : Level) :
    (level.given [name] [put]).value given = level.value fun other => if other = name then put.value given else given other := by
  induction level with
  | zero => rfl
  | successor of ih => simp only [Level.given, value, ih]
  | max left right ih jh | imax left right ih jh => simp only [Level.given, value, ih, jh]
  | parameter other => by_cases same : other = name <;> simp [Level.given, value, same]
/-- A parameter is 0 or one more than something. -/
theorem Level.split {name : String} {a b : Level} (none : (a.given [name] [.zero]).AtMost (b.given [name] [.zero]))
    (more : (a.given [name] [.successor (.parameter name)]).AtMost (b.given [name] [.successor (.parameter name)])) : a.AtMost b := by
  intro given
  cases is : given name with
  | zero =>
    have := none given
    simp only [value_given] at this
    rwa [show (fun other => if other = name then value given .zero else given other) = given from funext fun other => by by_cases same : other = name <;> simp [same, is, value]] at this
  | succ less =>
    have := more fun other => if other = name then less else given other
    simp only [value_given] at this
    rwa [show (fun other => if other = name then value (fun other => if other = name then less else given other) (.successor (.parameter name)) else if other = name then less else given other) = given from
      funext fun other => by by_cases same : other = name <;> simp [same, is, value]] at this

theorem level_at_most_is (depth : Nat) : ∀ (a b : Level) (state : State), Calls (checking depth) (key% "level_at_most (Level, Level) -> bool") [a.held, b.held] state (Right (Yes (a.AtMost b) state)) := by
  induction depth with
  | zero => exact fun a b state => Calls.right (function := function% "level_at_most (Level, Level) -> bool") (by known) (by known) (by rfl) fun _ is => absurd is (by omega)
  | succ depth again =>
    intro a b state
    refine Calls.right (function := function% "level_at_most (Level, Level) -> bool") (by known) (by known) (by rfl) fun less is => ?_
    obtain rfl : less = depth := by omega
    obtain ⟨left, ha, one⟩ := simplified_is a; obtain ⟨right, hb, other⟩ := simplified_is b
    obtain ⟨first, hl⟩ := undecided_is left; obtain ⟨second, hr⟩ := undecided_is right
    have simpler : left.AtMost right → a.AtMost b := fun is given => by rw [← one given, ← other given]; exact is given
    by_cases plain : first = none ∧ second = none
    · obtain ⟨rfl, rfl⟩ := plain
      straight [↓ha.calls, ↓hb.calls, ↓hl.calls, ↓hr.calls, ↓none_there.calls, perhaps_named, ↓(plain_at_most_is _ _ _).calls]
      exact ⟨_, [], rfl, by simp, fun is => simpler fun given => by have := Level.plain_at_most is given; omega⟩
    obtain ⟨name, found⟩ : ∃ name, first = some name ∨ first = none ∧ second = some name := by
      cases first <;> cases second <;> simp_all
    have zero_there (locals : List (String × Value)) (level : Level) := level_with_is (names := [name]) (levels := [.zero]) (n := .object state.objects.length) (l := .object (state.objects.length + 1)) (by simp) level
    have more_there (locals : List (String × Value)) (level : Level) := level_with_is (names := [name]) (levels := [.successor (.parameter name)]) (n := .object state.objects.length) (l := .object (state.objects.length + 2)) (by simp) level
    rcases found with rfl | ⟨rfl, rfl⟩ <;>
    · straight [↓ha.calls, ↓hb.calls, ↓hl.calls, ↓hr.calls, ↓none_there.calls, ↓(name_there _).calls, perhaps_named, optional_text]
      trace_state
      refine (zero_there [] left _ (by exact ⟨_, rfl, by simp⟩) (by exact ⟨_, rfl, by simp [Level.held]⟩) _).mpr ?_
      straight []
      refine (zero_there [] right _ (by exact ⟨_, rfl, by simp⟩) (by exact ⟨_, rfl, by simp [Level.held]⟩) _).mpr ?_
      straight []
      onward again _ _ _
      rintro _ _ ⟨yes, more, rfl, rfl, none⟩
      straight [↓(inverted _).calls]
      refine ⟨fun no => ⟨_, by simp only [List.append_assoc]; rfl, by simp [no]⟩, fun is => ?_⟩
      refine (more_there [] left _ (by exact ⟨_, rfl, by simp⟩) (by exact ⟨_, rfl, by simp [Level.held]⟩) _).mpr ?_
      straight []
      refine (more_there [] right _ (by exact ⟨_, rfl, by simp⟩) (by exact ⟨_, rfl, by simp [Level.held]⟩) _).mpr ?_
      straight []
      refine Calls.ends_so (again _ _ _) ?_
      rintro _ _ ⟨yes, others, rfl, rfl, some⟩
      exact ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, fun is' => simpler (Level.split (none is) (some is'))⟩

/-! ### The same level -/

theorem levels_equal_is (depth : Nat) (a b : Level) (state : State) : Calls (checking depth) (key% "levels_equal (Level, Level) -> bool") [a.held, b.held] state (Right (Yes (a.Same b) state)) := by
  refine Calls.right (function := function% "levels_equal (Level, Level) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [↓(level_same_is _ _).calls]
  refine ⟨fun same => ⟨_, [], rfl, by simp, fun _ given => by rw [same]⟩, fun _ => ?_⟩
  onward level_at_most_is _ _ _ _
  rintro _ _ ⟨yes, more, rfl, rfl, one⟩
  straight []
  refine ⟨fun is => ?_, fun no => ⟨_, more, rfl, rfl, by simp⟩⟩
  onward level_at_most_is _ _ _ _
  rintro _ _ ⟨yes, others, rfl, rfl, other⟩
  straight []
  exact ⟨_, more ++ others, rfl, by simp, fun is' given => Nat.le_antisymm (one is given) (other is' given)⟩
rests_on levels_equal_is
end Language.Kernel
