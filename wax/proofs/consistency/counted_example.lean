/- One world with the truths, the counts, the equality and the quotients over it, a list, a tree, a pair, a record of a list of counts and of a list of pairs of them, and an int whose two cases hold a count each: what `consistent_world` asks is met. -/
import world_consistent
import patterns_example
import written
import counts_computed
namespace Language.Kernel

/-- No and yes, two cases that hold nothing, taken apart into every level. -/
def truth : Links := ⟨[], .successor .zero, 1, [(2, false), (3, false)], 4, true, false, false⟩
/-- None, and the one after another. -/
def count : Links := ⟨[], .successor .zero, 5, [(6, false), (7, true)], 8, true, false, false⟩
def equality : Equating := ⟨"u", 9, 10, 11⟩
def dividing : Dividing := ⟨9, 26, 27, 28, 29⟩
/-- A list of counts, and a list of pairs of counts. -/
def counts_kept : Pattern := ⟨[], .successor .zero, 19, 0, fun _ => .sort .zero, [⟨20, [false, false], fun
  | 0 => .apply (.constant 12 [.zero]) (.constant 5 [])
  | _ => .apply (.constant 12 [.zero]) (.apply (.apply (.constant 16 [.zero]) (.constant 5 [])) (.constant 5 [])), fun _ => .successor .zero⟩], 21, true, true, false⟩
/-- An int: a count, or what is below zero. -/
def int : Pattern := ⟨[], .successor .zero, 22, 0, fun _ => .sort .zero, [⟨23, [false], fun _ => .constant 5 [], fun _ => .successor .zero⟩, ⟨24, [false], fun _ => .constant 5 [], fun _ => .successor .zero⟩], 25, true, false, false⟩
def counted : Written where
  added := truth.added ++ count.added ++ equality.added ++ list.added ++ pair.added ++ counts_kept.added ++ int.added ++ tree.added ++ dividing.added
  counting := some ⟨.constant 5 [], .constant 6 [], .constant 7 [], .constant 3 [], .constant 2 []⟩
  signs := some (.constant 23 [], .constant 24 [])
  truths := some (.constant 3 [], .constant 2 [])
  made := some 27
theorem counted_sound : counted.Sound := by decide
theorem counted_has {one : Int × Entry} (among : one ∈ counted.added) : counted.world.declared one.1 = some one.2.1 ∧ counted.world.block one.1 = one.2.2 := Written.here counted_sound.1 among
theorem truth_right : truth.Right where
  distinct := by decide
  apart := by decide
  own := by simp [truth, Level.parameters]
  anywhere := fun _ => .inl fun _ => by simp [truth, Level.value]
  plain := by simp [truth]
  k := by simp [truth]
  single := by simp [truth]
theorem count_right : count.Right where
  distinct := by decide
  apart := by decide
  own := by simp [count, Level.parameters]
  anywhere := fun _ => .inl fun _ => by simp [count, Level.value]
  plain := by simp [count]
  k := by simp [count]
  single := by simp [count]
theorem counts_kept_right : counts_kept.Right where
  said := by
    constructor
    · exact fun _ low => absurd low (Nat.not_lt_zero _)
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
    · simp [counts_kept, Level.parameters]
    · simp [counts_kept, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [counts_kept, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := fun _ => ⟨rfl, _, rfl⟩
  single := fun _ one => by cases one; exact ⟨rfl, nofun⟩
theorem int_right : int.Right where
  said := by constructor <;> simp [int, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [int, Level.value]
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  plain := nofun
  single := fun _ one => by cases one
/-- A type declared before, where these are. -/
theorem declared_before {older : List Pattern} {id : Int} {declared : Declared} (among : grounds [truth, count] older [equality] id) (known : counted.world.declared id = some declared) : (counted.world.only (counted.world.ground [truth, count] older [equality])).declared id = some declared := World.only_declared.mpr ⟨.inl among, known⟩
theorem among_chain {older : List Pattern} {id : Int} (inside : id ∈ count.ids) : grounds [truth, count] older [equality] id := .inl ⟨count, by simp, inside⟩
theorem among_older {older : List Pattern} {pattern : Pattern} {id : Int} (among : pattern ∈ older) (inside : id ∈ pattern.ids) : grounds [truth, count] older [equality] id := .inr (.inl ⟨pattern, among, inside⟩)
theorem counts_kept_fits : counts_kept.Fits (counted.world.only (counted.world.ground [truth, count] [pair, list] [equality])) := by
  have count_ := declared_before (older := [pair, list]) (id := 5) (among_chain (by decide)) rfl
  have list_ := declared_before (older := [pair, list]) (id := 12) (among_older (pattern := list) (by simp) (by decide)) rfl
  have pair_ := declared_before (older := [pair, list]) (id := 16) (among_older (pattern := pair) (by simp) (by decide)) rfl
  have counts {h : Hypotheses} : Typed (counted.world.only (counted.world.ground [truth, count] [pair, list] [equality])) h (.constant 5 []) (.sort (.successor .zero)) := .constant count_ rfl
  have listed {h : Hypotheses} {of : Term} (typed : Typed (counted.world.only (counted.world.ground [truth, count] [pair, list] [equality])) h of (.sort (.successor .zero))) : Typed (counted.world.only (counted.world.ground [truth, count] [pair, list] [equality])) h (.apply (.constant 12 [.zero]) of) (.sort (.successor .zero)) :=
    .apply (.constant list_ rfl) (.here _) (fun _ is => .named is) typed (.here _)
  exact {
    params := .sort
    fields := fun shape among place low => by
      cases List.mem_singleton.mp among
      match place, low with
      | 0, _ => exact listed counts
      | 1, _ => exact .function (listed counts) (key := 1) (by fresh []) (listed (.apply (.apply (.constant pair_ rfl) (.here _) (fun _ is => .named is) counts (.here _)) (.here _) (fun _ is => .named is) counts (.here _))) rfl
    names := by
      constructor
      · exact fun _ low => absurd low (Nat.not_lt_zero _)
      · intro shape among place low
        cases List.mem_singleton.mp among
        match place, low with
        | 0, _ | 1, _ => simp [Term.uses, count_, list_, pair_] }
theorem int_fits : int.Fits (counted.world.only (counted.world.ground [truth, count] [counts_kept, pair, list] [equality])) := by
  have count_ := declared_before (older := [counts_kept, pair, list]) (id := 5) (among_chain (by decide)) rfl
  exact {
    params := .sort
    fields := fun shape among place low => by
      simp only [int, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp low <;> exact .constant count_ rfl
    names := by constructor <;> simp [int, Term.uses, count_] }
/-- It is as `consistent_world` asks. -/
theorem counted_linked : counted.world.Linked [truth, count] [tree, int, counts_kept, pair, list] [equality] where
  stand := fun links among => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact ⟨truth_right, fun one inside => (counted_has (by simp [counted, inside])).1, (counted_has (one := (1, _, _)) List.mem_cons_self).2⟩
    · exact ⟨count_right, fun one inside => (counted_has (by simp [counted, inside])).1, rfl⟩
  apart := by decide
  equated := fun equating among => by
    cases List.mem_singleton.mp among
    exact ⟨show equality.ids.Nodup by decide, fun one inside => (counted_has (by simp [counted, inside])).1, rfl⟩
  equalities_apart := by simp
  unlike := by decide
  laid := by
    have away {older : List Pattern} {ids : List Int} (apart : ∀ id ∈ ids, id ∉ truth.ids ++ count.ids ++ older.flatMap (·.ids) ++ equality.ids) : ∀ id ∈ ids, ¬ counted.world.ground [truth, count] older [equality] id := fun id inside is => by
      refine apart id inside ?_
      simp only [List.mem_append, List.mem_flatMap]
      rcases is with (⟨_, among, is⟩ | ⟨_, among, is⟩ | ⟨_, among, is⟩) | is
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with rfl | rfl
        · exact .inl (.inl (.inl is))
        · exact .inl (.inl (.inr is))
      · exact .inl (.inr ⟨_, among, is⟩)
      · cases List.mem_singleton.mp among; exact .inr is
      · cases is
    have declared {pattern : Pattern} (inside : ∀ one ∈ pattern.added, one ∈ counted.added) : pattern.Declared counted.world := ⟨fun one among => (counted_has (inside one among)).1, (counted_has (inside _ List.mem_cons_self)).2⟩
    refine .more (.more (.more (.more (.more .none list_right (declared ?_) ?_ (away ?_) list_fits) pair_right (declared ?_) ?_ (away ?_) pair_fits) counts_kept_right (declared ?_) ?_ (away ?_) counts_kept_fits) int_right (declared ?_) ?_ (away ?_) int_fits) tree_right (declared ?_) ?_ (away ?_) tree_fits
    all_goals first | decide | exact fun one inside => by simp [counted, inside]
  blocks := fun id known => by
    obtain ⟨block, known⟩ := Option.ne_none_iff_exists'.mp known
    obtain ⟨entry, among, is⟩ := Written.find_block known
    have all : ∀ one ∈ counted.added, one.2.2.isSome → one.1 = 1 ∨ one.1 = 5 ∨ one.1 = 9 ∨ one.1 = 12 ∨ one.1 = 16 ∨ one.1 = 19 ∨ one.1 = 22 ∨ one.1 = 30 := by decide
    rcases all _ among (by simp [is]) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨truth, by simp, rfl⟩
    · exact .inl ⟨count, by simp, rfl⟩
    · exact .inr (.inr ⟨equality, by simp, rfl⟩)
    · exact .inr (.inl ⟨list, by simp, rfl⟩)
    · exact .inr (.inl ⟨pair, by simp, rfl⟩)
    · exact .inr (.inl ⟨counts_kept, by simp, rfl⟩)
    · exact .inr (.inl ⟨int, by simp, rfl⟩)
    · exact .inr (.inl ⟨tree, by simp, rfl⟩)
  shortcuts := fun _ _ => id
  settled := Written.settled counted_sound
  counts := fun _ is => by cases is; exact ⟨count, by simp, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  signs := fun _ _ is => by cases is; exact ⟨_, _, rfl, rfl⟩
  texts := nofun
  truths := fun _ _ is => by cases is; exact ⟨truth, by simp, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem counted_divided : counted.world.Divided [truth, count] [tree, int, counts_kept, pair, list] [equality] (some dividing) where
  right := fun one among => by
    cases among
    exact ⟨by decide, ⟨fun one inside => (counted_has (by simp [counted, inside])).1, rfl⟩, equality, by simp, rfl⟩
  apart := fun one among id inside is => by
    cases among
    have apart : ∀ id ∈ dividing.ids, id ∉ truth.ids ++ count.ids ++ tree.ids ++ int.ids ++ counts_kept.ids ++ pair.ids ++ list.ids ++ equality.ids := by decide
    refine apart id inside ?_
    rcases is with (⟨_, among, is⟩ | ⟨_, among, is⟩ | ⟨_, among, is⟩) | is
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl <;> simp only [List.mem_append, is, true_or, or_true]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_append, is, true_or, or_true]
    · cases List.mem_singleton.mp among; simp only [List.mem_append, is, or_true]
    · cases is
theorem counted_proves_no_falsehood : ¬ ∃ proof, Typed counted.world .none proof falsehood := by
  refine consistent_world_plain counted_linked counted_divided (.start fun id declared is => ?_) fun id declared is kind => ?_
  · obtain ⟨entry, among, _⟩ := Written.find_declared is
    simp only [counted, List.mem_append] at among
    have inside {added : List (Int × Entry)} (is : (id, entry) ∈ added) : id ∈ added.map (·.1) := List.mem_map_of_mem (f := (·.1)) is
    rcases among with (((((((is | is) | is) | is) | is) | is) | is) | is) | is
    · exact .inl (.inl (.inl ⟨truth, by simp, inside is⟩))
    · exact .inl (.inl (.inl ⟨count, by simp, inside is⟩))
    · exact .inl (.inl (.inr (.inr ⟨equality, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨list, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨pair, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨counts_kept, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨int, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨tree, by simp, inside is⟩)))
    · exact .inr ⟨dividing, rfl, inside is⟩
  · obtain ⟨entry, among, rfl⟩ := Written.find_declared is
    have all : ∀ one ∈ counted.added, (match one.2.1.kind with | .postulate => true | _ => false) = true → one.2.2.isSome = true ∨ one.1 ∈ dividing.ids := by decide
    rcases all _ among (by simp [kind]) with some_ | inside
    · left; rw [(counted_has among).2]; intro none_; rw [show entry.2 = none from none_] at some_; cases some_
    · exact .inr (.inr (.inl ⟨dividing, rfl, inside⟩))
#print axioms counted_proves_no_falsehood

/-! ### The functions computed at once, over this world's recursors -/

def functions : Counts := ⟨5, 6, 7, 8, 1, 3, 2, 4, 22, 23, 24, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41⟩
/-- This world with wax's functions on counts, of whatever type. -/
def reckoning : World := { counted.world with declared := fun id => match functions.values.lookup id with | some value => some ⟨[], .sort .zero, .value value⟩ | none => counted.world.declared id }
/-- The recursors of its counts and its truths are those that `counts_computed.lean` speaks of. -/
theorem functions_in : functions.In reckoning where
  counting := rfl
  recursor := ⟨_, _, rfl⟩
  split := ⟨_, _, rfl⟩
  values := fun one among => by
    simp only [Counts.values, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
/-- So seven by three is two, by the rules that open definitions and take counts apart. -/
theorem seven_by_three : Becomes reckoning .none (Counts.call functions.divide (.numeral 7) (.numeral 3)) (.numeral 2) := (Counts.divide_gets functions_in 7 3).1
end Language.Kernel
