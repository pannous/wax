/- One world with the truths, the counts, the equality and the quotients over it, a list, a tree, one with its forests, a list of so many, a pair, even and odd counts, a record of a list of counts and of a list of pairs of them, what all before a value stands before, a tree with a branch for each value of a type and one with a branch for each count, a type without a value, that two values of whatever types are one, and an int whose two cases hold a count each: what `consistent_world` asks is met. -/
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
def parting : Parting := ⟨9, 26, 27, 28, 29⟩
/-- A list of counts, and a list of pairs of counts. -/
def counts_kept : Pattern := bare_type [] (.successor .zero) 19 0 (fun _ => .sort .zero) [.bare 20 [none, none] (fun
  | 0 => .apply (.constant 12 [.zero]) (.constant 5 [])
  | _ => .apply (.constant 12 [.zero]) (.apply (.apply (.constant 16 [.zero]) (.constant 5 [])) (.constant 5 []))) (fun _ => .successor .zero)] 21 true true false
/-- An int: a count, or what is below zero. -/
def int : Pattern := bare_type [] (.successor .zero) 22 0 (fun _ => .sort .zero) [.bare 23 [none] (fun _ => .constant 5 []) (fun _ => .successor .zero), .bare 24 [none] (fun _ => .constant 5 []) (fun _ => .successor .zero)] 25 true false false
/-- A list of so many values: none, or for a count one more than a list of that many. -/
def row : Pattern := .alone ["u"] (.successor (.parameter "u")) 34 1 (fun _ => .sort (.successor (.parameter "u"))) 1 (fun _ => .constant 5 [])
  [.direct 35 [] (fun _ => .sort .zero) (fun _ => .zero) (fun _ _ => .sort .zero) (fun _ => .constant 6 []),
   .direct 36 [none, none, some 0] (fun | 0 => .constant 5 [] | _ => .bound 1) (fun | 0 => .successor .zero | _ => .successor (.parameter "u")) (fun _ _ => .bound 1) (fun _ => .apply (.constant 7 []) (.bound 1))] 37 true false false
/-- That a count is even, and that it is odd: zero is even, and a count is either once the one before is the other. -/
def parity : Pattern :=
  let after (id : Int) (other : Nat) : Shape := .direct id [none, some other] (fun _ => .constant 5 []) (fun _ => .successor .zero) (fun _ _ => .bound 0) (fun _ => .apply (.constant 7 []) (.bound 0))
  ⟨[], .zero, 0, fun _ => .sort .zero,
    [⟨49, 1, fun _ => .constant 5 [], [.direct 50 [] (fun _ => .sort .zero) (fun _ => .zero) (fun _ _ => .sort .zero) (fun _ => .constant 6 []), after 51 1], 52⟩,
     ⟨53, 1, fun _ => .constant 5 [], [after 54 0], 55⟩], false, false, true, false⟩
/-- A tree with a branch for each count: none, or one at each. -/
def fan : Pattern := bare_type [] (.successor .zero) 78 0 (fun _ => .sort .zero) [.bare 79 [] (fun _ => .sort .zero) (fun _ => .zero), ⟨80, [some 0], fun _ => .sort .zero, fun _ => .zero, fun _ _ => .sort .zero, fun _ => .sort .zero, fun _ => 1, fun _ _ => .constant 5 [], fun _ _ => .successor .zero⟩] 81 true false false
/-- The lists of counts, under a name of their own. -/
def tally : Valued := ⟨64, ⟨[], .sort (.successor .zero), .value (.apply (.constant 12 [.zero]) (.constant 5 []))⟩, .apply (.constant 12 [.zero]) (.constant 5 [])⟩
/-- A tally that is kept: the type of its field is that definition. -/
def tallied : Pattern := bare_type [] (.successor .zero) 65 0 (fun _ => .sort .zero) [.bare 66 [none] (fun _ => .constant 64 []) (fun _ => .successor .zero)] 67 true true false
def counted : Written where
  added := truth.added ++ count.added ++ equality.added ++ list.added ++ pair.added ++ counts_kept.added ++ int.added ++ tree.added ++ row.added ++ rose.added ++ parity.added ++ [(tally.id, tally.declared, none)] ++ tallied.added ++ founded.added ++ spread.added ++ fan.added ++ endless.added ++ alike.added ++ parting.added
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
    refine .bare ?_ ?_ (by decide) ?_ ?_
    · exact fun _ low => absurd low (Nat.not_lt_zero _)
    · intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with | 0, _ | 1, _ => simp [Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
    · simp [counts_kept, Level.parameters]
    · simp [counts_kept, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [counts_kept, Level.value]
  arms_below := Pattern.Direct.arms (pattern := counts_kept) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := fun _ => ⟨rfl, _, _, rfl, rfl, rfl, rfl⟩
  single := Pattern.only fun _ _ one => by cases one; exact ⟨rfl, nofun⟩
theorem int_right : int.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [int, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [int, Level.value]
  arms_below := Pattern.Direct.arms (pattern := int) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := nofun
  single := Pattern.only fun _ _ one => by cases one
/-- A type declared before, where these are. -/
theorem declared_before {older : List Layer} {id : Int} {declared : Declared} (among : grounds [truth, count] older [equality] id) (known : counted.world.declared id = some declared) : (counted.world.only (counted.world.ground [truth, count] older [equality])).declared id = some declared := World.only_declared.mpr ⟨.inl among, known⟩
theorem among_chain {older : List Layer} {id : Int} (inside : id ∈ count.ids) : grounds [truth, count] older [equality] id := .inl ⟨count, by simp, inside⟩
theorem among_older {older : List Layer} {pattern : Pattern} {id : Int} (among : .types pattern ∈ older) (inside : id ∈ pattern.ids) : grounds [truth, count] older [equality] id := .inr (.inl ⟨.types pattern, among, inside⟩)
theorem counts_kept_fits : counts_kept.Fits (counted.world.only (counted.world.ground [truth, count] [.types pair, .types list] [equality])) := by
  have count_ := declared_before (older := [.types pair, .types list]) (id := 5) (among_chain (by decide)) rfl
  have list_ := declared_before (older := [.types pair, .types list]) (id := 12) (among_older (pattern := list) (by simp) (by decide)) rfl
  have pair_ := declared_before (older := [.types pair, .types list]) (id := 16) (among_older (pattern := pair) (by simp) (by decide)) rfl
  have counts {h : Hypotheses} : Typed (counted.world.only (counted.world.ground [truth, count] [.types pair, .types list] [equality])) h (.constant 5 []) (.sort (.successor .zero)) := .constant count_ rfl
  have listed {h : Hypotheses} {of : Term} (typed : Typed (counted.world.only (counted.world.ground [truth, count] [.types pair, .types list] [equality])) h of (.sort (.successor .zero))) : Typed (counted.world.only (counted.world.ground [truth, count] [.types pair, .types list] [equality])) h (.apply (.constant 12 [.zero]) of) (.sort (.successor .zero)) :=
    .apply (.constant list_ rfl) (.here _) (fun _ is => .named is) typed (.here _)
  exact .bare (by decide) .sort (fun shape among place low => by
      cases List.mem_singleton.mp among
      match place, low with
      | 0, _ => exact listed counts
      | 1, _ => exact .function (listed counts) (key := 1) (by fresh []) (listed (.apply (.apply (.constant pair_ rfl) (.here _) (fun _ is => .named is) counts (.here _)) (.here _) (fun _ is => .named is) counts (.here _))) rfl) (.bare (by decide) (fun _ low => absurd low (Nat.not_lt_zero _)) (by
      intro shape among place low
      cases List.mem_singleton.mp among
      match place, low with
      | 0, _ | 1, _ => simp [Term.uses, count_, list_, pair_]))
theorem int_fits : int.Fits (counted.world.only (counted.world.ground [truth, count] [.types counts_kept, .types pair, .types list] [equality])) := by
  have count_ := declared_before (older := [.types counts_kept, .types pair, .types list]) (id := 5) (among_chain (by decide)) rfl
  exact .bare (by decide) .sort (fun shape among place low => by
      simp only [int, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl <;> obtain rfl := Nat.lt_one_iff.mp low <;> exact .constant count_ rfl)
    (by refine .bare (by decide) ?_ ?_ <;> simp [int, Term.uses, count_])
theorem row_right : row.Right where
  said := {
    params := by simp [row, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
    indices := Pattern.only (by simp [row, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters])
    fields := Pattern.only fun shape among place low => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact absurd low (Nat.not_lt_zero _)
      · match place, low with | 0, _ | 1, _ => simp [row, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters]
    own := by decide
    arms := Pattern.Direct.arms (pattern := row) (by decide)
    arm_ranks := Pattern.Direct.arms (pattern := row) (by decide)
    aims := Pattern.only fun shape among own low => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact absurd low (Nat.not_lt_zero _)
      · obtain rfl := Nat.lt_one_iff.mp low; exact fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, rfl, by simp [Term.Owns, Term.parameters]⟩
    targets := Pattern.only fun shape among _ _ => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl <;> exact ⟨Nat.le_of_ble_eq_true rfl, rfl, by simp [Term.Owns, Term.parameters]⟩
    ranks := Pattern.only fun shape among place low => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact absurd low (Nat.not_lt_zero _)
      · match place, low with | 0, _ | 1, _ => simp [row, Level.parameters]
    level := by simp [row, Level.parameters] }
  distinct := by decide
  apart := by decide
  below := Pattern.only fun shape among place low => by
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact absurd low (Nat.not_lt_zero _)
    · match place, low with | 0, _ | 1, _ => simp [row, Level.value]
  arms_below := Pattern.Direct.arms (pattern := row) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := nofun
  single := Pattern.only nofun
/-- As `fresh`, where the types of the binders are over those before. -/
local macro "fresh_row" listed:term : tactic => `(tactic| exact .listed $listed (by decide) (by decide) (by simp [row, Hypotheses.with, Hypotheses.none, Term.placed, Term.frees]))
/-- The rules let it in: each list lies at a count, that of a longer one after that of the list in it. -/
theorem row_fits : row.Fits (counted.world.only (counted.world.ground [truth, count] [.types tree, .types int, .types counts_kept, .types pair, .types list] [equality])) := by
  have known {id : Int} {declared : Declared} (inside : id ∈ count.ids) (is : counted.world.declared id = some declared) := declared_before (older := [.types tree, .types int, .types counts_kept, .types pair, .types list]) (among_chain inside) is
  have counts {h : Hypotheses} : Typed (counted.world.only (counted.world.ground [truth, count] [.types tree, .types int, .types counts_kept, .types pair, .types list] [equality])) h (.constant 5 []) (.sort (.successor .zero)) := .constant (known (id := 5) (by decide) rfl) rfl
  have types {h : Hypotheses} : Typed (counted.world.only (counted.world.ground [truth, count] [.types tree, .types int, .types counts_kept, .types pair, .types list] [equality])) h (row.header (row.kin 0)) (.sort (.imax (.successor (.successor (.parameter "u"))) (.imax (.successor .zero) (.successor (.successor (.parameter "u")))))) :=
    .function_type .sort (key := 5) (.listed [] (by decide) (by decide) (by simp)) (.function_type counts (key := 6) (.listed [] (by decide) (by decide) (by simp)) .sort)
  exact {
    params := .function .sort (key := 1) (by fresh []) .sort rfl
    indices := Pattern.only fun _ => .function .sort (key := 1) (by fresh []) (.function counts (key := 2) (by fresh []) .sort rfl) rfl
    fields := Pattern.only fun shape among place low => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact absurd low (Nat.not_lt_zero _)
      · match place, low with
        | 0, _ => exact .function .sort (key := 1) (by fresh []) counts rfl
        | 1, _ => exact .function .sort (key := 1) (by fresh []) (.function counts (key := 2) (by fresh_row [1]) (.free (key := 1) rfl) rfl) rfl
    arms := Pattern.Direct.arms (pattern := row) (by decide)
    aims := Pattern.only fun shape among own low => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact absurd low (Nat.not_lt_zero _)
      · obtain rfl := Nat.lt_one_iff.mp low
        exact fun _ => .function .sort (key := 1) (by fresh []) (.function counts (key := 2) (by fresh_row [1]) (.function (.free (key := 1) rfl) (key := 3) (by fresh_row [1, 2]) (.function types (key := 4) (by fresh_row [1, 2, 3])
          (.apply (.apply (.free (key := 4) rfl) (.here _) (fun _ is => .named is) (.free (key := 1) rfl) (.here _)) (.here _) (fun _ is => .named is) (.free (key := 2) rfl) (.here _)) rfl) rfl) rfl) rfl
    targets := Pattern.only fun _ shape among => by
      simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · exact .function .sort (key := 1) (by fresh []) (.function types (key := 4) (by fresh_row [1])
          (.apply (.apply (.free (key := 4) rfl) (.here _) (fun _ is => .named is) (.free (key := 1) rfl) (.here _)) (.here _) (fun _ is => .named is) (.constant (known (id := 6) (by decide) rfl) rfl) (.here _)) rfl) rfl
      · exact .function .sort (key := 1) (by fresh []) (.function counts (key := 2) (by fresh_row [1]) (.function (.free (key := 1) rfl) (key := 3) (by fresh_row [1, 2]) (.function types (key := 4) (by fresh_row [1, 2, 3])
          (.apply (.apply (.free (key := 4) rfl) (.here _) (fun _ is => .named is) (.free (key := 1) rfl) (.here _)) (.here _) (fun _ is => .named is) (.apply (.constant (known (id := 7) (by decide) rfl) rfl) (.here _) (fun _ is => .named is) (.free (key := 2) rfl) (.here _)) (.here _)) rfl) rfl) rfl) rfl
    names := {
      params := by simp [row, Term.uses]
      indices := Pattern.only (by simp [row, Term.uses, known (id := 5) (by decide) rfl])
      fields := Pattern.only fun shape among place low => by
        simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with rfl | rfl
        · exact absurd low (Nat.not_lt_zero _)
        · match place, low with | 0, _ | 1, _ => simp [Term.uses, known (id := 5) (by decide) rfl]
      arms := Pattern.Direct.arms (pattern := row) (by decide)
      aims := Pattern.only fun shape among own low => by
        simp only [row, List.mem_cons, List.not_mem_nil, or_false] at among
        rcases among with rfl | rfl
        · exact absurd low (Nat.not_lt_zero _)
        · obtain rfl := Nat.lt_one_iff.mp low; exact fun _ _ _ => nofun
      targets := Pattern.only (by simp [row, Term.uses, known (id := 6) (by decide) rfl, known (id := 7) (by decide) rfl]) } }
/-- Whatever holds of each of the two and of the cases of each. -/
theorem parity_each {motive : Kin → Shape → Prop} (zero : motive (parity.kin 0) ((parity.kin 0).cases[0]'(by decide))) (even : motive (parity.kin 0) ((parity.kin 0).cases[1]'(by decide))) (odd : motive (parity.kin 1) ((parity.kin 1).cases[0]'(by decide))) : ∀ kin ∈ parity.kinds, ∀ shape ∈ kin.cases, motive kin shape := by
  intro kin one shape among
  simp only [parity, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at among
  · rcases among with rfl | rfl <;> assumption
  · subst among; exact odd
theorem parity_right : parity.Right where
  said := {
    params := fun _ => nofun
    indices := by simp [parity, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters]
    fields := parity_each (fun _ => nofun) (fun _ _ => ⟨Nat.zero_le _, rfl, nofun⟩) fun _ _ => ⟨Nat.zero_le _, rfl, nofun⟩
    own := by decide
    arms := Pattern.Direct.arms (by decide)
    arm_ranks := Pattern.Direct.arms (by decide)
    aims := parity_each (fun _ => nofun) (fun own low => by obtain rfl := Nat.lt_one_iff.mp low; exact fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩) fun own low => by obtain rfl := Nat.lt_one_iff.mp low; exact fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩
    targets := parity_each (fun _ _ => ⟨Nat.zero_le _, rfl, nofun⟩) (fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩) fun _ _ => ⟨Nat.le_of_ble_eq_true rfl, rfl, nofun⟩
    ranks := parity_each (fun _ _ _ => nofun) (fun _ _ _ => nofun) fun _ _ _ => nofun
    level := nofun }
  distinct := by decide
  apart := by decide
  below := fun _ _ _ _ _ _ => .inr rfl
  arms_below := Pattern.Direct.arms (pattern := parity) (by decide)
  above := fun _ _ => rfl
  anywhere := nofun
  k := nofun
  plain := nofun
  single := by simp [parity]
/-- What is declared before these two. -/
local notation "before_parity" => World.only counted.world (World.ground counted.world [truth, count] [Layer.types rose, Layer.types row, Layer.types tree, Layer.types int, Layer.types counts_kept, Layer.types pair, Layer.types list] [equality])
/-- The rules let them in: what is said of a count lies at it, and what follows at the one after. -/
theorem parity_fits : parity.Fits (before_parity) := by
  have known {id : Int} {declared : Declared} (inside : id ∈ count.ids) (is : counted.world.declared id = some declared) : World.declared (before_parity) id = some declared := declared_before (among_chain inside) is
  have counts {h : Hypotheses} : Typed (before_parity) h (.constant 5 []) (.sort (.successor .zero)) := .constant (known (id := 5) (by decide) rfl) rfl
  -- either is said of a count
  have of_count {h : Hypotheses} : Typed (before_parity) h (.pi (.constant 5 []) (.sort .zero)) (.sort (.imax (.successor .zero) (.successor .zero))) := .function_type counts (key := 6) (.listed [] (by decide) (by decide) (by simp)) .sort
  have aimed : Typed (before_parity) .none (.lambda (.constant 5 []) (.lambda (.pi (.constant 5 []) (.sort .zero)) (.apply (.bound 0) (.bound 1)))) (.pi (.constant 5 []) (.pi (.pi (.constant 5 []) (.sort .zero)) (.sort .zero))) :=
    .function counts (key := 1) (by fresh []) (.function of_count (key := 2) (by fresh [1]) (.apply (.free (key := 2) rfl) (.here _) (fun _ is => .named is) (.free (key := 1) rfl) (.here _)) rfl) rfl
  have next : Typed (before_parity) .none (.lambda (.constant 5 []) (.lambda (.pi (.constant 5 []) (.sort .zero)) (.apply (.bound 0) (.apply (.constant 7 []) (.bound 1))))) (.pi (.constant 5 []) (.pi (.pi (.constant 5 []) (.sort .zero)) (.sort .zero))) :=
    .function counts (key := 1) (by fresh []) (.function of_count (key := 2) (by fresh [1]) (.apply (.free (key := 2) rfl) (.here _) (fun _ is => .named is) (.apply (.constant (known (id := 7) (by decide) rfl) rfl) (.here _) (fun _ is => .named is) (.free (key := 1) rfl) (.here _)) (.here _)) rfl) rfl
  have of_none : Typed (before_parity) .none (.lambda (.pi (.constant 5 []) (.sort .zero)) (.apply (.bound 0) (.constant 6 []))) (.pi (.pi (.constant 5 []) (.sort .zero)) (.sort .zero)) :=
    .function of_count (key := 2) (by fresh []) (.apply (.free (key := 2) rfl) (.here _) (fun _ is => .named is) (.constant (known (id := 6) (by decide) rfl) rfl) (.here _)) rfl
  have at_first {motive : Nat → Prop} (first : motive 0) : ∀ own, own < 1 → motive own := fun _ low => Nat.lt_one_iff.mp low ▸ first
  exact {
    params := .sort
    indices := by
      have spots : Typed (before_parity) .none (.lambda (.constant 5 []) (.sort .zero)) (.pi (.constant 5 []) (.sort (.successor .zero))) := .function counts (key := 1) (by fresh []) .sort rfl
      intro kin one _
      simp only [parity, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl <;> exact spots
    fields := parity_each (fun _ => nofun) (at_first counts) (at_first counts)
    arms := Pattern.Direct.arms (by decide)
    aims := parity_each (fun _ => nofun) (at_first fun _ => aimed) (at_first fun _ => aimed)
    targets := fun kin one _ shape among => parity_each (motive := fun kin shape => parity.Aimed _ kin shape shape.fields 0 (fun _ => .sort .zero) shape.target) of_none next next kin one shape among
    names := {
      params := fun _ => nofun
      indices := by simp [parity, Term.uses, known (id := 5) (by decide) rfl]
      fields := parity_each (fun _ => nofun) (fun _ _ => by simp [parity, Pattern.kin, Term.uses, known (id := 5) (by decide) rfl]) fun _ _ => by simp [parity, Pattern.kin, Term.uses, known (id := 5) (by decide) rfl]
      arms := Pattern.Direct.arms (by decide)
      aims := parity_each (fun _ => nofun) (fun _ _ _ _ _ => nofun) fun _ _ _ _ _ => nofun
      targets := parity_each (fun _ _ => by simp [parity, Pattern.kin, Term.uses, known (id := 6) (by decide) rfl]) (fun _ _ => by simp [parity, Pattern.kin, Term.uses, known (id := 7) (by decide) rfl]) fun _ _ => by simp [parity, Pattern.kin, Term.uses, known (id := 7) (by decide) rfl] } }
local notation "before_tally" => World.only counted.world (World.ground counted.world [truth, count] [Layer.types parity, Layer.types rose, Layer.types row, Layer.types tree, Layer.types int, Layer.types counts_kept, Layer.types pair, Layer.types list] [equality])
theorem tally_fits : tally.Fits counted.world (before_tally) := by
  have count_ : World.declared (before_tally) 5 = some _ := declared_before (among_chain (by decide)) rfl
  have list_ : World.declared (before_tally) 12 = some _ := declared_before (among_older (pattern := list) (by simp) (by decide)) rfl
  exact {
    declared := (counted_has (one := (64, tally.declared, none)) (by simp [counted, tally])).1
    licensed := ⟨false, .value .., {
      owns := by simp [tally, Term.Owns, Term.parameters, Level.parameters]
      typed := ⟨_, _, .sort, .here _, nofun⟩
      valued := fun _ is => by cases is; exact ⟨_, .apply (.constant list_ rfl) (.here _) (fun _ is => .named is) (.constant count_ rfl) (.here _), .here _⟩
      row := nofun }⟩
    names := fun used ⟨_, among, uses⟩ => by
      simp only [tally, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl
      · cases uses
      · rcases uses with rfl | rfl <;> simp [count_, list_] }
theorem tallied_right : tallied.Right where
  said := by refine .bare ?_ ?_ (by decide) ?_ ?_ <;> simp [tallied, Pattern.Within, Term.loose, Term.frees, Term.Owns, Term.parameters, Level.parameters]
  distinct := by decide
  apart := by decide
  below := by simp [tallied, Level.value]
  arms_below := Pattern.Direct.arms (pattern := tallied) (by decide)
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := fun _ => ⟨rfl, _, _, rfl, rfl, rfl, rfl⟩
  single := Pattern.only fun _ _ one => by cases one; exact ⟨rfl, nofun⟩
/-- The world that lets this type in is told of the definition its field names. -/
theorem tallied_fits : tallied.Fits (counted.world.only (counted.world.ground [truth, count] [.value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list] [equality])) := by
  have tally_ := declared_before (older := [.value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list]) (.inr (.inl ⟨.value tally, List.mem_cons_self, List.mem_singleton_self _⟩)) tally_fits.declared
  exact .bare (by decide) .sort (fun shape among place low => by
      cases List.mem_singleton.mp among
      obtain rfl := Nat.lt_one_iff.mp low; exact .constant tally_ rfl)
    (.bare (by decide) (fun _ => nofun) fun shape among place low id uses none_ => by
      cases List.mem_singleton.mp among
      cases uses; cases none_.symm.trans tally_)
/-- Its cases hold nothing of another type, and the second one value of its own. -/
theorem fan_alone {motive : Shape → Nat → Prop} : ∀ shape ∈ (fan.kin 0).cases, ∀ place, place < shape.fields → motive shape place :=
  have none_ : ∀ shape ∈ (fan.kin 0).cases, shape.fields = 0 := by decide
  fun shape among _ low => absurd (none_ shape among ▸ low) (Nat.not_lt_zero _)
theorem fan_held {motive : Shape → Nat → Prop} (one : motive ((fan.kin 0).cases[1]'(by decide)) 0) : ∀ shape ∈ (fan.kin 0).cases, ∀ own, own < shape.holds → motive shape own := fun shape among own low => by
  simp only [fan, Pattern.kin, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · exact absurd low (Nat.not_lt_zero _)
  · obtain rfl := Nat.lt_one_iff.mp low; exact one
theorem fan_right : fan.Right where
  said := {
    params := fun _ => nofun
    indices := Pattern.only fun _ => nofun
    fields := Pattern.only fan_alone
    own := by decide
    arms := Pattern.only (fan_held (at_first ⟨Nat.zero_le _, rfl, nofun⟩))
    aims := Pattern.only (fan_held fun _ => nofun)
    targets := Pattern.only fun _ _ _ => nofun
    ranks := Pattern.only fan_alone
    arm_ranks := Pattern.only (fan_held (at_first nofun))
    level := nofun }
  distinct := by decide
  apart := by decide
  below := Pattern.only fan_alone
  arms_below := Pattern.only (fan_held (at_first fun _ => Nat.le_refl _))
  above := nofun
  anywhere := fun _ => ⟨rfl, .inl fun _ => Nat.succ_ne_zero _⟩
  k := nofun
  plain := nofun
  single := Pattern.only fun _ _ => nofun
theorem fan_fits : fan.Fits (counted.world.only (counted.world.ground [truth, count] [.types spread, .types founded, .types tallied, .value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list] [equality])) := by
  have count_ := declared_before (older := [.types spread, .types founded, .types tallied, .value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list]) (among_chain (id := 5) (by decide)) rfl
  exact {
    params := .sort
    indices := Pattern.only nofun
    fields := Pattern.only fan_alone
    arms := Pattern.only (fan_held (at_first (.constant count_ rfl)))
    aims := Pattern.only (fan_held nofun)
    targets := Pattern.only nofun
    names := {
      params := fun _ => nofun
      indices := Pattern.only fun _ => nofun
      fields := Pattern.only fan_alone
      arms := Pattern.only (fan_held (at_first fun id is none_ => by cases is; cases none_.symm.trans count_))
      aims := Pattern.only (fan_held fun _ => nofun)
      targets := Pattern.only fun _ _ _ => nofun } }
/-- It is as `consistent_world` asks. -/
theorem counted_linked : counted.world.Linked [truth, count] [.types alike, .types endless, .types fan, .types spread, .types founded, .types tallied, .value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list] [equality] where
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
    have away {older : List Layer} {ids : List Int} (apart : ∀ id ∈ ids, id ∉ truth.ids ++ count.ids ++ older.flatMap (·.ids) ++ equality.ids) : ∀ id ∈ ids, ¬ counted.world.ground [truth, count] older [equality] id := fun id inside is => by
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
    have declared {pattern : Pattern} (inside : ∀ one ∈ pattern.added, one ∈ counted.added) : pattern.Declared counted.world := ⟨fun one among => (counted_has (inside one among)).1, fun id among => by
      obtain ⟨s, rfl⟩ := Pattern.types_are among
      exact (counted_has (inside _ (Pattern.own_among Pattern.own_type))).2⟩
    have fits {pattern : Pattern} {before : World} (right : pattern.Right) (inside : ∀ one ∈ pattern.added, one ∈ counted.added) (wider : pattern.Wider) (fits : pattern.Fits before) : (Layer.types pattern).Fits counted.world before := ⟨right, declared inside, wider, fits⟩
    refine .more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more .none (away ?_) (fits list_right ?_ ?_ list_fits)) (away ?_) (fits pair_right ?_ ?_ pair_fits)) (away ?_) (fits counts_kept_right ?_ ?_ counts_kept_fits)) (away ?_) (fits int_right ?_ ?_ int_fits))
      (away ?_) (fits tree_right ?_ ?_ tree_fits)) (away ?_) (fits row_right ?_ ?_ row_fits)) (away ?_) (fits rose_right ?_ ?_ rose_fits)) (away ?_) (fits parity_right ?_ ?_ parity_fits)) (away ?_) tally_fits) (away ?_) (fits tallied_right ?_ ?_ tallied_fits)) (away ?_) (fits founded_right ?_ ?_ founded_fits)) (away ?_) (fits spread_right ?_ ?_ spread_fits)) (away ?_) (fits fan_right ?_ ?_ fan_fits)) (away ?_) (fits endless_right ?_ ?_ endless_fits)) (away ?_) (fits alike_right ?_ ?_ alike_fits)
    all_goals first | decide | exact fun one inside => by simp [counted, inside]
  blocks := fun id known => by
    obtain ⟨block, known⟩ := Option.ne_none_iff_exists'.mp known
    obtain ⟨entry, among, is⟩ := Written.find_block known
    have all : ∀ one ∈ counted.added, one.2.2.isSome → one.1 = 1 ∨ one.1 = 5 ∨ one.1 = 9 ∨ one.1 = 12 ∨ one.1 = 16 ∨ one.1 = 19 ∨ one.1 = 22 ∨ one.1 = 30 ∨ one.1 = 34 ∨ one.1 = 42 ∨ one.1 = 45 ∨ one.1 = 49 ∨ one.1 = 53 ∨ one.1 = 65 ∨ one.1 = 72 ∨ one.1 = 75 ∨ one.1 = 78 ∨ one.1 = 82 ∨ one.1 = 85 := by decide
    rcases all _ among (by simp [is]) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨truth, by simp, rfl⟩
    · exact .inl ⟨count, by simp, rfl⟩
    · exact .inr (.inr ⟨equality, by simp, rfl⟩)
    · exact .inr (.inl ⟨list, by simp, by decide⟩)
    · exact .inr (.inl ⟨pair, by simp, by decide⟩)
    · exact .inr (.inl ⟨counts_kept, by simp, by decide⟩)
    · exact .inr (.inl ⟨int, by simp, by decide⟩)
    · exact .inr (.inl ⟨tree, by simp, by decide⟩)
    · exact .inr (.inl ⟨row, by simp, by decide⟩)
    · exact .inr (.inl ⟨rose, by simp, by decide⟩)
    · exact .inr (.inl ⟨rose, by simp, by decide⟩)
    · exact .inr (.inl ⟨parity, by simp, by decide⟩)
    · exact .inr (.inl ⟨parity, by simp, by decide⟩)
    · exact .inr (.inl ⟨tallied, by simp, by decide⟩)
    · exact .inr (.inl ⟨founded, by simp, by decide⟩)
    · exact .inr (.inl ⟨spread, by simp, by decide⟩)
    · exact .inr (.inl ⟨fan, by simp, by decide⟩)
    · exact .inr (.inl ⟨endless, by simp, by decide⟩)
    · exact .inr (.inl ⟨alike, by simp, by decide⟩)
  shortcuts := fun _ _ => id
  settled := Written.settled counted_sound
  counts := fun _ is => by cases is; exact ⟨count, by simp, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  signs := fun _ _ is => by cases is; exact ⟨_, _, rfl, rfl⟩
  texts := nofun
  truths := fun _ _ is => by cases is; exact ⟨truth, by simp, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem counted_divided : counted.world.Divided [truth, count] [.types alike, .types endless, .types fan, .types spread, .types founded, .types tallied, .value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list] [equality] (some parting) where
  right := fun one among => by
    cases among
    exact ⟨by decide, ⟨fun one inside => (counted_has (by simp [counted, inside])).1, rfl⟩, equality, by simp, rfl⟩
  apart := fun one among id inside is => by
    cases among
    have apart : ∀ id ∈ parting.ids, id ∉ truth.ids ++ count.ids ++ List.flatMap Layer.ids [.types alike, .types endless, .types fan, .types spread, .types founded, .types tallied, .value tally, .types parity, .types rose, .types row, .types tree, .types int, .types counts_kept, .types pair, .types list] ++ equality.ids := by decide
    refine apart id inside ?_
    simp only [List.mem_append]
    rcases is with (⟨_, among, is⟩ | ⟨_, among, is⟩ | ⟨_, among, is⟩) | is
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl <;> simp only [is, true_or, or_true]
    · exact .inl (.inr (List.mem_flatMap.mpr ⟨_, among, is⟩))
    · cases List.mem_singleton.mp among; exact .inr is
    · cases is
theorem counted_proves_no_falsehood : ¬ ∃ proof, Typed counted.world .none proof falsehood := by
  refine consistent_world_plain counted_linked counted_divided (.start fun id declared is => ?_) fun id declared is kind => ?_
  · obtain ⟨entry, among, _⟩ := Written.find_declared is
    simp only [counted, List.mem_append] at among
    have inside {added : List (Int × Entry)} (is : (id, entry) ∈ added) : id ∈ added.map (·.1) := List.mem_map_of_mem (f := (·.1)) is
    rcases among with (((((((((((((((((is | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is) | is
    · exact .inl (.inl (.inl ⟨truth, by simp, inside is⟩))
    · exact .inl (.inl (.inl ⟨count, by simp, inside is⟩))
    · exact .inl (.inl (.inr (.inr ⟨equality, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types list, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types pair, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types counts_kept, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types int, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types tree, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types row, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types rose, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types parity, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.value tally, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types tallied, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types founded, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types spread, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types fan, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types endless, by simp, inside is⟩)))
    · exact .inl (.inl (.inr (.inl ⟨.types alike, by simp, inside is⟩)))
    · exact .inr ⟨parting, rfl, inside is⟩
  · obtain ⟨entry, among, rfl⟩ := Written.find_declared is
    have all : ∀ one ∈ counted.added, (match one.2.1.kind with | .postulate => true | _ => false) = true → one.2.2.isSome = true ∨ one.1 ∈ parting.ids := by decide
    rcases all _ among (by simp [kind]) with some_ | inside
    · left; rw [(counted_has among).2]; intro none_; rw [show entry.2 = none from none_] at some_; cases some_
    · exact .inr (.inr (.inl ⟨parting, rfl, inside⟩))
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
/-- The quotient function in a pair, beside a count. -/
def kept : Term := (Term.constant 17 [.zero]).applied [.pi (.constant 5 []) (.pi (.constant 5 []) (.constant 5 [])), .constant 5 [], .constant functions.divide [], .constant 6 []]
/-- That world with the pair kept opaque, and a function that takes the first out of it. -/
def keeping : World := { reckoning with declared := fun id => if id = 70 then some ⟨[], .sort .zero, .opaque⟩ else if id = 71 then some ⟨[], .sort .zero, .value (.projection 16 1 (.constant 70 []))⟩ else reckoning.declared id }
/-- Once the pair is opened it computes as the function in it does, so `World.Computed` holds of such a function too. -/
theorem kept_seven_by_three : Becomes (keeping.opened fun id => if id = 70 then some kept else none) .none (Counts.call 71 (.numeral 7) (.numeral 3)) (.numeral 2) := by
  have has : functions.In keeping := {
    counting := rfl
    recursor := ⟨_, _, rfl⟩
    split := ⟨_, _, rfl⟩
    values := fun one among => by
      simp only [Counts.values, List.mem_cons, List.not_mem_nil, or_false] at among
      rcases among with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩ }
  have bare {next : Term} (none_ : next.frees = []) {one : Term} : ∀ id ∈ next.frees, Reached .none one id := by rw [none_]; exact fun _ => nofun
  refine .past (bare rfl) (.apply (.apply (.past (bare rfl) (.delta rfl rfl) (.past (bare rfl) (.projection (.delta rfl rfl)) ?_)) (.here _)) (.here _)) (Counts.divide_gets has.opened 7 3).1
  exact .field (single := ⟨2, 17, 2, ["u"], _, _⟩) (place := 0) (parameters := [.pi (.constant 5 []) (.pi (.constant 5 []) (.constant 5 [])), .constant 5 []]) (fields := [.constant functions.divide [], .constant 6 []]) rfl rfl rfl rfl
end Language.Kernel
