/- What a shortcut makes of two counts, and the count a term computes to. -/
import endings
import opening
import unfolding
import longs
import powers
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

/-! ### Arithmetic where the checker stands -/

/-- The value is this size. -/
def SizeOf (n : Nat) (_ : List Term) (objects : List Object) (value : Value) : Prop := Whole objects n value
theorem sized_comes {n : Nat} {key : String} {values : List Value} {state : State} (h : Stands world types s state.objects) (makes : Calls exported key values state (Sizes state n)) : Calls exported key values state (Comes world types s state (SizeOf n)) := by
  refine makes.then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨more, rfl, is⟩ := given
  exact ⟨types, _, rfl, h.beside more, (is (s.seen state.objects) (by simp [Site.seen, hide])).seen (h.seen_more more)⟩
theorem Stands.one_kept {objects : List Object} (h : Stands world types s objects) : ∃ one, Whole (s.seen objects) 1 one ∧ ∀ (state : State), state.globals = s.shared → ∀ (locals : List (String × Value)) (others : List Object) post,
    Calls exported (key% "ONE () -> Magnitude") [] (State.mk locals state.globals others state.world) post ↔ post (.value one) (State.mk locals state.globals others state.world) := by
  obtain ⟨one, kept_there, single⟩ := h.constants.one
  refine ⟨one, single, fun state shares locals others post => ?_⟩
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight [shares, kept_there]
theorem Stands.zero_kept {objects : List Object} (h : Stands world types s objects) : ∃ nought, Whole (s.seen objects) 0 nought ∧ ∀ (state : State), state.globals = s.shared → ∀ (locals : List (String × Value)) (others : List Object) post,
    Calls exported (key% "ZERO () -> Magnitude") [] (State.mk locals state.globals others state.world) post ↔ post (.value nought) (State.mk locals state.globals others state.world) := by
  obtain ⟨nought, kept_there, zero⟩ := h.constants.none
  refine ⟨nought, zero, fun state shares locals others post => ?_⟩
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  straight [shares, kept_there]
theorem raised_comes {x k : Nat} {one : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (first : Whole (s.seen state.objects) x one) :
    Calls exported (key% "raised (Magnitude, int) -> Magnitude") [one, .int k] state (Comes world types s state (SizeOf (x ^ k))) := by
  obtain ⟨unit, single, kept_⟩ := h.one_kept
  refine (raised_makes k state (first.seen hide_sees) (kept_ state shares) (single.seen hide_sees)).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨more, rfl, is⟩ := given
  exact ⟨types, _, rfl, h.beside more, (is (s.seen state.objects) (by simp [Site.seen, hide]) single).seen (h.seen_more more)⟩
/-- What a division gives: a record of the quotient and the rest. -/
def Parts (x y : Nat) (_ : List Term) (objects : List Object) (value : Value) : Prop := ∃ address quotient rest, value = .object address ∧ objects[address]? = some (.record "Division" [("quotient", quotient), ("rest", rest)]) ∧
  Whole objects (x / y) quotient ∧ Whole objects (x % y) rest
theorem divided_comes {x y : Nat} {one two : Value} {state : State} (h : Stands world types s state.objects) (first : Whole (s.seen state.objects) x one) (second : Whole (s.seen state.objects) y two) (some_divisor : 0 < y) :
    Calls exported (key% "divided (Magnitude, Magnitude) -> Division") [one, two] state (Comes world types s state (Parts x y)) := by
  refine (divided_makes state (first.seen hide_sees) (second.seen hide_sees) some_divisor).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨more, quotient, rest, address, rfl, rfl, is⟩ := given
  obtain ⟨record, a, b⟩ := is (s.seen state.objects) (by simp [Site.seen, hide])
  have sees : Sees (s.seen state.objects ++ more) (s.seen (state.objects ++ more)) := h.seen_more more
  exact ⟨types, _, rfl, h.beside more, address, quotient, rest, rfl, sees record (by nofun), a.seen sees, b.seen sees⟩
theorem size_empty {n : Nat} {value : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (is : Whole seen n value) :
    Calls exported (key% "is_zero (Magnitude) -> bool") [value] state (Right fun value after => after = state ∧ value = .truth (n = 0)) := by
  obtain ⟨limbs, ⟨address, list, rfl, record, there, -⟩, rfl, bounded, topped⟩ := is
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (sees record (by nofun)), List.lookup]
  refine (empty_is _ (by exact sees there (by nofun)) _).mpr ?_
  straight []
  cases limbs with
  | nil => simp [digits, worth]
  | cons first rest => have := (Nat.pow_pos (by decide) : 0 < 1000000000 ^ ((first :: rest).length - 1)); have := worth_least topped (by simp); simp [digits]; omega
rests_on size_empty

/-! ### A literal's count -/

missing_word size "Magnitude"
missing_word counts "Numbers"
missing_word whole_numbers "Integers"
theorem count_low {term : Term} {n : Nat} (counts : term.count = some n) : (∃ value : Int, term = .numeral value ∧ value = n) ∨ ∃ limbs : List Int, term = .large limbs ∧ worth (limbs.map Int.toNat) = n := by
  cases term <;> simp only [Term.count] at counts <;> first | cases counts | skip
  · split at counts
    · cases counts; exact .inl ⟨_, rfl, by omega⟩
    · cases counts
  · exact .inr ⟨_, rfl, rfl⟩
/-- `whole_of` of a literal, forced. -/
theorem whole_of_comes {term : Term} {n : Nat} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) (counts : term.count = some n) (fits : Fit world types 0 term) :
    Calls exported (key% "whole_of (Term) -> Magnitude?") [x] state (Comes world types s state fun types objects value => (∃ address, value = .object address) ∧ SizeOf n types objects value) := by
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  rcases count_low counts with ⟨value, rfl, rfl⟩ | ⟨limbs, rfl, rfl⟩
  · obtain rfl := shaped
    straight [reads]
    ending sized_comes (state := State.mk _ _ _ _) (by exact h) (magnitude_counted n _)
    rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
    obtain ⟨_, ⟨address, _, rfl, _⟩, _⟩ := id held1
    exact ⟨types1, _, rfl, since1, ⟨address, rfl⟩, held1⟩
  · obtain ⟨parts, rfl, bounded, topped, some_worth⟩ := id fits
    obtain ⟨number, list, rfl, record, there⟩ := shaped
    straight [reads]
    exact ⟨types, .here h, parts, ⟨number, list, rfl, record, by simpa [digits, Listed, Function.comp_def] using there, trivial⟩, by simp [Function.comp_def], bounded, topped⟩
rests_on whole_of_comes
theorem size_forced (address : Nat) : Gives exported (key% "! (Magnitude?) -> Magnitude") [.object address] (.object address) := by word_does [↓(size_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
/-- Forced, a value there is itself, and one missing fails. -/
theorem counts_forced {value : Value} (is : value = .nothing ∨ ∃ address, value = .object address) (state : State) : Calls exported (key% "! (Numbers?) -> Numbers") [value] state (Right fun result after => after = state ∧ result = value ∧ ∃ address, value = .object address) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  rcases is with rfl | ⟨address, rfl⟩
  · straight [↓(counts_missing (.inl ⟨rfl, rfl⟩)).calls]
    exact (raises _ _).ends_so fun _ _ no => no.elim
  · straight [↓(counts_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
theorem whole_numbers_forced {value : Value} (is : value = .nothing ∨ ∃ address, value = .object address) (state : State) : Calls exported (key% "! (Integers?) -> Integers") [value] state (Right fun result after => after = state ∧ result = value ∧ ∃ address, value = .object address) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  rcases is with rfl | ⟨address, rfl⟩
  · straight [↓(whole_numbers_missing (.inl ⟨rfl, rfl⟩)).calls]
    exact (raises _ _).ends_so fun _ _ no => no.elim
  · straight [↓(whole_numbers_missing (.inr ⟨⟨address, rfl⟩, rfl⟩)).calls]
rests_on whole_numbers_forced

/-! ### A shortcut on two literals -/

/-- What a shortcut comes to: nothing, or what it gives. -/
def Given (world : World) (counting : Counting) (shortcut : Shortcut) (a b : Nat) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ result, Held objects result value ∧ shortcut.Gives counting world.signs a b result ∧ Fit world types 0 result
theorem LiteralOf.given {counting : Counting} {shortcut : Shortcut} {a b n : Nat} {types : List Term} {objects : List Object} {value : Value} (gives : ∀ result : Term, result.count = some n → shortcut.Gives counting world.signs a b result) (h : LiteralOf n types objects value) :
    Perhaps (Given world counting shortcut a b) types objects value := let ⟨_, held, counts, fits⟩ := h; .inr ⟨held.address, _, held, gives _ counts, fits _ _⟩
theorem standing_least (x y : Nat) : (standing x y ≤ 0 ↔ x ≤ y) ∧ (standing x y = 0 ↔ x = y) ∧ (0 < standing x y ↔ y < x) := by
  unfold standing; split <;> (try split) <;> omega
theorem gap_comes {a b : Nat} {case one two : Value} {negative : Term} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hc : Held (s.seen state.objects) negative case) (first : Whole (s.seen state.objects) a one)
    (second : Whole (s.seen state.objects) b two) (less : b < a) (fits : Fit world types 0 negative) :
    Calls exported (key% "gap_case (Term, Magnitude, Magnitude) -> Term") [case, one, two] state (Comes world types s state fun types objects value => ∃ result, Held objects (.apply negative result) value ∧ result.count = some (a - b - 1) ∧ Fit world types 0 (.apply negative result)) := by
  obtain ⟨unit, single, kept_⟩ := h.one_kept
  have kept_ := kept_ state shares
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward sized_comes (n := a - b) (state := State.mk _ _ _ _) (by exact h) (difference_makes _ (by exact first.seen hide_sees) (by exact second.seen hide_sees) (by omega))
  rintro gap _ ⟨types1, objects1, rfl, since1, held1⟩
  straight [↓kept_]
  onward sized_comes (n := a - b - 1) (state := State.mk _ _ _ _) (by exact since1.stands) (difference_makes _ (by exact Whole.seen held1 hide_sees) (by exact (single.seen since1.sees).seen hide_sees) (by omega))
  rintro less_ _ ⟨types2, objects2, rfl, since2, held2⟩
  straight []
  onward count_literal_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact held2)
  rintro literal _ ⟨types3, objects3, rfl, since3, number, held3, counts, fit⟩
  straight []
  have since := (since1.then since2).then since3
  ending Stands.makes (state := State.mk _ _ _ _) (by exact since3.stands) (apply_made _ (by exact hc.seen since.sees) (by exact held3)) fun sees held => held.seen sees
  rintro value _ ⟨types4, objects4, rfl, since4, held4⟩
  exact ⟨types4, _, rfl, since.then since4, number, held4, counts, (since.then since4).fits fits, fit _ _⟩
rests_on gap_comes
theorem whole_numbers_in_place (value : Value) : Gives exported (key% "in_place (Integers) -> Integers") [value] value := by word_does []
theorem counts_in_place (value : Value) : Gives exported (key% "in_place (Numbers) -> Numbers") [value] value := by word_does []
theorem first_number {program : Program} {n v : Int} {patterns : List Pattern} {result : Form} {results : List Form} {state : State} {post : Post} : doesFirst program (.number n :: patterns) (result :: results) (.int v) state post ↔
    (v = n → does program result state post) ∧ (v ≠ n → doesFirst program patterns results (.int v) state post) := by
  by_cases same : v = n <;> simp [doesFirst, Pattern.held, State.hold, same]
theorem shortcut_comes {counting : Counting} {shortcut : Shortcut} {a b : Nat} {one other : Term} {environment x y : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (known : world.counting = some counting) (whole : world.Whole)
    (tells : Tells world s.outside (s.seen state.objects) environment) (hx : Held (s.seen state.objects) one x) (hy : Held (s.seen state.objects) other y) (first : one.count = some a) (second : other.count = some b) (fits_one : Fit world types 0 one) (fits_other : Fit world types 0 other) :
    Calls exported (key% "shortcut_value (Environment, Shortcut, Term, Term) -> Term?") [environment, .case shortcut.named [], x, y] state (Comes world types s state (Perhaps (Given world counting shortcut a b))) := by
  have good := whole.counting _ known
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward whole_of_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) first fits_one
  rintro _ _ ⟨types1, objects1, rfl, since1, ⟨left, rfl⟩, held1⟩
  straight [↓(size_forced _).calls]
  onward whole_of_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact hy.seen since1.sees) second (since1.fits fits_other)
  rintro _ _ ⟨types2, objects2, rfl, since2, ⟨right, rfl⟩, held2⟩
  straight [↓(size_forced _).calls]
  have since := since1.then since2
  have h := since.stands
  have hx : Whole (s.seen objects2) a (.object left) := Whole.seen held1 since2.sees
  have hy : Whole (s.seen objects2) b (.object right) := held2
  have ha : Whole objects2 a (.object left) := hx.seen hide_sees
  have hb : Whole objects2 b (.object right) := hy.seen hide_sees
  obtain ⟨nought, zero, zero_kept⟩ := h.zero_kept
  have zero_kept := zero_kept state shares
  have tells := tells.seen since.sees
  clear held1 held2 since1 since2
  have finish : ∀ {n : Nat} {value : Value} {now : State} {types' : List Term}, now.globals = s.shared → Since world types2 s objects2 types' now.objects → Whole (s.seen now.objects) n value → (∀ result : Term, result.count = some n → shortcut.Gives counting world.signs a b result) →
      Calls exported (key% "count_literal (Magnitude) -> Term") [value] now (Right fun value after => ∃ types' objects', after = { now with objects := objects' } ∧ Since world types s state.objects types' objects' ∧ Perhaps (Given world counting shortcut a b) types' (s.seen objects') value) := by
    intro n value now types' same past held gives
    refine (count_literal_comes past.stands same held).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
    obtain ⟨types3, objects3, rfl, since3, literal⟩ := given
    exact ⟨types3, _, rfl, (since.then past).then since3, literal.given gives⟩
  have here : Since world types2 s objects2 types2 objects2 := .here h
  cases shortcut
  case add =>
    straight [Shortcut.named]
    onward sized_comes (state := State.mk _ _ _ _) (by exact h) (sum_makes _ (by exact ha) (by exact hb))
    rintro value _ ⟨types3, objects3, rfl, since3, held3⟩
    straight []
    ending finish (now := State.mk _ _ _ _) (by exact shares) (by exact since3) (by exact held3) fun _ is => .sum is
    rintro value _ ⟨types4, objects4, rfl, done⟩
    exact ⟨types4, _, rfl, done⟩
  case multiply =>
    straight [Shortcut.named]
    onward sized_comes (state := State.mk _ _ _ _) (by exact h) (product_makes _ (by exact ha) (by exact hb))
    rintro value _ ⟨types3, objects3, rfl, since3, held3⟩
    straight []
    ending finish (now := State.mk _ _ _ _) (by exact shares) (by exact since3) (by exact held3) fun _ is => .product is
    rintro value _ ⟨types4, objects4, rfl, done⟩
    exact ⟨types4, _, rfl, done⟩
  case subtract =>
    straight [Shortcut.named]
    onward sizes_compared (State.mk _ _ _ _) (by exact ha) (by exact hb)
    rintro _ _ ⟨rfl, rfl⟩
    straight [↓(at_most _ _).calls, (standing_least a b).1]
    refine ⟨fun low => ?_, fun high => ?_⟩
    · straight [↓zero_kept]
      ending finish (n := 0) (now := State.mk _ _ _ _) (by exact shares) (by exact here) (by exact zero) fun _ is => .difference (by rw [is]; congr 1; omega)
      rintro value _ ⟨types4, objects4, rfl, done⟩
      exact ⟨types4, _, rfl, done⟩
    · onward sized_comes (state := State.mk _ _ _ _) (by exact h) (difference_makes _ (by exact ha) (by exact hb) (by omega))
      rintro value _ ⟨types3, objects3, rfl, since3, held3⟩
      straight []
      ending finish (now := State.mk _ _ _ _) (by exact shares) (by exact since3) (by exact held3) fun _ is => .difference is
      rintro value _ ⟨types4, objects4, rfl, done⟩
      exact ⟨types4, _, rfl, done⟩
  case power =>
    obtain ⟨largest, power_kept, most⟩ := h.constants.power
    have kept_ : ∀ locals post, Calls exported (key% "POWER_LARGEST () -> Magnitude") [] (State.mk locals state.globals objects2 state.world) post ↔ post (.value largest) (State.mk locals state.globals objects2 state.world) := fun locals post => by
      refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
      straight [shares, power_kept]
    straight [Shortcut.named, ↓kept_]
    onward sizes_compared (State.mk _ _ _ _) (by exact hb) (by exact most.seen hide_sees)
    rintro _ _ ⟨rfl, rfl⟩
    straight [↓(above _ _).calls, (standing_least b _).2.2]
    refine ⟨fun high => ⟨types2, since, .inl rfl⟩, fun low => ?_⟩
    onward whole_is (State.mk _ _ _ _) (by exact hb)
    rintro _ _ ⟨more, rfl, rfl⟩
    straight []
    have past := h.beside more
    onward raised_comes (k := b) (state := State.mk _ _ _ _) (by exact past.stands) (by exact shares) (by exact hx.seen past.sees)
    rintro value _ ⟨types3, objects3, rfl, since3, held3⟩
    straight []
    ending finish (now := State.mk _ _ _ _) (by exact shares) (by exact past.then since3) (by exact held3) fun _ is => .power is
    rintro value _ ⟨types4, objects4, rfl, done⟩
    exact ⟨types4, _, rfl, done⟩
  case divide =>
    straight [Shortcut.named]
    onward size_empty (State.mk _ _ _ _) (by exact hide_sees) hy
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    refine ⟨fun none => ?_, fun some_ => ?_⟩
    · straight [↓zero_kept]
      ending finish (n := 0) (now := State.mk _ _ _ _) (by exact shares) (by exact here) (by exact zero) fun _ is => .quotient (by rw [is, none, Nat.div_zero])
      rintro value _ ⟨types4, objects4, rfl, done⟩
      exact ⟨types4, _, rfl, done⟩
    · onward divided_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact hy) (by omega)
      rintro value _ ⟨types3, objects3, rfl, since3, address, quotient, rest, rfl, record, held3, held4⟩
      straight [part_is (hide_sees record (by nofun)), List.lookup]
      ending finish (now := State.mk _ _ _ _) (by exact shares) (by exact since3) (by exact held3) fun _ is => .quotient is
      rintro value _ ⟨types4, objects4, rfl, done⟩
      exact ⟨types4, _, rfl, done⟩
  case remainder =>
    straight [Shortcut.named]
    onward size_empty (State.mk _ _ _ _) (by exact hide_sees) hy
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    refine ⟨fun none => ?_, fun some_ => ?_⟩
    · ending finish (n := a) (now := State.mk _ _ _ _) (by exact shares) (by exact here) (by exact hx) fun _ is => .rest (by rw [is, none, Nat.mod_zero])
      rintro value _ ⟨types4, objects4, rfl, done⟩
      exact ⟨types4, _, rfl, done⟩
    · onward divided_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact hy) (by omega)
      rintro value _ ⟨types3, objects3, rfl, since3, address, quotient, rest, rfl, record, held3, held4⟩
      straight [part_is (hide_sees record (by nofun)), List.lookup]
      ending finish (now := State.mk _ _ _ _) (by exact shares) (by exact since3) (by exact held4) fun _ is => .rest is
      rintro value _ ⟨types4, objects4, rfl, done⟩
      exact ⟨types4, _, rfl, done⟩
  all_goals
    obtain ⟨address, words, log, items, rfl, environment, -, -, -, ⟨literals, numbers, quotients, -, numbers_is, -, -, speaks, -, integers, integers_is, integers_there, splits, -⟩, -⟩ := tells
    have part := part_is (environment _ h.shows)
  case difference =>
    straight [Shortcut.named]
    onward sizes_compared (State.mk _ _ _ _) (by exact ha) (by exact hb)
    rintro _ _ ⟨rfl, rfl⟩
    have order := standing_least a b
    rcases Nat.lt_trichotomy a b with low | same | high
    · have is : standing a b = -1 := by unfold standing; split <;> omega
      straight [is, ↓first_number, part, integers_is]
      onward whole_numbers_forced (integers_there.imp And.left id) _
      rintro _ _ ⟨rfl, rfl, record, rfl⟩
      obtain ⟨_, _, _, _, _, _, natural, negative, there, -, signs, held3, held4⟩ := splits record rfl
      straight [↓(whole_numbers_in_place _).calls, part_is (hide_sees there (by nofun)), List.lookup]
      ending gap_comes (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact held4) (by exact hy) (by exact hx) low ((whole.signs _ _ signs).2.anywhere _)
      rintro value _ ⟨types4, objects4, rfl, since4, result, held, counts, fit⟩
      exact ⟨types4, _, rfl, since.then since4, .inr ⟨held.address, _, held, .below signs low counts, fit⟩⟩
    · have is : standing a b = 0 := order.2.1.mpr same
      straight [is, ↓first_number, part, integers_is]
      onward whole_numbers_forced (integers_there.imp And.left id) _
      rintro _ _ ⟨rfl, rfl, record, rfl⟩
      obtain ⟨_, _, _, _, _, _, natural, negative, there, -, signs, held3, held4⟩ := splits record rfl
      straight [↓(whole_numbers_in_place _).calls, part_is (hide_sees there (by nofun)), List.lookup]
      onward numeral_comes 0 (state := State.mk _ _ _ _) (by exact h)
      rintro zero_ _ ⟨types3, objects3, rfl, since3, zero_held⟩
      straight []
      ending Stands.makes (state := State.mk _ _ _ _) (by exact since3.stands) (apply_made _ (by exact held3.seen since3.sees) (by exact zero_held)) fun sees held => held.seen sees
      rintro value _ ⟨types4, objects4, rfl, since4, held⟩
      exact ⟨types4, _, rfl, since.then (since3.then since4), .inr ⟨held.address, _, held, .whole signs (by omega) (by simp [Term.count]; omega), (whole.signs _ _ signs).1.anywhere _, by simp [Fit]⟩⟩
    · have is : standing a b = 1 := by unfold standing; split <;> (try split) <;> omega
      straight [is, ↓first_number, part, integers_is]
      onward whole_numbers_forced (integers_there.imp And.left id) _
      rintro _ _ ⟨rfl, rfl, record, rfl⟩
      obtain ⟨_, _, _, _, _, _, natural, negative, there, -, signs, held3, held4⟩ := splits record rfl
      straight [↓(whole_numbers_in_place _).calls, part_is (hide_sees there (by nofun)), List.lookup]
      onward sized_comes (state := State.mk _ _ _ _) (by exact h) (difference_makes _ (by exact ha) (by exact hb) (by omega))
      rintro gap _ ⟨types3, objects3, rfl, since3, gap_held⟩
      straight []
      onward count_literal_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact shares) (by exact gap_held)
      rintro literal _ ⟨types4, objects4, rfl, since4, number, number_held, counts, fit⟩
      straight []
      ending Stands.makes (state := State.mk _ _ _ _) (by exact since4.stands) (apply_made _ (by exact held3.seen (since3.then since4).sees) (by exact number_held)) fun sees held => held.seen sees
      rintro value _ ⟨types5, objects5, rfl, since5, held⟩
      exact ⟨types5, _, rfl, since.then ((since3.then since4).then since5), .inr ⟨held.address, _, held, .whole signs (by omega) counts, (whole.signs _ _ signs).1.anywhere _, fit _ _⟩⟩
  all_goals
    straight [Shortcut.named, part, numbers_is]
    onward counts_forced (speaks.imp And.left fun ⟨_, _, address, _, _, _, _, is, _⟩ => ⟨address, is⟩) _
    rintro _ _ ⟨rfl, rfl, record, rfl⟩
    rcases speaks with ⟨is, -⟩ | ⟨counting', known', _, _, _, _, _, same, there, -, -, -, ⟨yes, yes_at, held_yes⟩, ⟨no, no_at, held_no⟩, -⟩
    · cases is
    cases same
    cases known.symm.trans known'
    straight [↓(counts_in_place _).calls]
    onward sizes_compared (State.mk _ _ _ _) (by exact ha) (by exact hb)
    rintro _ _ ⟨rfl, rfl⟩
    have truth_is : ∀ (holds : Bool) locals, Calls exported (key% "truth (Numbers, bool) -> Term") [.object record, .truth holds] (State.mk locals state.globals objects2 state.world) (Right fun value after => after = State.mk locals state.globals objects2 state.world ∧ value = if holds then yes else no) := fun holds locals => by
      refine Calls.plainly (function := _) (by known) (by rfl) ?_
      cases holds <;> straight [part_is (there _ h.shows), yes_at, no_at]
  · straight [↓(same_ints _ _).calls, (standing_least a b).2.1]
    ending truth_is _ _
    rintro _ _ ⟨rfl, rfl⟩
    by_cases same : a = b
    · simp only [same, decide_true, ite_true]
      exact ⟨types2, _, rfl, since, .inr ⟨held_yes.address, _, held_yes, .same rfl, (good _ (by simp)).anywhere _⟩⟩
    · simp only [same, decide_false]
      exact ⟨types2, _, rfl, since, .inr ⟨held_no.address, _, held_no, .unlike same, (good _ (by simp)).anywhere _⟩⟩
  · straight [↓(at_most _ _).calls, (standing_least a b).1]
    ending truth_is _ _
    rintro _ _ ⟨rfl, rfl⟩
    by_cases low : a ≤ b
    · simp only [low, decide_true, ite_true]
      exact ⟨types2, _, rfl, since, .inr ⟨held_yes.address, _, held_yes, .within low, (good _ (by simp)).anywhere _⟩⟩
    · simp only [low, decide_false]
      exact ⟨types2, _, rfl, since, .inr ⟨held_no.address, _, held_no, .above (by omega), (good _ (by simp)).anywhere _⟩⟩
rests_on shortcut_comes
end Language.Kernel
