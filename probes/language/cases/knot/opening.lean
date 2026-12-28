/- A literal opened to its case, zero or the successor of the literal one smaller, and what the major premise of a recursor computes to. -/
import endings
import literals
import computing
import iota
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

theorem numeral_comes (value : Int) {state : State} (h : Stands world types s state.objects) :
    Calls exported (key% "numeral (int) -> Term") [.int value] state (Comes world types s state fun _ => (Held · (.numeral value))) :=
  h.makes (numeral_made value _) fun sees held => held.seen sees
theorem large_any {limbs : List Int} {number list : Nat} {state : State} (h : Stands world types s state.objects) (record : (s.seen state.objects)[number]? = some (.record "Magnitude" [("limbs", .object list)])) (there : (s.seen state.objects)[list]? = some (.list (limbs.map .int))) :
    Calls exported (key% "large (Magnitude) -> Term") [.object number] state (Comes world types s state fun _ => (Held · (.large limbs))) := by
  have tag : Gives exported (key% "LARGE_HASH () -> int") [] (.int 22) := by word_does []
  have folded := fun locals => int_list_folded (state := State.mk locals state.globals state.objects state.world) (key := key% "mixed (int, int) -> int") (held := []) (fun done => (limbs.take done).foldl mixed 22) (by exact hide_sees there (by nofun)) (by
    intro done item is now _
    rw [(mixes _ _).calls]
    exact ⟨rfl, by rw [List.take_add_one, is, List.foldl_append]; rfl⟩)
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (hide_sees record (by nofun)), List.lookup, ↓tag.calls]
  onward folded _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  ending Stands.makes (state := State.mk _ _ _ _) (by exact h) (made (.large limbs) rfl rfl rfl ⟨number, list, rfl, by exact record, by exact there⟩) fun sees held => held.seen sees
  rintro value _ ⟨types1, objects1, rfl, since1, held⟩
  exact ⟨types1, _, rfl, since1, held⟩
theorem large_comes {parts : List Nat} {value : Value} {state : State} (h : Stands world types s state.objects) (sized : Sized (s.seen state.objects) parts value) :
    Calls exported (key% "large (Magnitude) -> Term") [value] state (Comes world types s state fun _ => (Held · (.large (parts.map Int.ofNat)))) := by
  obtain ⟨number, list, rfl, record, there, -⟩ := sized
  exact large_any h record (by simpa [Listed, digits, Function.comp_def] using there)
rests_on large_comes

/-- A literal of this count. -/
def LiteralOf (n : Nat) (_ : List Term) (objects : List Object) (value : Value) : Prop := ∃ literal, Held objects literal value ∧ literal.count = some n ∧ ∀ world types, Fit world types 0 literal
theorem count_literal_comes {n : Nat} {value : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (is : Whole (s.seen state.objects) n value) :
    Calls exported (key% "count_literal (Magnitude) -> Term") [value] state (Comes world types s state (LiteralOf n)) := by
  obtain ⟨largest, kept_there, most⟩ := h.constants.largest
  have kept_ : ∀ locals post, Calls exported (key% "LARGEST_MAGNITUDE () -> Magnitude") [] (State.mk locals state.globals state.objects state.world) post ↔ post (.value largest) (State.mk locals state.globals state.objects state.world) := fun locals post => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    straight [shares, kept_there]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓kept_]
  onward sizes_compared (State.mk _ _ _ _) (by exact is.seen hide_sees) (by exact most.seen hide_sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(at_most _ _).calls]
  refine ⟨fun low => ?_, fun high => ?_⟩
  · onward whole_is (State.mk _ _ _ _) (by exact is.seen hide_sees)
    rintro _ _ ⟨more, rfl, rfl⟩
    straight []
    have since := h.beside more
    ending numeral_comes n (state := State.mk _ _ _ _) (by exact since.stands)
    rintro value _ ⟨types1, objects1, rfl, since1, held⟩
    exact ⟨types1, _, rfl, since.then since1, _, held, by simp [Term.count], fun _ _ => by simp [Fit]⟩
  · obtain ⟨parts, sized, rfl, bounded, topped⟩ := is
    ending large_comes (state := State.mk _ _ _ _) (by exact h) (by exact sized)
    rintro value _ ⟨types1, objects1, rfl, since1, held⟩
    have some_worth : 0 < worth parts := by
      unfold standing at high
      split at high
      · omega
      · split at high <;> omega
    exact ⟨types1, _, rfl, since1, _, held, by simp [Term.count, Function.comp_def], fun _ _ => ⟨parts, rfl, bounded, topped, some_worth⟩⟩
rests_on count_literal_comes

/-- What is said of counts in the environment. -/
def Numbers (world : World) (counting : Counting) (objects : List Object) (value : Value) : Prop := ∃ address number zero successor truth yes no equality shortcuts, value = .object address ∧
  objects[address]? = some (.record "Numbers" [("number", number), ("zero", zero), ("successor", successor), ("truth", truth), ("yes_case", yes), ("no_case", no), ("equality", equality), ("shortcuts", shortcuts)]) ∧
  Held objects counting.number number ∧ Held objects counting.zero zero ∧ Held objects counting.successor successor ∧ Held objects counting.yes yes ∧ Held objects counting.no no ∧ Bounds world objects shortcuts
theorem Numbers.seen {counting : Counting} {objects others : List Object} {value : Value} (h : Numbers world counting objects value) (sees : Sees objects others) : Numbers world counting others value := by
  obtain ⟨address, number, zero, successor, truth, yes, no, equality, shortcuts, is, there, a, b, c, d, e, f⟩ := h
  exact ⟨address, number, zero, successor, truth, yes, no, equality, shortcuts, is, sees there (by nofun), a.seen sees, b.seen sees, c.seen sees, d.seen sees, e.seen sees, f.seen sees⟩
theorem successor_bare {counting : Counting} {smaller : Term} {n : Nat} (whole : world.Whole) (known : world.counting = some counting) (is : smaller.count = some n) : (Term.apply counting.successor smaller).frees = [] := by
  simp [Term.frees, (whole.counting _ known counting.successor (by simp)).names_none, Term.count_bare is]
theorem Shortcut.Gives.names_none {counting : Counting} {shortcut : Shortcut} {a b : Nat} {result : Term} (whole : world.Whole) (known : world.counting = some counting) (gives : shortcut.Gives counting a b result) : result.frees = [] := by
  have bare {term : Term} (among : term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no, counting.natural, counting.negative]) : term.frees = [] := (whole.counting _ known _ among).names_none
  cases gives with
  | whole _ is => simp [Term.frees, bare (term := counting.natural) (by simp), Term.count_bare is]
  | below _ is => simp [Term.frees, bare (term := counting.negative) (by simp), Term.count_bare is]
  | same | within => exact bare (by simp)
  | unlike | above => exact bare (by simp)
  | _ => exact Term.count_bare (by assumption)
theorem next_comes {counting : Counting} {n : Nat} {numbers x : Value} {literal smaller : Term} {state : State} (h : Stands world types s state.objects) (known : world.counting = some counting) (whole : world.Whole) (says : Numbers world counting (s.seen state.objects) numbers)
    (is : literal.count = some (n + 1)) (fewer : smaller.count = some n) (fits : Fit world types 0 smaller) (hx : Held (s.seen state.objects) smaller x) :
    Calls exported (key% "next (Numbers, Term) -> Term") [numbers, x] state (Comes world types s state (Result world literal)) := by
  obtain ⟨address, _, _, successor, _, _, _, _, _, rfl, record, -, -, held, -⟩ := says
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [part_is (hide_sees record (by nofun)), List.lookup]
  ending Stands.makes (state := State.mk _ _ _ _) (by exact h) (apply_made _ (by exact held) (by exact hx)) fun sees held => held.seen sees
  rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
  exact ⟨types1, _, rfl, since1, _, held1, .next known is fewer, since1.fits (⟨(whole.counting _ known _ (by simp)).anywhere _, fits⟩ : Fit world types 0 (.apply counting.successor smaller)), .bare (successor_bare whole known fewer)⟩
rests_on next_comes

/-- New objects beside those a check may read are beside all. -/
theorem Stands.seen_more {objects : List Object} (h : Stands world types s objects) (more : List Object) : Sees (s.seen objects ++ more) (s.seen (objects ++ more)) := fun {address object} there shown => by
  have long : (s.seen objects).length = objects.length := by simp [Site.seen, hide]
  rcases Nat.lt_or_ge address objects.length with low | high
  · rw [List.getElem?_append_left (by omega)] at there
    exact (h.beside more).sees there shown
  · rw [List.getElem?_append_right (by omega), long] at there
    have out : s.own address = false := by
      cases is : s.own address
      · rfl
      · exact absurd (h.checking.inside _ (s.own_is.mp is)) (by omega)
    simp [Site.seen, hide, out, List.getElem?_append_right high, there]
/-- A literal opened to its case. -/
theorem opened_comes {counting : Counting} {numbers x : Value} {term : Term} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (known : world.counting = some counting) (whole : world.Whole)
    (says : Numbers world counting (s.seen state.objects) numbers) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls exported (key% "opened (Numbers, Term) -> Term") [numbers, x] state (Comes world types s state (Result world term)) := by
  have none : Since world types s state.objects types state.objects := .here h
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases term
  case numeral value =>
    obtain rfl := shaped
    straight [reads, ↓(same_ints _ _).calls]
    refine ⟨fun zero => ?_, fun more => ?_⟩
    · obtain ⟨address, _, zero_, _, _, _, _, _, _, rfl, record, -, held, -⟩ := says
      straight [part_is (hide_sees record (by nofun)), List.lookup]
      exact ⟨types, none, _, held, .none known (by simp [Term.count, zero]), (whole.counting _ known _ (by simp)).anywhere _, .bare (whole.counting _ known _ (by simp)).names_none⟩
    · have low : 0 ≤ value := fits
      straight [↓(subtracted _ _).calls]
      have fewer_is : (Term.numeral (value - 1)).count = some (value - 1).toNat := by unfold Term.count; exact ite_eq_left (by omega)
      onward numeral_comes (value - 1) (state := State.mk _ _ _ _) (by exact h)
      rintro fewer _ ⟨types1, objects1, rfl, since1, held1⟩
      straight []
      ending next_comes (n := (value - 1).toNat) (literal := .numeral value) (state := State.mk _ _ _ _) (by exact since1.stands) known whole (says.seen since1.sees) (by simp [Term.count, low]; omega) fewer_is (by simp [Fit]; omega) (by exact held1)
      rintro value _ ⟨types2, objects2, rfl, since2, held2⟩
      exact ⟨types2, _, rfl, since1.then since2, held2⟩
  case large limbs =>
    obtain ⟨parts, rfl, bounded, topped, some_worth⟩ := id fits
    obtain ⟨number, list, rfl, record, there⟩ := shaped
    obtain ⟨one, kept_there, single⟩ := h.constants.one
    have kept_ : ∀ locals post, Calls exported (key% "ONE () -> Magnitude") [] (State.mk locals state.globals state.objects state.world) post ↔ post (.value one) (State.mk locals state.globals state.objects state.world) := fun locals post => by
      refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
      straight [shares, kept_there]
    have large : Whole (s.seen state.objects) (worth parts) (.object number) := ⟨parts, ⟨number, list, rfl, record, by simpa [digits, Listed, Function.comp_def] using there, trivial⟩, rfl, bounded, topped⟩
    straight [reads, ↓kept_]
    onward difference_makes (x := worth parts) (y := 1) (State.mk _ _ _ _) (by exact large.seen hide_sees) (by exact single.seen hide_sees) (by omega)
    rintro less _ ⟨more, rfl, is⟩
    straight []
    have since := h.beside more
    have is := (is (s.seen state.objects) (by simp [Site.seen, hide])).seen (h.seen_more more)
    onward count_literal_comes (state := State.mk _ _ _ _) (by exact since.stands) (by exact shares) (by exact is)
    rintro fewer _ ⟨types1, objects1, rfl, since1, literal, held1, counts, fit⟩
    straight []
    ending next_comes (n := worth parts - 1) (literal := .large (parts.map Int.ofNat)) (state := State.mk _ _ _ _) (by exact since1.stands) known whole (says.seen (since.then since1).sees) (by simp [Term.count, Function.comp_def]; omega) counts (fit _ _) (by exact held1)
    rintro value _ ⟨types2, objects2, rfl, since2, held2⟩
    exact ⟨types2, _, rfl, (since.then since1).then since2, held2⟩
  all_goals
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
    exact ⟨types, none, _, hx, .here fits⟩
rests_on opened_comes

optional_words numbers "Numbers"
theorem as_case_comes {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (whole : world.Whole) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls exported (key% "as_case (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Result world term)) := by
  have none : Since world types s state.objects types state.objects := .here h
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, -, numbers_is, -, -, speaks, -⟩, -⟩ := h.tells
  have part := part_is (hide_sees environment (by nofun))
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  rcases speaks with rfl | ⟨record, number, zero, successor, truth, yes, no, equality, shortcuts, counting, rfl, there, known, -, says⟩
  · straight [fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓numbers_absent.calls]
    exact ⟨types, none, _, hx, .here fits⟩
  straight [fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓(numbers_there _).calls]
  ending opened_comes (state := State.mk _ _ _ _) (by exact h) (by exact shares) known whole ⟨record, number, zero, successor, truth, yes, no, equality, shortcuts, rfl, by exact there, says⟩ (by exact hx) fits
  rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
  exact ⟨types1, _, rfl, since1, held1⟩
rests_on as_case_comes

theorem case_computed (depth : Nat) (whole : world.Whole) (less : ∀ less, less < depth → Kernel world less) : CaseComputed world depth := by
  intro types s state term x h shares hx fits
  refine Calls.right (function := function% "case_computed (Checker, Term) -> Term") (by known) (by known) (by rfl) fun depth deep => ?_
  straight []
  onward deeper_comes depth (state := State.mk _ _ _ _) (gives := Result world term) (by exact h) (fun sees is => let ⟨result, held, computes⟩ := is; ⟨result, held.seen sees, computes⟩) (by
    intro less_ under now same since
    refine Calls.right (function := _) (by known) (by rfl) (by rfl) fun inner is => ?_
    straight []
    ending (less inner (by omega)).computed (state := State.mk _ _ _ _) (by exact since.stands) (by exact same.trans shares) (by exact hx.seen since.sees) (since.fits fits)
    rintro value _ ⟨types2, objects2, rfl, since2, held⟩
    exact ⟨types2, _, rfl, since2, held⟩)
  rintro value _ ⟨types1, objects1, rfl, since1, result, held1, computes⟩
  straight []
  ending as_case_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) whole (by exact held1) computes.2
  rintro value _ ⟨types2, objects2, rfl, since2, last, held2, computes2⟩
  exact ⟨types2, _, rfl, since1.then since2, last, held2, (computes.since since2).then computes2⟩
rests_on case_computed
end Language.Kernel
