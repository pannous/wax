/- The count a term computes to, and a shortcut fired on the counts its arguments compute to. -/
import shortcuts
import casing
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

/-- How many terms a list holds. -/
theorem list_count {objects : List Object} {terms : List Term} {list : Value} (h : AllHeld objects terms list) (state : State) (sees : Sees objects state.objects) :
    Calls exported (key% "# (list<Term>) -> int") [list] state (Right fun value after => after = state ∧ value = .int terms.length) := by
  obtain ⟨address, items, rfl, there, long, -⟩ := h
  exact (term_list_count state (sees there (by nofun)) _).mpr ⟨rfl, by rw [long]⟩
/-- A literal the term computes to. -/
def Counted (world : World) (term : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ literal n, Held objects literal value ∧ literal.count = some n ∧ Computes world types term literal
/-- A constant that takes no levels, where a term's head has its id. -/
theorem bare_leads {id : Int} {declared : Declared} {term : Term} (known : world.declared id = some declared) (none : declared.levels = []) (leads : term.is id) (fits : Fit world types 0 term) : term = .constant id [] := by
  obtain ⟨levels, rfl, -⟩ := leads
  have long := fits declared known
  rw [none] at long
  rw [List.length_eq_zero_iff.mp long]
theorem is_count_is {term : Term} {x : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (hx : Held seen term x) (fits : Fit world types 0 term) :
    Calls exported (key% "is_count (Term) -> bool") [x] state (Right fun value after => after = state ∧ ∃ yes, value = .truth yes ∧ (yes = true → ∃ n, term.count = some n)) := by
  obtain ⟨shape, shaped, reads⟩ := hx.sight sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  cases term
  case numeral value =>
    obtain rfl := shaped
    have low : 0 ≤ value := fits
    straight [reads]
    exact ⟨value.toNat, by simp [Term.count, low]⟩
  case large limbs =>
    obtain ⟨number, list, rfl, record, there⟩ := shaped
    straight [reads]
    exact ⟨_, rfl⟩
  all_goals
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
rests_on is_count_is
theorem number_computed_comes (whole : world.Whole) {counting : Counting} (known : world.counting = some counting) (depth : Nat) (less : Below world depth) :
    ∀ {types : List Term} {s : Site} {state : State} {term : Term} {numbers x : Value}, Stands world types s state.objects → state.globals = s.shared → Numbers world counting s.outside (s.seen state.objects) numbers → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "number_computed (Checker, Numbers, Term) -> Term?") [.object s.checker, numbers, x] state (Comes world types s state (Perhaps (Counted world term))) := by
  induction depth using Nat.strongRecOn with
  | _ depth again =>
  intro types s state term numbers x h shares says hx fits
  refine Calls.right (function := function% "number_computed (Checker, Numbers, Term) -> Term?") (by known) (by known) (by rfl) fun depth deep => ?_
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  straight [reads]
  refine ⟨fun _ => ⟨types, .here h, .inl rfl⟩, fun _ => ?_⟩
  onward deeper_comes depth (state := State.mk _ _ _ _) (gives := Result world term) (by exact h) (fun sees is => let ⟨result, held, computes⟩ := is; ⟨result, held.seen sees, computes⟩) (by
    intro less_ under now same since
    refine Calls.right (function := _) (by known) (by known) (by rfl) fun inner is => ?_
    straight []
    ending (less inner (by omega)).computed (state := State.mk _ _ _ _) (by exact since.stands) (by exact same.trans shares) (by exact hx.seen since.sees) (since.fits fits)
    rintro value _ ⟨types2, objects2, rfl, since2, held⟩
    exact ⟨types2, _, rfl, since2, held⟩)
  rintro u _ ⟨types1, objects1, rfl, since1, result, held1, computes1⟩
  straight []
  onward arguments_comes (state := State.mk _ _ _ _) (by exact since1.stands) (by exact held1)
  rintro given _ ⟨types2, objects2, rfl, since2, all⟩
  have since := since1.then since2
  have hu := held1.seen since2.sees
  have computes := computes1.since since2
  straight []
  onward head_is result u (State.mk _ _ _ _) (by exact hide_sees) hu
  rintro lead _ ⟨rfl, hl⟩
  have parts := result.heads computes.2
  have apart := result.taken_apart
  have says := says.outside since
  have counted : (∃ n, result.count = some n) → Perhaps (Counted world term) types2 (s.seen objects2) u := fun ⟨n, counts⟩ => .inr ⟨hu.address, result, n, hu, counts, computes⟩
  have count_is := fun locals => is_count_is (world := world) (types := types2) (State.mk locals state.globals objects2 state.world) (by exact hide_sees) hu computes.2
  generalize leads : result.head = leading at hl parts apart
  obtain ⟨shape, shaped, reads_head⟩ := hl.sight hide_sees
  straight []
  cases leading with
  | constant id levels =>
    obtain ⟨zero_id, zero_known, zero_is, zero_some, zero_declared, zero_bare⟩ := whole.bare _ known counting.zero (by simp)
    obtain ⟨next_id, next_known, next_is, next_some, next_declared, next_bare⟩ := whole.bare _ known counting.successor (by simp)
    obtain ⟨address, _, _, _, _, rfl, record, -, ⟨zero_, zero_at, held_zero⟩, ⟨successor, next_at, held_next⟩, -⟩ := _root_.id says
    have part := part_is (record _ since.stands.shows)
    have named_zero : Named (s.seen objects2) zero_id zero_ := Named.is.mpr ⟨[], zero_is ▸ held_zero⟩
    have named_next : Named (s.seen objects2) next_id successor := Named.is.mpr ⟨[], next_is ▸ held_next⟩
    obtain ⟨name, list, rfl, listed⟩ := shaped
    straight [reads_head, part, zero_at]
    onward is_constant_of (State.mk _ _ _ _) (by exact hide_sees) hl named_zero
    rintro _ _ ⟨rfl, rfl⟩
    by_cases filled : (Term.constant id levels).is zero_id ∧ result.arguments = []
    · obtain ⟨is, none⟩ := filled
      straight [is]
      onward list_empty all (State.mk _ _ _ _) (by exact hide_sees)
      rintro _ _ ⟨rfl, rfl⟩
      straight [none]
      ending numeral_comes 0 (state := State.mk _ _ _ _) (by exact since.stands)
      rintro value _ ⟨types3, objects3, rfl, since3, held3⟩
      have same : result = counting.zero := by rw [← apart, none, zero_is]; exact bare_leads zero_declared zero_bare is parts.1
      refine ⟨types3, _, rfl, since.then since3, .inr ⟨held3.address, _, 0, held3, by simp [Term.count], ?_⟩⟩
      exact (computes.since since3).then ⟨by rw [same]; exact .first known (by simp [Term.count]), by simp [Fit], .bare rfl, fun idle => by rw [same, zero_is] at idle; exact (idle : False).elim⟩
    by_cases is : (Term.constant id levels).is zero_id
    case' pos =>
      straight [is]
      onward list_empty all (State.mk _ _ _ _) (by exact hide_sees)
      rintro _ _ ⟨rfl, rfl⟩
      have some_ : result.arguments.isEmpty = false := by cases args : result.arguments with | nil => exact absurd ⟨is, args⟩ filled | cons => rfl
      straight [some_]
    case' neg => straight [is]
    all_goals
      straight [part, next_at]
      onward is_constant_of (State.mk _ _ _ _) (by exact hide_sees) hl named_next
      rintro _ _ ⟨rfl, rfl⟩
      by_cases next : (Term.constant id levels).is next_id
      case neg => straight [next]; exact ⟨types2, since, .inl rfl⟩
      straight [next]
      onward list_count all (State.mk _ _ _ _) (by exact hide_sees)
      rintro _ _ ⟨rfl, rfl⟩
      straight [↓(same_ints _ _).calls]
      refine ⟨fun alone => ?_, fun _ => ⟨types2, since, .inl rfl⟩⟩
      onward all.item 1 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
      rintro argument _ ⟨rfl, one, one_at, held_one⟩
      have only : result.arguments = [one] := by
        obtain ⟨other, is⟩ := List.length_eq_one_iff.mp (by omega : result.arguments.length = 1)
        rw [is] at one_at ⊢; simp at one_at; rw [one_at]
      have same : result = .apply counting.successor one := by rw [← apart, only, next_is, bare_leads next_declared next_bare next parts.1]; rfl
      straight []
      onward again depth (by omega) (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since.stands) (by exact shares) (by exact says) (by exact held_one) (parts.2 one (by simp [only]))
      rintro found _ ⟨types3, objects3, rfl, since3, rfl | ⟨⟨address, rfl⟩, literal, n, held3, counts3, computes3⟩⟩
      · straight [↓term_absent.calls]
        exact ⟨types3, since.then since3, .inl rfl⟩
      obtain ⟨steps, budget, depth_, fields⟩ := since3.stands.reads
      straight [↓(term_there _).calls, fields, Site.fields, List.lookup]
      onward numeral_comes 1 (state := State.mk _ _ _ _) (by exact since3.stands)
      rintro unit _ ⟨types4, objects4, rfl, since4, held4⟩
      straight []
      ending shortcut_comes (shortcut := .add) (b := 1) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) known whole since4.stands.tells (by exact held3.seen since4.sees) (by exact held4) counts3 (by simp [Term.count]) (since4.fits computes3.2) (by simp [Fit])
      rintro value _ ⟨types5, objects5, rfl, since5, given5⟩
      have past := since3.then (since4.then since5)
      refine ⟨types5, _, rfl, since.then past, given5.imp _root_.id fun ⟨there, sum, held5, gives, fit⟩ => ⟨there, sum, n + 1, held5, ?_⟩⟩
      cases gives with
      | sum counts5 =>
        refine ⟨counts5, (computes.since past).then ⟨?_, fit, .bare (Term.count_bare counts5), fun idle => by rw [same] at idle; exact (idle : False).elim⟩⟩
        rw [same]
        exact .past (fun _ at_ => by rw [successor_bare whole known counts3] at at_; cases at_) (.apply (.here _) (computes3.since (since4.then since5)).1) (.successor known counts5 counts3)
  | _ =>
    simp only [Shaped] at shaped
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads_head]
    onward count_is _
    rintro _ _ ⟨rfl, yes, rfl, means⟩
    cases yes
    · straight []; exact ⟨types2, since, .inl rfl⟩
    · straight []; exact ⟨types2, since, counted (means rfl)⟩
rests_on number_computed_comes

/-! ### The shortcut a function is bound to -/

list_words bound_list "BoundFunction"
list_sought bound_list "BoundFunction"
theorem bound_found {items : List Value} {list : Nat} {key : String} {held : List (String × Value)} (fits : Nat → Prop) (state : State) (there : state.objects[list]? = some (.list items))
    (asks : ∀ (done : Nat) item (locals : List (String × Value)), items[done]? = some item → Calls exported key [item] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ ∃ yes, value = .truth yes ∧ (yes = true ↔ fits done)) held) :
    Calls exported (key% "find (list<BoundFunction>, (BoundFunction) -> bool) -> BoundFunction?") [.object list, .function key held] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ place : Nat, items[place]? = some value ∧ fits place)) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward bound_list_sought fits (State.mk _ _ _ _) (by exact there) (by exact asks)
  rintro _ _ ⟨rfl, ⟨rfl, none⟩ | ⟨place, rfl, inside, is, -⟩⟩
  · straight [↓(same_ints _ _).calls]
  · straight [↓(same_ints _ _).calls]
    refine fun _ => ?_
    ending bound_list_item (place + 1) (State.mk _ _ _ _) (by exact there)
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((place : Int) + 1 - 1).toNat = place by omega] at item_at
    exact ⟨rfl, .inr ⟨place, item_at, is⟩⟩
rests_on bound_found
theorem bound_of_is {numbers x list : Value} {term : Term} {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (reads : ∀ locals, (State.mk locals state.globals state.objects state.world).part "shortcuts" numbers = some list) (says : Bounds world roll seen list) (hx : Held seen term x) :
    Calls exported (key% "bound_of (Numbers, Term) -> BoundFunction?") [numbers, x] state (Right fun value after => after = state ∧ (value = .nothing ∨ ∃ bound function statements id, ∃ shortcut : Shortcut, value = .object bound ∧
      seen[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case shortcut.named []), ("statements", statements)]) ∧ term.head.is id ∧ world.shortcut id shortcut)) := by
  obtain ⟨address, items, rfl, there, each⟩ := says
  have sees : Sees seen state.objects := shows.sees
  have here := there _ shows
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]
  ending bound_found (fun place => ∃ bound function statements id, ∃ shortcut : Shortcut, items[place]? = some (.object bound) ∧ Named seen id function ∧
      seen[bound]? = some (.record "BoundFunction" [("function", function), ("kind", .case shortcut.named []), ("statements", statements)]) ∧ term.head.is id ∧ world.shortcut id shortcut) (State.mk _ _ _ _) (by exact here) (by
    intro done item locals item_at
    obtain ⟨bound, function, statements, id, shortcut, rfl, record, named, some_id, kept_, -⟩ := each item (List.mem_of_getElem? item_at)
    obtain ⟨levels, held⟩ := Named.is.mp named
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (sees record (by nofun)), List.lookup]
    onward constant_id_of (State.mk _ _ _ _) (by exact sees) held
    rintro _ _ ⟨rfl, rfl⟩
    straight []
    onward head_is term x (State.mk _ _ _ _) (by exact sees) hx
    rintro lead _ ⟨rfl, hl⟩
    straight []
    onward constant_id_of (State.mk _ _ _ _) (by exact sees) hl
    rintro _ _ ⟨rfl, rfl⟩
    straight [↓(same_ints _ _).calls]
    constructor
    · intro same
      have same : id = term.head.id := same
      exact ⟨bound, item_at, function, statements, id, named, shortcut, record, Term.is_id.mp ⟨by omega, same.symm⟩, kept_⟩
    · rintro ⟨bound', at', function', statements', id', named', shortcut', record', leads, kept'⟩
      cases item_at.symm.trans at'
      obtain rfl : function = function' := congrArg (fun found => match found with | some (.record _ ((_, value) :: _)) => value | _ => .nothing) (record.symm.trans record')
      obtain ⟨some', same⟩ := Term.is_id.mpr leads
      have : id' = id := by
        obtain ⟨a, _, _, _, _, is, one, _⟩ := _root_.id named
        obtain ⟨b, _, _, _, _, is', two, _⟩ := _root_.id named'
        cases is.symm.trans is'
        have alike := one.symm.trans two
        simp only [Option.some.injEq, Object.record.injEq, List.cons.injEq, Prod.mk.injEq, Value.case.injEq, Value.int.injEq] at alike
        simp [alike]
      show id = term.head.id
      omega)
  rintro value _ ⟨rfl, rfl | ⟨place, item_at, bound, function, statements, id, shortcut, at', -, rest⟩⟩
  · exact ⟨rfl, .inl rfl⟩
  · cases item_at.symm.trans at'
    exact ⟨rfl, .inr ⟨bound, function, statements, id, shortcut, rfl, rest⟩⟩
rests_on bound_of_is

/-! ### A shortcut fired -/

optional_words bound "BoundFunction"
theorem shortcut_fired_is (whole : world.Whole) (depth : Nat) (less : Below world depth) : Step (key% "shortcut_fired (Checker, Term) -> Term?") world depth := by
  intro types s state term x h shares hx fits
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, -, numbers_is, -, -, speaks, -⟩, -⟩ := h.tells
  have part := part_is (environment _ h.shows)
  have counted := @number_computed_comes world whole
  refine Calls.right (function := function% "shortcut_fired (Checker, Term) -> Term?") (by known) (by known) (by rfl) fun depth deep => ?_
  rcases speaks with ⟨rfl, -⟩ | ⟨counting, known, says⟩
  · straight [fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓numbers_absent.calls]
    exact ⟨types, .here h, .inl rfl⟩
  obtain ⟨record, _, shortcuts, _, _, rfl, there, -, -, -, -, -, shortcuts_at, bounds, -⟩ := _root_.id says
  straight [fields, Site.fields, List.lookup, environment_is, part, numbers_is, ↓(numbers_there _).calls]
  onward bound_of_is (State.mk _ _ _ _) (by exact h.shows) (list := shortcuts) (fun locals => by straight [part_is (there _ h.shows), shortcuts_at]) bounds hx
  rintro _ _ ⟨rfl, rfl | ⟨bound, function, statements, id, shortcut, rfl, record_is, leads, kept_⟩⟩
  · straight [↓bound_absent.calls]
    exact ⟨types, .here h, .inl rfl⟩
  straight [↓(bound_there _).calls, part_is (hide_sees record_is (by nofun)), List.lookup]
  onward arguments_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx)
  rintro given _ ⟨types1, objects1, rfl, since1, all⟩
  have parts := term.heads (since1.fits fits)
  straight []
  onward list_count all (State.mk _ _ _ _) (by exact hide_sees)
  rintro _ _ ⟨rfl, rfl⟩
  straight [↓(unlike_ints _ _).calls]
  refine ⟨fun _ => ⟨types1, since1, .inl rfl⟩, fun two => ?_⟩
  onward all.item 1 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro x1 _ ⟨rfl, one, one_at, held_one⟩
  straight []
  onward counted known depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact says.outside since1) (by exact held_one) (parts.2 one (List.mem_of_getElem? one_at))
  rintro a _ ⟨types2, objects2, rfl, since2, rfl | ⟨⟨a, rfl⟩, first, n, held2, counts2, computes2⟩⟩
  · straight [↓term_absent.calls]
    exact ⟨types2, since1.then since2, .inl rfl⟩
  straight [↓(term_there _).calls]
  onward (all.seen since2.sees).item 2 (by omega) (State.mk _ _ _ _) (by exact hide_sees)
  rintro x2 _ ⟨rfl, other, other_at, held_other⟩
  straight []
  onward counted known depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact since2.stands) (by exact shares) (by exact says.outside (since1.then since2)) (by exact held_other) (since2.fits (parts.2 other (List.mem_of_getElem? other_at)))
  rintro b _ ⟨types3, objects3, rfl, since3, rfl | ⟨⟨b, rfl⟩, second, m, held3, counts3, computes3⟩⟩
  · straight [↓term_absent.calls]
    exact ⟨types3, (since1.then since2).then since3, .inl rfl⟩
  straight [↓(term_there _).calls]
  onward stepped_comes depth (state := State.mk _ _ _ _) (by exact since3.stands)
  rintro _ _ ⟨types4, objects4, rfl, since4, -⟩
  obtain ⟨steps, budget, depth_, fields⟩ := since4.stands.reads
  straight [fields, Site.fields, List.lookup]
  have past2 := since3.then since4
  ending shortcut_comes (shortcut := shortcut) (state := State.mk _ _ _ _) (by exact since4.stands) (by exact shares) known whole since4.stands.tells (by exact held2.seen past2.sees) (by exact held3.seen since4.sees) counts2 counts3 (past2.fits computes2.2) (since4.fits computes3.2)
  rintro value _ ⟨types5, objects5, rfl, since5, given5⟩
  have past := past2.then since5
  refine ⟨types5, _, rfl, (since1.then since2).then past, given5.imp _root_.id fun ⟨there, result, held5, gives, fit⟩ => ⟨there, result, held5, ?_, fit, .bare (gives.names_none whole known), fun idle => by
    obtain ⟨_, constant, -⟩ := leads
    rw [← term.taken_apart, constant] at idle
    exact (idle.of_applied : False).elim⟩⟩
  obtain ⟨levels, constant, -⟩ := leads
  have arguments_are : term.arguments = [one, other] := by
    match args : term.arguments with
    | [a, b] => rw [args] at one_at other_at; simp at one_at other_at; rw [one_at, other_at]
    | [] | [_] | _ :: _ :: _ :: _ => rw [args] at two; simp at two <;> omega
  rw [← term.taken_apart, constant, arguments_are]
  exact .past (fun _ at_ => by simp [Term.frees, Term.count_bare counts2, Term.count_bare counts3] at at_) (.apply (.apply (.here _) (computes2.since past).1) (computes3.since (since4.then since5)).1) (.shortcut kept_ known counts2 counts3 gives)
rests_on shortcut_fired_is
end Language.Kernel
