/- What a major premise that is no case stands for: the case of its type, where that type has just one and a value of it is no more than that case. -/
import endings
import projecting
import zero
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
variable {world : World} {types : List Term} {s : Site}

/-! ### Terms made of ints -/

theorem hidden_at {places : Nat → Bool} {objects : List Object} {address : Nat} {object : Object} (h : (hide places objects)[address]? = some object) (shown : object ≠ .hidden) : places address = false ∧ objects[address]? = some object := by
  cases is : places address <;> simp [hide, is] at h
  · exact ⟨rfl, h⟩
  · exact absurd h.2.symm shown
theorem shown_at {places : Nat → Bool} {objects : List Object} {address : Nat} {object : Object} (there : objects[address]? = some object) (open_ : places address = false) : (hide places objects)[address]? = some object := by simp [hide, open_, there]
/-- A list of terms, each made of an int of another list. -/
theorem terms_from_ints {own : Nat → Bool} {items : List Value} {terms : List Term} {list : Nat} {state : State} {key : String} {held : List (String × Value)} (inside : ∀ address, own address = true → address < state.objects.length) (long : terms.length = items.length)
    (there : state.objects[list]? = some (.list items))
    (each : ∀ (place : Nat) item term, items[place]? = some item → terms[place]? = some term → ∀ now : State, Sees (hide own state.objects) now.objects → Calls exported key [item] now (New now (Held · term)) held) :
    Calls exported (key% "map (list<int>, (int) -> Term) -> list<Term>") [.object list, .function key held] state (Right fun value after => ∃ more, after = { state with objects := state.objects ++ more } ∧ AllHeld (hide own after.objects) terms value) := by
  have walks (value : Value) : Gives exported (key% "walked (list<int>) -> list<int>") [value] value := by word_does []
  let places : Nat → Bool := fun address => own address || address == state.objects.length
  have own_out : own state.objects.length = false := by
    cases is : own state.objects.length
    · rfl
    · exact absurd (inside _ is) (Nat.lt_irrefl _)
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(walks _).calls]
  refine (int_list_count _ (by exact kept _ there) _).mpr ?_
  refine ⟨_, rfl, Meets.each (fun done now => now.read (making% "held·") = some (.object list) ∧ now.read (making% "f") = some (.function key held) ∧ now.read (making% "out") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    ∃ results more, now.objects = state.objects ++ .list results :: more ∧ Holding (hide places now.objects) (terms.take done) results) items.length rfl ?_ ⟨by reads, by reads, by reads, rfl, rfl, [], [], by simp [State.counting, write_objects], by simp [Holding]⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, f_is, out_is, rfl, rfl, results, more, rfl, all⟩
    generalize ends : Post.onValue _ _ = post
    turning [held_is, f_is, out_is]
    subst ends
    onward int_list_item _ _ (by exact kept _ there)
    rintro item _ ⟨rfl, -, is⟩
    have is := is (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega] at is
    obtain ⟨term, term_at⟩ : ∃ term, terms[done]? = some term := ⟨_, List.getElem?_eq_getElem (long ▸ (List.getElem?_eq_some_iff.mp is).1)⟩
    turning [held_is, f_is, out_is]
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    refine Calls.new (Calls.among (places := places) (each done item term is term_at (State.hiding places (State.mk _ _ _ _)) fun {address object} at_ shown => ?_) (fun sees held => held.seen sees) fun address hidden => ?_) fun value new made => ?_
    · obtain ⟨open_, at_⟩ := hidden_at at_ shown
      have low := (List.getElem?_eq_some_iff.mp at_).1
      exact shown_at (by simp only [write_objects]; rw [List.getElem?_append_left low]; exact at_) (by simp [places, open_]; omega)
    · simp only [places, Bool.or_eq_true, beq_iff_eq] at hidden
      have := fun is => inside address is
      simp only [write_objects, List.length_append, List.length_cons]
      rcases hidden with is | is
      · have := this is; omega
      · omega
    turning [held_is, f_is, out_is]
    have here : (state.objects ++ .list results :: more ++ new)[state.objects.length]? = some (.list results) := by simp
    onward term_list_add _ _ (by exact here)
    rintro _ _ rfl
    turning [read_made, write_made, State.listed]
    refine ⟨⟨held_is, f_is, out_is, results ++ [value], ⟨more ++ new, by simp⟩, ?_⟩, rfl⟩
    have still {others : List Object} (sees : ∀ {address object}, address ≠ state.objects.length → others[address]? = some object → (state.objects ++ .list (results ++ [value]) :: (more ++ new))[address]? = some object) : Sees (hide places others) (hide places (state.objects ++ .list (results ++ [value]) :: (more ++ new))) := fun at_ shown => by
      obtain ⟨open_, at_⟩ := hidden_at at_ shown
      exact shown_at (sees (by simp [places] at open_; exact open_.2) at_) open_
    have same : ∀ {address : Nat} {object : Object}, address ≠ state.objects.length → (state.objects ++ .list results :: (more ++ new))[address]? = some object → (state.objects ++ .list (results ++ [value]) :: (more ++ new))[address]? = some object := fun {address object} other at_ => by
      rcases Nat.lt_or_ge address state.objects.length with low | high
      · rw [List.getElem?_append_left low] at at_ ⊢; exact at_
      · rw [List.getElem?_append_right high] at at_ ⊢
        obtain ⟨next, is⟩ : ∃ next, address - state.objects.length = next + 1 := ⟨address - state.objects.length - 1, by omega⟩
        rw [is] at at_ ⊢; exact at_
    rw [List.take_add_one, term_at]
    have made : Held (hide places ((state.objects ++ .list results :: more) ++ new)) term value := made
    simp only [List.append_assoc, List.cons_append] at made ⊢
    refine Holding.and ⟨all.1, fun place other at_ => ?_⟩ (made.seen (still same))
    obtain ⟨item, item_at, held⟩ := all.2 place other at_
    refine ⟨item, item_at, held.seen (still fun other at_ => same other ?_)⟩
    rw [show state.objects ++ .list results :: (more ++ new) = (state.objects ++ .list results :: more) ++ new by simp, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, f_is, out_is, rfl, rfl, results, more, rfl, all⟩
    turning [out_is]
    rw [← long, List.take_length] at all
    exact ⟨state.objects.length, results, rfl, shown_at (by simp) own_out, all.1, fun place term at_ => let ⟨item, item_at, held⟩ := all.2 place term at_; ⟨item, item_at, held.seen fun at_ shown => by
      obtain ⟨open_, at_⟩ := hidden_at at_ shown
      exact shown_at at_ (by simp [places] at open_; exact open_.1)⟩⟩
rests_on terms_from_ints

/-! ### What a type is -/

/-- The level of a sort. -/
theorem sort_level_is (depth : Nat) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) :
    Calls (checking depth) (key% "sort_level (Checker, Term) -> Level") [.object s.checker, x] state (Right fun value after => after = state ∧ ∃ level, term = .sort level ∧ value = level.held) := by
  obtain ⟨shape, shaped, reads⟩ := hx.sight hide_sees
  refine Calls.right (function := function% "sort_level (Checker, Term) -> Level") (by known) (by known) (by rfl) fun depth _ => ?_
  cases term <;> simp only [Shaped] at shaped
  all_goals
    first
      | subst shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
    straight [reads]
    try exact ⟨refused_never (by rfl), by easily⟩
rests_on sort_level_is
/-- Whether a type lies in Prop. -/
def Lies (world : World) (type : Term) (types : List Term) (_ : List Object) (value : Value) : Prop := ∃ yes sort level, value = .truth yes ∧ Typed world (typedBy types) type sort ∧ Becomes world (typedBy types) sort (.sort level) ∧ (yes = true ↔ level.Same .zero)
theorem level_of_comes (depth : Nat) (less : Below world depth) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "level_of (Checker, Term) -> Level") [.object s.checker, x] state (Comes world types s state fun types _ value => ∃ sort level, value = Level.held level ∧ Typed world (typedBy types) term sort ∧ Becomes world (typedBy types) sort (.sort level)) := by
  refine Calls.right (function := function% "level_of (Checker, Term) -> Level") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) fits
  rintro t _ ⟨types1, objects1, rfl, since1, sort, held1, typed, fits1⟩
  straight []
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact held1) fits1
  rintro t _ ⟨types2, objects2, rfl, since2, result, held2, computes⟩
  straight []
  ending sort_level_is depth (state := State.mk _ _ _ _) (by exact since2.stands) (by exact held2)
  rintro value _ ⟨rfl, level, rfl, rfl⟩
  exact ⟨types2, _, rfl, since1.then since2, sort, level, rfl, since2.typed typed, computes.1⟩
rests_on level_of_comes
theorem is_proposition_comes (depth : Nat) (less : Below world depth) {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared) (hx : Held (s.seen state.objects) term x) (fits : Fit world types 0 term) :
    Calls (checking depth) (key% "is_proposition (Checker, Term) -> bool") [.object s.checker, x] state (Comes world types s state (Lies world term)) := by
  refine Calls.right (function := function% "is_proposition (Checker, Term) -> bool") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward level_of_comes depth (less.under (by omega)) (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) fits
  rintro _ _ ⟨types1, objects1, rfl, since1, sort, level, rfl, typed, equal⟩
  obtain ⟨simple, simplifies, alike⟩ := simplified_is level
  straight [↓simplifies.calls, ↓(is_zero_is _).calls]
  refine ⟨types1, since1, _, sort, level, rfl, typed, equal, (Level.zero_is simple).trans ⟨fun is given => (alike given).symm.trans (is given), fun is given => (alike given).trans (is given)⟩⟩
rests_on is_proposition_comes

/-! ### A type of one case whose values are no more than their fields -/

/-- The facts of such a type. -/
def Plain (world : World) (id : Int) : Prop := ∃ single, world.single id = some single ∧ single.plain = true
theorem structure_facts_is (depth : Nat) (whole : world.Whole) {environment x : Value} {term : Term} {roll : List (Nat × Object)} {seen : List Object} (state : State) (shows : Shows roll seen state.objects) (h : Tells world roll seen environment) (held : Held seen term x) :
    Calls (checking depth) (key% "structure_facts (Environment, Term) -> InductiveFacts?") [environment, x] state (Right fun value after => after = state ∧ (value = .nothing ∨ (∃ address, value = .object address) ∧ term.is term.id ∧ One world term.id seen value ∧ Plain world term.id)) := by
  refine Calls.right (function := function% "structure_facts (Environment, Term) -> InductiveFacts?") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  have sees : Sees seen state.objects := shows.sees
  onward inductive_facts_is depth _ (by exact shows) h held
  rintro value _ ⟨rfl, rfl | ⟨⟨declared, declared_is⟩, block, known, says⟩⟩
  · straight [↓facts_absent.calls]
  have leads : term.is term.id := Term.is_id.mp ⟨fun zero => by rw [zero, whole.unnamed] at declared_is; exact (nomatch declared_is), rfl⟩
  obtain ⟨levels_, same, -⟩ := id leads
  have hx : Named seen term.id x := Named.is.mpr ⟨levels_, same ▸ held⟩
  obtain ⟨address, fields, written, levels, families, constants, indices, counts, ids, rfl, there, block_is, block_there, levels_are, families_there, types_is, constants_there, indices_is, indices_there, fields_is, fields_there, cases_is, cases_there, plain⟩ := id says
  straight [↓(facts_there _).calls, part_is (sees there (by nofun)), plain]
  refine fun alone => ?_
  onward type_place_is _ (by exact sees) says hx
  rintro _ _ ⟨rfl, place, rfl, placed⟩
  straight [↓(same_ints _ _).calls]
  refine fun first_one => ?_
  rcases placed with ⟨rfl, -⟩ | ⟨index, family, rfl, real, at_, is, first⟩
  · omega
  obtain ⟨other, case, families_are, none, cases_are⟩ := whole.plain _ block known alone
  obtain rfl : index = 0 := by omega
  rw [families_are] at at_; cases at_
  have at_ : block.families[0]? = some family := by rw [families_are]; rfl
  exact ⟨leads, ⟨real, block, case, family, 0, known, says, at_, is, none, cases_are, first⟩, _, One.single (objects := []) (value := .nothing) known at_ is none cases_are first, alone⟩
rests_on structure_facts_is

/-! ### The case a value stands for -/

theorem constant_levels_is {id : Int} {levels : List Level} {x : Value} {seen : List Object} (state : State) (sees : Sees seen state.objects) (hx : Held seen (.constant id levels) x) :
    Calls exported (key% "constant_levels (Term) -> list<Level>") [x] state (Right fun value after => after = state ∧ Items seen (levels.map Level.held) value) := by
  obtain ⟨shape, ⟨name, list, rfl, listed⟩, reads⟩ := hx.sight sees
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [reads]
  exact ⟨_, rfl, listed⟩
theorem leveled_comes {id : Int} {levels : List Level} {x l : Value} {state : State} (h : Stands world types s state.objects) (hx : Named (s.seen state.objects) id x) (hl : Items (s.seen state.objects) (levels.map Level.held) l) :
    Calls exported (key% "at_levels (Term, list<Level>) -> Term") [x, l] state (Comes world types s state fun _ => (Held · (.constant id levels))) := by
  obtain ⟨old, held⟩ := Named.is.mp hx
  obtain ⟨shape, ⟨name, list, rfl, -⟩, reads⟩ := held.sight hide_sees
  have ids := fun locals => named_id_of (State.mk locals state.globals state.objects state.world) hide_sees hx
  have names : ∀ locals, Calls exported (key% "constant_name (Term) -> text") [x] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ value = .text name) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  onward ids _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward names _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  ending Stands.makes (state := State.mk _ _ _ _) (by exact h) (constant_made (levels := levels) id name _ (by exact hl)) fun sees held => held.seen sees
  rintro value _ ⟨types1, objects1, rfl, since1, held1⟩
  exact ⟨types1, _, rfl, since1, held1⟩
rests_on leveled_comes
/-- A list has no fewer than no items. -/
theorem take_never {items : List Value} {list : Nat} {count : Int} (state : State) (negative : count < 0) (there : state.objects[list]? = some (.list items)) :
    Calls exported (key% "take (list<Term>, int) -> list<Term>") [.object list, .int count] state (Right fun _ _ => False) := by
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight [↓(subtracted _ _).calls]
  refine (ranged _ _ _ _).mpr ?_
  straight []
  have there : (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]])[list]? = some (.list items) := kept _ there
  have ranges : (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]])[state.objects.length]? = some (.record "Range" [("from", .int 0), ("last", .int (count - 1))]) := by simp
  have ends := fun locals => (show Calls exported (key% "excerpt (list<Term>, Range) -> list<Term>") [.object list, .object state.objects.length] (State.mk locals state.globals (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]]) state.world) (Right fun _ _ => False) from by
    have counts := fun locals post => term_list_count (State.mk locals state.globals (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]]) state.world) there post
    have part := part_is ranges
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part, List.lookup]
    have ends : ∀ locals post, Calls exported (key% "slice_end (list<Term>, Range) -> int") [.object list, .object state.objects.length] (State.mk locals state.globals (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]]) state.world) post ↔ post (.value (.int count)) (State.mk locals state.globals (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]]) state.world) := fun locals post => by
      refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
      straight [part, List.lookup, ↓counts, ↓(below _ _).calls, ↓(added _ _).calls]
      omega
    straight [part, List.lookup, ↓ends, ↓(subtracted _ _).calls]
    have fails : ∀ now : State, now.objects = (state.objects ++ [Object.record "Range" [("from", .int 0), ("last", .int (count - 1))]]) → exported.operate now "list_slice" [.object list, .int 0, .int count] = (now, noItem) := fun now same => by
      have alike : ∀ name values, exported.operate now name values = now.operate name values := fun _ _ => by
        simp only [Program.operate, Program.outgrown, show exported.room = .endless from rfl]; rfl
      rw [alike]; simp [State.operate, State.items, same, there]; omega
    rw [fails (State.mk _ _ _ _) rfl]
    exact ⟨by nofun, trivial⟩)
  exact (ends _).ends_so fun _ _ no => no.elim
rests_on take_never
/-- The first so many terms of a list, where there are that many. -/
theorem first_comes {terms : List Term} {x : Value} (count : Int) {state : State} (h : Stands world types s state.objects) (within : count ≤ terms.length) (hx : AllHeld (s.seen state.objects) terms x) :
    Calls exported (key% "take (list<Term>, int) -> list<Term>") [x, .int count] state (Comes world types s state fun _ objects value => ∃ taken : Nat, count = taken ∧ AllHeld objects (terms.take taken) value) := by
  rcases Int.lt_or_le count 0 with low | high
  · obtain ⟨address, items, rfl, there, -⟩ := hx
    refine (take_never state low (hide_sees there (by nofun))).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial
  · obtain ⟨taken, rfl⟩ := Int.eq_ofNat_of_zero_le high
    refine (taken_comes h (by omega) hx).then ?_
    rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
    obtain ⟨types1, objects1, rfl, since1, held⟩ := given
    exact ⟨types1, objects1, rfl, since1, taken, rfl, held⟩
rests_on first_comes
theorem Term.head_applied (function : Term) (given : List Term) : (function.applied given).head = function.head := by
  induction given generalizing function with
  | nil => rfl
  | cons first rest ih => exact ih _

macro "projects_key" : term => `(key% "λ (fn λ<RecursorFacts, Term>, int) -> Term" ∈ "case_standing (Checker, RecursorFacts, Term) -> Term?")
macro "projects_from% " facts:term:max value:term:max : term => `([(variable% "facts" ∈ "case_standing (Checker, RecursorFacts, Term) -> Term?", $facts), (variable% "value" ∈ "case_standing (Checker, RecursorFacts, Term) -> Term?", $value)])
theorem projects_makes {term : Term} {facts : Recursor} {value x : Value} (field : Int) (state : State) (says : Recurs state.objects value facts) (hx : Held state.objects term x) :
    Calls exported projects_key [.int field] state (New state (Held · (.projection facts.of field term))) (projects_from% value x) := by
  obtain ⟨address, of_, cases, counts, rules, parameters, motives, minors, rfl, there, of_named, -⟩ := says
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [State.part, Object.fields, there]
  refine Calls.new (projection_made field (State.mk _ _ _ _) (by exact of_named) (by exact hx)) fun result more made => ?_
  body_does
  exact ⟨result, more, rfl, rfl, made⟩
rests_on projects_makes

theorem case_standing (depth : Nat) (whole : world.Whole) (less : Below world depth) : CaseStanding world depth := by
  intro types s state term x value id names type facts known says h shares hx fits
  have none : Since world types s state.objects types state.objects := .here h
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  obtain ⟨address, of_, cases, counts, rules, parameters, motives, minors, rfl, there, of_named, ⟨items, cases_there, all⟩, counts_there, -, -⟩ := _root_.id says
  have part := part_is (hide_sees there (by nofun))
  refine Calls.right (function := function% "case_standing (Checker, RecursorFacts, Term) -> Term?") (by known) (by known) (by rfl) fun depth deep => ?_
  have lower : Below world depth := less.under (by omega)
  have kinds : facts.k = true ∨ facts.k = false := by cases facts.k <;> simp
  rcases kinds with k_is | k_is
  case' inl =>
    have plain : facts.k = true ∨ Plain world facts.of := .inl k_is
    straight [part, List.lookup, k_is, ↓(inverted _).calls]
  case' inr =>
    straight [part, List.lookup, k_is, fields, Site.fields, ↓(inverted _).calls]
    obtain ⟨levels_, constant⟩ := Named.is.mp of_named
    onward structure_facts_is depth whole _ (by exact h.shows) h.tells constant
    rintro found _ ⟨rfl, rfl | ⟨⟨address2, rfl⟩, -, -, plain_⟩⟩
    · straight [↓(facts_missing (.inl ⟨rfl, rfl⟩)).calls]
      exact ⟨types, none, .inl rfl⟩
    have plain : facts.k = true ∨ Plain world facts.of := .inr plain_
    straight [↓(facts_missing (.inr ⟨⟨address2, rfl⟩, rfl⟩)).calls]
  rotate_left 1
  all_goals
    onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hx) fits
    rintro t _ ⟨types1, objects1, rfl, since1, kind_, held1, typed, fits1⟩
    straight []
    onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact held1) fits1
    rintro t _ ⟨types2, objects2, rfl, since2, ty, held2, computes⟩
    have since := since1.then since2
    have part2 := part_is (hide_sees (since.sees there (by nofun)) (by nofun))
    straight []
    onward head_is ty _ (State.mk _ _ _ _) (by exact hide_sees) held2
    rintro lead _ ⟨rfl, held_lead⟩
    straight [part2, List.lookup]
    onward is_constant_of (State.mk _ _ _ _) (by exact hide_sees) held_lead (by exact of_named.seen since.sees)
    rintro _ _ ⟨rfl, rfl⟩
    straight [↓(inverted _).calls]
    refine ⟨fun _ => ⟨types2, since, .inl rfl⟩, fun leads => ?_⟩
    obtain ⟨levels, leads_, real⟩ := _root_.id leads
    obtain ⟨levels', whole_⟩ := leads.whole
    obtain rfl : levels = levels' := by
      have := congrArg Term.head whole_
      rw [Term.head_applied, leads_] at this
      injection this
    straight [part2, List.lookup]
    onward term_list_item 1 (State.mk _ _ _ _) (by exact hide_sees (since.sees cases_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at : items[0]? = some item := item_at (by omega)
    obtain ⟨case, case_at⟩ : ∃ case, facts.cases[0]? = some case := ⟨_, List.getElem?_eq_getElem (all.1 ▸ (List.getElem?_eq_some_iff.mp item_at).1)⟩
    obtain ⟨item', same, case_named⟩ := all.2 0 case case_at
    cases item_at.symm.trans same
    straight []
    onward head_is ty _ (State.mk _ _ _ _) (by exact hide_sees) held2
    rintro lead2 _ ⟨rfl, held_lead2⟩
    straight []
    onward constant_levels_is (State.mk _ _ _ _) (by exact hide_sees) (leads_ ▸ held_lead2)
    rintro listed _ ⟨rfl, levels_held⟩
    straight []
    onward leveled_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by exact case_named.seen since.sees) (by exact levels_held)
    rintro former _ ⟨types3, objects3, rfl, since3, held3⟩
    straight []
    onward arguments_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact held2.seen since3.sees)
    rintro given _ ⟨types4, objects4, rfl, since4, given_held⟩
    straight []
    onward arguments_comes (state := State.mk _ _ _ _) (by exact since4.stands) (by exact held2.seen (since3.then since4).sees)
    rintro given2 _ ⟨types5, objects5, rfl, since5, given_held2⟩
    have counted := fun locals post => given_held2.counts (State.mk locals state.globals objects5 state.world) hide_sees post
    have since' := ((since.then since3).then since4).then since5
    have part3 := part_is (hide_sees (since'.sees there (by nofun)) (by nofun))
    straight [↓counted, part3, List.lookup, ↓(subtracted _ _).calls]
    onward first_comes (terms := ty.arguments) ((ty.arguments.length : Int) - facts.indices) (state := State.mk _ _ _ _) (by exact since5.stands) (by omega) (by exact given_held.seen since5.sees)
    rintro first_ _ ⟨types6, objects6, rfl, since6, taken, taken_is, held6⟩
    straight []
    onward apply_comes (state := State.mk _ _ _ _) (by exact since6.stands) (by exact held3.seen ((since4.then since5).then since6).sees) (by exact held6)
    rintro made _ ⟨types7, objects7, rfl, since7, held7⟩
    have since2' := (((since3.then since4).then since5).then since6).then since7
    have since'' := since.then since2'
    have part4 := part_is (hide_sees (since''.sees there (by nofun)) (by nofun))
    have equal := since2'.onward computes.1
    have typed := (since2.then since2').typed typed
    have parts := ty.heads computes.2
    have within := (computes.since since2').3.then (typed.within whole.no_variables)
    have given_all := (Inside.applied.mp (ty.taken_apart.symm ▸ within : (ty.head.applied ty.arguments).Within _ _)).2
    obtain ⟨owner, owner_known, cases_levels⟩ := whole.cases id _ facts known rfl
    obtain ⟨case_real, case_levels⟩ := cases_levels case (List.mem_of_getElem? case_at)
    have fits7 : Fit world types7 0 ((Term.constant case levels).applied (ty.arguments.take taken)) := Fit.applied (fun value at_ => since2'.fits (parts.2 value (List.mem_of_mem_take at_))) (fun declared known' => by
      have := (leads_ ▸ parts.1 : Fit world types2 0 (.constant facts.of levels)) owner owner_known
      rw [this, case_levels declared known'])
    straight [part4, List.lookup, k_is]
  · onward (less depth (by omega)).typed (state := State.mk _ _ _ _) (by exact since''.stands) (by exact shares) (by exact held7) fits7
    rintro t _ ⟨types8, objects8, rfl, since8, other, held8, typed8, fits8⟩
    straight []
    onward (less depth (by omega)).equal (state := State.mk _ _ _ _) (by exact since8.stands) (by exact shares) (by exact held8) (by exact held2.seen (since2'.then since8).sees) fits8 ((since2'.then since8).fits computes.2)
    rintro _ _ ⟨types9, objects9, rfl, since9, alike, rfl, means⟩
    have last := since8.then since9
    cases alike
    · straight []
      exact ⟨types9, since''.then last, .inl rfl⟩
    · straight []
      refine ⟨types9, since''.then last, .inr ⟨held7.address, _, case, held7.seen last.sees, ⟨?_, last.fits fits7, .later (Inside.applied.mpr ⟨.bare rfl, fun value among => given_all value (List.mem_of_mem_take among)⟩) last.extends⟩, case_at, ?_⟩⟩
      · exact .only known k_is case_at (last.typed typed) (whole_ ▸ last.onward equal) (whole_ ▸ (computes.since (since2'.then last)).3) (since9.typed typed8) ((computes.since (since2'.then last)).equaled (means rfl))
      · rw [Term.head_applied]; exact ⟨levels, rfl, case_real⟩
  · obtain ⟨single, single_is, flat⟩ := plain.resolve_left (by simp [k_is])
    obtain ⟨cases_is, fields_is, indices_is⟩ := whole.singles id _ facts single known rfl single_is
    rw [cases_is] at case_at; cases case_at
    onward is_proposition_comes depth lower (state := State.mk _ _ _ _) (by exact since''.stands) (by exact shares) (by exact held2.seen since2'.sees) (since2'.fits computes.2)
    rintro _ _ ⟨types8, objects8, rfl, since8, yes, sort, level, rfl, sorted, lies, means⟩
    cases yes
    case true =>
      straight []
      exact ⟨types8, since''.then since8, .inl rfl⟩
    have not_zero : ¬ level.Same .zero := fun is => by simpa using means.mpr is
    have since3' := since''.then since8
    straight [part_is (hide_sees (since3'.sees there (by nofun)) (by nofun)), List.lookup]
    onward int_list_item 1 (State.mk _ _ _ _) (by exact hide_sees (since3'.sees counts_there (by nofun)) (by nofun))
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [fields_is] at item_at
    obtain rfl : Value.int single.fields = item := by simpa using item_at
    straight [↓(added _ _).calls, ↓(subtracted _ _).calls]
    refine (ranged _ _ _ _).mpr ?_
    straight []
    have since9 := since3'.stands.beside [.record "Range" [("from", .int 1), ("last", .int single.fields)]]
    onward Stands.makes (state := State.mk _ _ _ _) (by exact since9.stands) (range_list 1 single.fields single.fields (by omega) _ objects8.length (by exact since3'.stands.fresh _)) fun sees held => Items.seen held sees
    rintro numbers _ ⟨types10, objects10, rfl, since10, list, rfl, numbers_there⟩
    straight []
    have since4' := (since3'.then since9).then since10
    onward terms_from_ints (own := s.own) (items := ints 1 single.fields) (terms := (List.range single.fields).map fun (place : Nat) => .projection facts.of (place + 1) term) (state := State.mk _ _ _ _) (fun address own => since10.stands.checking.inside address (s.own_is.mp own)) (by simp [ints]) (by exact hide_sees numbers_there (by nofun)) (by
      intro place item one item_is one_is now sees
      obtain ⟨low, rfl⟩ : place < single.fields ∧ item = .int (place + 1) := by
        have := (List.getElem?_eq_some_iff.mp item_is).1
        simp [ints] at this item_is
        exact ⟨this, by simp [List.getElem?_range, this, Int.add_comm] at item_is; exact item_is.symm⟩
      obtain rfl : one = .projection facts.of (place + 1) term := by simp [List.getElem?_range, low] at one_is; exact one_is.symm
      exact projects_makes _ now ((says.seen since4'.sees).seen sees) ((hx.seen since4'.sees).seen sees))
    rintro projected _ ⟨more, rfl, projected_held⟩
    have since11 := since10.stands.beside more
    straight []
    ending apply_comes (state := State.mk _ _ _ _) (by exact since11.stands) (by exact held7.seen (((since8.then since9).then since10).then since11).sees) (by exact projected_held)
    rintro result _ ⟨types12, objects12, rfl, since12, held12⟩
    have last := (((since8.then since9).then since10).then since11).then since12
    have later := ((since9.then since10).then since11).then since12
    have all_taken : ty.arguments.take taken = ty.arguments := List.take_of_length_le (by omega)
    rw [all_taken] at held12 fits7
    refine ⟨types12, _, rfl, since''.then last, .inr ⟨held12.address, _, single.case, held12, ⟨?_, ?_, Inside.applied.mpr ⟨Term.Within.later (Inside.applied.mpr ⟨Inside.bare (term := .constant single.case levels) rfl, given_all⟩) last.extends, fun value at_ => ?_⟩⟩, by rw [cases_is]; rfl, ?_⟩⟩
    · have := Becomes.expanded single_is flat (last.typed typed) (whole_ ▸ last.onward equal) (whole_ ▸ later.typed sorted) (later.onward lies) not_zero
      simpa [Term.applied] using this
    · refine Fit.applied (fun value at_ => ?_) (last.fits fits7)
      obtain ⟨place, -, rfl⟩ := List.mem_map.mp at_
      exact ⟨by omega, (since''.then last).fits fits⟩
    · obtain ⟨place, -, rfl⟩ := List.mem_map.mp at_
      exact fun _ at_ => .named at_
    · rw [Term.head_applied, Term.head_applied]; exact ⟨levels, rfl, case_real⟩
rests_on case_standing
end Language.Kernel
