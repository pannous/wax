/- The recursor of a type of the block: `recursor_made` (wax/kernel/recursors.wax). -/
import rules_told
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types types' : List Term} {s : Site} {held : List (Nat × Object)} {m : Making} {block : WrittenBlock} {counts : List Nat} {anywhere : Bool} {r : Nat} {fields : List (String × Value)}

/-! ### A constant stands first -/

/-- What stands for a type or a case of the block: a constant, or a variable for a container. -/
def Making.Stood (m : Making) (term : Term) : Prop := (∃ id levels, term = .constant id levels) ∨ ∃ key container, term = .free key ∧ (key, container) ∈ m.containers
/-- A container at the block's parameters is a constant given something. -/
def Making.Contains (m : Making) : Prop := ∀ one ∈ m.containers, ∀ given : List Term, given.length = m.parameters.length → ∃ id levels, (one.2.is.given_all given).head = .constant id levels
theorem Making.Turns.head_constant {hypotheses : Hypotheses} {term made : Term} (h : m.Turns world hypotheses term made) {id : Int} {levels : List Level} : term.head = .constant id levels → made.head = .constant id levels := by
  induction h with
  | same _ _ => exact fun is => is
  | container _ _ _ _ _ => intro is; rw [Term.head_applied] at is; cases is
  | apply _ _ _ ih _ => exact ih
  | _ => intro is; cases is
theorem Making.Turns.head_container {hypotheses : Hypotheses} {term made : Term} (h : m.Turns world hypotheses term made) {key : Int} (is : term.head = .free key) (among : key ∈ m.scope) :
    ∃ container turned, (key, container) ∈ m.containers ∧ turned.length = term.arguments.length ∧ container.Gives world m.parameters.length turned made := by
  induction h with
  | same term none_ => exact absurd among (none_ key (by rw [← Term.taken_apart term, is]; exact frees_applied.mpr (.inl (by simp [Term.frees]))))
  | container among' long _ gives _ =>
    rw [Term.head_applied] at is; cases is
    exact ⟨_, _, among', by rw [Term.arguments_applied]; simpa [Term.arguments] using long, gives⟩
  | apply none_ _ _ _ _ => exact absurd among (none_ key is)
  | _ => cases is
/-- What such a type or case is turned back into has a constant first. -/
theorem Making.Turns.leads {hypotheses : Hypotheses} {base made : Term} {given : List Term} (h : m.Turns world hypotheses (base.applied given) made) (stood : m.Stood base) (contains : m.Contains) (long : m.parameters.length ≤ given.length) : ∃ id levels, made.head = .constant id levels := by
  rcases stood with ⟨id, levels, rfl⟩ | ⟨key, container, rfl, among⟩
  · exact ⟨id, levels, h.head_constant (by rw [Term.head_applied]; rfl)⟩
  · obtain ⟨container, turned, among, count, leading, is, rfl⟩ := h.head_container (key := key) (by rw [Term.head_applied]; rfl) (List.mem_map_of_mem among)
    rw [Term.arguments_applied] at count
    simp only [Term.arguments, List.nil_append] at count
    obtain ⟨id, levels, constant⟩ := contains _ among (turned.take m.parameters.length) (by simp; omega)
    rw [Term.head_applied]
    split at is
    · subst is; exact ⟨id, levels, by rw [constant]; rfl⟩
    · rw [constant] at is
      simp only [Term.case_of, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at is
      obtain ⟨_, _, _, _, case, _, rfl⟩ := is
      exact ⟨_, _, rfl⟩
rests_on Making.Turns.leads

/-! ### What is known of the binders -/

/-- The types of these binders are known. -/
def Knows_all (types : List Term) (binders : List (Int × Term)) : Prop := ∀ one ∈ binders, typedBy types one.1 = some one.2
/-- What is known of a case as it was made. -/
structure CaseKnown (world : World) (types : List Term) (one : Term × Minor) : Prop where
  value : Fit world types 0 one.1
  fields : Knows_all types one.2.fields
  premise : typedBy types one.2.premise.1 = some one.2.premise.2
  inductions : ∀ i ∈ one.2.inductions, Knows_all types i.binders ∧ (∃ type, typedBy types i.field = some type) ∧ ∀ index ∈ i.indices, Fit world types 0 index
theorem CaseKnown.still {one : Term × Minor} (h : CaseKnown world types one) (more : Later (typedBy types) (typedBy types')) : CaseKnown world types' one :=
  ⟨h.value.still more, fun one among => more (h.fields one among), more h.premise, fun i among => let ⟨a, ⟨t, b⟩, c⟩ := h.inductions i among; ⟨fun one among => more (a one among), ⟨t, more b⟩, fun index among => (c index among).still more⟩⟩
/-- Each of these ids is free, or is declared with as many levels as these. -/
def World.Room (world : World) (ids : List Int) (names : List String) : Prop := ∀ id ∈ ids, ∀ declared, world.declared id = some declared → names.length = declared.levels.length
/-- A case's rule fits, while the recursors are not declared, or are with these levels. -/
theorem Making.rule_fit {names : List String} {ids : List Int} {one : Term × Minor} (h : CaseKnown world types one) (shared : Knows_all types m.shared) (free : world.Room ids names) (within : ∀ i ∈ one.2.inductions, i.of < ids.length)
    (fits : ∀ {id type}, typedBy types id = some type → Fit world types 0 type) : Fit world types 0 (m.rule ids names one.2) := by
  have variables {binders : List (Int × Term)} (known : Knows_all types binders) : ∀ value ∈ variables_of binders, Fit world types 0 value := variables_fit fun one among => ⟨_, known one among⟩
  refine Fit.over (fun binder among => ?_) (Fit.applied (fun value among => ?_) ⟨_, h.premise⟩)
  · rcases List.mem_append.mp among with among | among
    · exact fits (shared binder among)
    · exact fits (h.fields binder among)
  · rcases List.mem_append.mp among with among | among
    · exact variables h.fields value among
    · obtain ⟨i, among_, rfl⟩ := List.mem_map.mp among
      obtain ⟨binders, field, indices⟩ := h.inductions i among_
      refine Fit.over (fun binder among => fits (binders binder among)) (Fit.applied (fun value among' => ?_) fun declared is => ?_)
      · simp only [List.mem_append, List.mem_singleton] at among'
        rcases among' with (among' | among') | rfl
        · exact variables shared value among'
        · exact indices value among'
        · exact Fit.applied (variables binders) field
      · have low := within i among_
        rw [show ids.getD i.of 0 = ids[i.of] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low]] at is
        rw [List.length_map]
        exact free _ (List.getElem_mem low) _ is
rests_on Making.rule_fit

/-! ### `recursor_made` -/

list_maps terms_ruled minor_list "CaseMade" term_list "Term" followed
list_maps fields_counted minor_list "CaseMade" int_list "int"
macro "recursing_% " : term => `(key% "recursor_made (Making, int) -> Declaration")

/-- What a list of cases becomes, each turned back: the rules, and what stands first of each case. -/
def TurnedFrom (world : World) (m : Making) (of : Term × Minor → Term) (first : Bool) (one : Term × Minor) (types : List Term) (objects : List Object) (value : Value) : Prop :=
  ∃ made, m.Turns world (typedBy types) (of one) made ∧ (if first then Held objects made.head value else Held objects made value) ∧ Fit world types 0 made
/-- What the made list says of each case, whatever types come after. -/
def Turned_all (world : World) (m : Making) (of : Term × Minor → Term) (first : Bool) (cases : List (Term × Minor)) (results : List Value) (types : List Term) (objects : List Object) : Prop :=
  ∀ (place : Nat) value, results[place]? = some value → ∃ one, cases[place]? = some one ∧ TurnedFrom world m of first one types objects value
theorem TurnedFrom.later {of : Term × Minor → Term} {first : Bool} {one : Term × Minor} {objects objects' : List Object} {value : Value} (h : TurnedFrom world m of first one types objects value) (more : Later (typedBy types) (typedBy types')) (sees : Sees objects objects') : TurnedFrom world m of first one types' objects' value := by
  obtain ⟨made, turns, held, fits⟩ := h
  refine ⟨made, turns.later more, ?_, fits.still more⟩
  cases first <;> exact held.seen sees
theorem Turned_all.lasts {of : Term × Minor → Term} {first : Bool} {cases : List (Term × Minor)} : Lasting (Turned_all world m of first cases) := fun later sees h place value at_ => let ⟨one, is, turned⟩ := h place value at_; ⟨one, is, turned.later later sees⟩
theorem Turned_all.next {of : Term × Minor → Term} {first : Bool} {cases : List (Term × Minor)} {results : List Value} {objects objects' : List Object} {one : Term × Minor} {value : Value} (h : Turned_all world m of first cases results types objects) (later : Later (typedBy types) (typedBy types')) (sees : Sees objects objects')
    (at_ : cases[results.length]? = some one) (is : TurnedFrom world m of first one types' objects' value) : Turned_all world m of first cases (results ++ [value]) types' objects' := by
  intro place other at_other
  rcases Nat.lt_or_ge place results.length with low | high
  · rw [List.getElem?_append_left low] at at_other
    let ⟨one, is, turned⟩ := h place other at_other; exact ⟨one, is, turned.later later sees⟩
  · have low := (List.getElem?_eq_some_iff.mp at_other).1
    obtain rfl : place = results.length := by simp at low; omega
    obtain rfl : value = other := by simpa using at_other
    exact ⟨one, at_, is⟩
rests_on Turned_all.next

variable {types0 : List Term} {objects0 : List Object} {R T : Nat} {p : Nat × Nat × Nat} {keys : List Int} {values slots : List Value} {backs : Backs world s m types0 objects0 R T p fields keys values slots} {made : List (List (Term × Minor))} {names : List String} {ids : List Int}
/-- A function's value that turns something of each case back, mapped over the cases. -/
theorem cases_turned_goes (of : Term × Minor → Term) (first : Bool) (depth : Nat) {key : String} {caught : List (String × Value)} {cases : List (Term × Minor)} {d : Value} {state : State} (now : backs.Now types held state.objects) (there : Each ((s.by held).seen state.objects) (MinorHeld ((s.by held).seen state.objects)) cases d)
    (each : ∀ less < depth, ∀ {types' : List Term} {held' : List (Nat × Object)} {after : State} {one : Term × Minor} {x : Value}, backs.Now types' held' after.objects → Later (typedBy types) (typedBy types') → Sees ((s.by held).seen state.objects) ((s.by held').seen after.objects) → one ∈ cases → MinorHeld ((s.by held').seen after.objects) one x →
      Calls (checking less) key [x] after (ComesBeside world types' s held' after (TurnedFrom world m of first one)) caught) :
    Calls (checking depth) (key% "map (list<CaseMade>, (CaseMade) -> Term) -> list<Term>") [d, .function key caught] state (ComesBeside world types s held state fun types' objects value => ∃ out results, value = .object out ∧ objects[out]? = some (.list results) ∧ results.length = cases.length ∧ Turned_all world m of first cases results types' objects) := by
  obtain ⟨list, items, rfl, there, long, all⟩ := there
  refine Calls.beside_so (terms_ruled (depth := depth) (Turned_all world m of first cases) Turned_all.lasts (state := state) now.beside there (by intro place item at_; simp at at_) ?_) ?_
  · intro less low out results item types' after at_ h' globals_ world_ grown sees told
    have few : results.length < cases.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, case_⟩ := all _ _ one_is
    cases at_.symm.trans at_other
    obtain ⟨more, rfl⟩ := grown
    have now' : backs.Now (types ++ more) ((out, .list results) :: held) after.objects := ⟨h', fun one among => List.mem_cons_of_mem _ (now.within one among), Sees.then now.sees sees, fun is => typedBy_later _ _ (now.later is)⟩
    exact Calls.beside_so (each less low now' (typedBy_later _ _) sees (List.getElem_mem few) (case_.seen sees)) fun types2 objects2 value later2 sees2 turned => told.next later2 sees2 one_is turned
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    exact ⟨out, results, rfl, there1, by omega, told⟩
rests_on cases_turned_goes

/-- What `recursor_made` rests on besides what is read all the while: a case is known, no recursor is declared but with these levels, and what stands for a container is a constant. -/
structure Recurring (world : World) (types : List Term) (m : Making) (block : WrittenBlock) (made : List (List (Term × Minor))) (names : List String) (ids : List Int) : Prop where
  shared : Knows_all types m.shared
  cases : ∀ cases ∈ made, ∀ one ∈ cases, CaseKnown world types one ∧ (∀ i ∈ one.2.inductions, i.of < ids.length) ∧ ∃ standing, m.Stood standing ∧ one.1 = standing.applied (variables_of m.parameters ++ variables_of one.2.fields)
  free : world.Room ids names
  stood : ∀ type ∈ m.types, m.Stood type
  contains : m.Contains
  long : m.motives.length = m.types.length
theorem Recurring.still (h : Recurring world types m block made names ids) (more : Later (typedBy types) (typedBy types')) : Recurring world types' m block made names ids :=
  { h with shared := fun one among => more (h.shared one among), cases := fun cases inside one among => let ⟨a, b, c⟩ := h.cases cases inside one among; ⟨a.still more, b, c⟩ }

/-- The rule made for a case, turned back. -/
theorem rule_turned_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {cases : List (Term × Minor)} {one : Term × Minor} {x : Value} {state : State} (now : backs.Now types held state.objects) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) (recurring : Recurring world types m block made names ids) (inside : cases ∈ made) (among : one ∈ cases) (case_ : MinorHeld ((s.by held).seen state.objects) one x) :
    Calls (checking depth) (key_at% 1 "λ (fn λ<Making>, CaseMade) -> Term" ∈ "recursor_made (Making, int) -> Declaration") [x] state (ComesBeside world types s held state (TurnedFrom world m (fun one => m.rule ids names one.2) false one)) [(variable% "m" ∈ "recursor_made (Making, int) -> Declaration", .object R)] := by
  obtain ⟨known, low, -⟩ := recurring.cases cases inside one among
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward rule_made_goes (state := State.mk _ _ _ _) (by exact now.beside) now.record (by exact shares) (by exact mades) (by exact case_)
  rintro t _ ⟨types1, objects1, rfl, since1, h1, rule_⟩
  straight []
  ending contained_goes (backs := backs) whole owned depth (state := State.mk _ _ _ _) (by exact now.goes since1 h1) (by exact rule_) (since1.fits (Making.rule_fit known recurring.shared recurring.free low now.beside.stands.checking.supposed_fits))
  rintro value _ ⟨types2, objects2, rfl, since2, h2, turned, turns, held_, fits_⟩
  exact ⟨types2, objects2, rfl, since1.then since2, h2, turned, turns, by simpa using held_, fits_⟩
rests_on rule_turned_goes
/-- What stands first of a case at the parameters and its fields, turned back. -/
theorem case_head_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {cases : List (Term × Minor)} {one : Term × Minor} {x : Value} {state : State} (now : backs.Now types held state.objects)
    (recurring : Recurring world types m block made names ids) (inside : cases ∈ made) (among : one ∈ cases) (case_ : MinorHeld ((s.by held).seen state.objects) one x) :
    Calls (checking depth) (key_at% 2 "λ (fn λ<Making>, CaseMade) -> Term" ∈ "recursor_made (Making, int) -> Declaration") [x] state (ComesBeside world types s held state (TurnedFrom world m Prod.fst true one)) [(variable% "m" ∈ "recursor_made (Making, int) -> Declaration", .object R)] := by
  obtain ⟨known, -, -⟩ := recurring.cases cases inside one among
  obtain ⟨address, v, f, i, d, q, rfl, there, value_, -⟩ := case_
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward contained_goes (backs := backs) whole owned depth (state := State.mk _ _ _ _) (by exact now) (by exact value_) known.value
  rintro t _ ⟨types1, objects1, rfl, since1, h1, turned, turns, held_, fits_⟩
  straight []
  ending head_is turned t (State.mk _ _ _ _) hide_sees (by exact held_)
  rintro value _ ⟨rfl, leads⟩
  exact ⟨types1, objects1, rfl, since1, h1, turned, turns, by simpa using leads, fits_⟩
rests_on case_head_goes

/-- An object made is seen as it was made. -/
theorem Beside.makes_one {objects : List Object} (h : Beside world types s held objects) (object : Object) (shown : object ≠ .hidden) : Since world types (s.by held) objects types (objects ++ [object]) ∧ Beside world types s held (objects ++ [object]) ∧ ((s.by held).seen (objects ++ [object]))[objects.length]? = some object :=
  let ⟨since, h1⟩ := h.makes [object]
  ⟨since, h1, h.stands.sees_new (Nat.le_refl _) (by simp)⟩
/-- One of each is a list of them. -/
theorem listed_each {α β : Type} (all : List α) (holds : Nat → α → β → Prop) (each : ∀ (place : Nat) one, all[place]? = some one → ∃ other, holds place one other) :
    ∃ others : List β, others.length = all.length ∧ ∀ (place : Nat) one other, all[place]? = some one → others[place]? = some other → holds place one other := by
  have some_ (at_ : Fin all.length) : ∃ other, holds at_ all[at_] other := each at_ _ (List.getElem?_eq_getElem at_.isLt)
  refine ⟨List.ofFn fun at_ => Classical.choose (some_ at_), List.length_ofFn, fun place one other is is' => ?_⟩
  obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp is
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp is'
  simpa using Classical.choose_spec (some_ ⟨place, low⟩)

/-- What `recursor_made` gives: the recursor's type and facts, each as it was made and then turned back. -/
structure RecursorMade (world : World) (m : Making) (block : WrittenBlock) (counts : List Nat) (cases : List (Term × Minor)) (names : List String) (ids : List Int) (k : Bool) (place : Nat) (types types' : List Term) (type : Term) (facts : Recursor) : Prop where
  /-- what they all bind was known before -/
  before : Knows_all types m.shared
  given : ∃ types1 indices major, EntersIndices world types m block counts place types1 indices ∧ Later (typedBy types1) (typedBy types') ∧ typedBy types1 major = none ∧ typedBy types' major = some (m.type place (variables_of indices)) ∧ facts.indices = indices.length ∧
    m.Turns world (typedBy types') (Term.over false (m.shared ++ indices ++ [(major, m.type place (variables_of indices))]) (m.motive place (variables_of indices) (.free major))) type ∧
    ∃ made levels, m.Turns world (typedBy types') (m.type place (variables_of indices)) made ∧ made.head = .constant facts.of levels
  fits : Fit world types' 0 type
  shared : facts.shared = m.shared.length
  k : facts.k = k
  fields : facts.fields = cases.map (·.2.fields.length)
  rules : facts.rules.length = cases.length ∧ ∀ (at_ : Nat) one rule, cases[at_]? = some one → facts.rules[at_]? = some rule → m.Turns world (typedBy types') (m.rule ids names one.2) rule ∧ Fit world types' 0 rule
  cases : facts.cases.length = cases.length ∧ ∀ (at_ : Nat) one id, cases[at_]? = some one → facts.cases[at_]? = some id → ∃ made levels, m.Turns world (typedBy types') one.1 made ∧ made.head = .constant id levels
theorem recursor_facts_made (a b c d e f g h i : Value) (state : State) (post : Post) : Calls exported (key% "RecursorFacts (Term, list<Term>, list<int>, int, int, int, int, list<Term>, bool) -> RecursorFacts") [a, b, c, d, e, f, g, h, i] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "RecursorFacts" [("of", a), ("cases", b), ("fields", c), ("parameters", d), ("motives", e), ("minors", f), ("indices", g), ("rules", h), ("k", i)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- A type's recursor has the type's name before its own. -/
theorem recursor_word (one : String) : Gives exported (key% "recursor_name (text) -> text") [.text one] (.text (one ++ ".recursor")) := by
  have word_is : Gives exported (key% "RECURSOR () -> text") [] (.text ".recursor") := by word_does []
  word_does [↓word_is.calls, ↓(texts_joined _ _).calls]

/-- How many fields each case has. -/
theorem fields_counted_goes {cases : List (Term × Minor)} {d : Value} {state : State} (h : Beside world types s held state.objects) (there : Each ((s.by held).seen state.objects) (MinorHeld ((s.by held).seen state.objects)) cases d) :
    Calls exported (key% "map (list<CaseMade>, (CaseMade) -> int) -> list<int>") [d, .function (key% "λ (fn λ, CaseMade) -> int" ∈ "recursor_made (Making, int) -> Declaration") []] state (ComesBeside world types s held state fun _ objects value => ∃ out, value = .object out ∧ objects[out]? = some (.list ((cases.map (·.2.fields.length)).map fun (count : Nat) => .int count))) := by
  obtain ⟨list, items, rfl, there, long, all⟩ := there
  refine Calls.beside_so (fields_counted (depth := 0) (Itemwise cases fun one _ value => value = .int (one.2.fields.length : Nat)) (Itemwise.lasts fun _ is => is) (state := state) h there (by intro place item at_; simp at at_) ?_) ?_
  · rintro out results item types1 ⟨locals, _, _, _⟩ at_ h1 rfl rfl grown sees told
    have few : results.length < cases.length := by have := (List.getElem?_eq_some_iff.mp at_).1; omega
    have one_is := List.getElem?_eq_getElem few
    obtain ⟨other, at_other, address, v, f, i, d, q, rfl, there1, -, ⟨f, binders, rfl, f_there, count, -⟩, -⟩ := all _ _ one_is
    cases at_.symm.trans at_other
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [part_is (hide_sees (sees there1 (by nofun)) (by nofun)), List.lookup]
    refine (local_list_count _ (by exact hide_sees (sees f_there (by nofun)) (by nofun)) _).mpr ?_
    exact ⟨types1, _, rfl, .here h1.stands, h1, told.next (fun _ is => is) (fun is _ => is) one_is (show Value.int (binders.length : Nat) = _ by rw [count])⟩
  · rintro types1 objects1 value _ _ ⟨out, results, rfl, there1, long1, told⟩
    refine ⟨out, rfl, ?_⟩
    rw [there1, Itemwise.is told (by omega), List.map_map]; rfl
rests_on fields_counted_goes

/-- The rules, listed. -/
theorem Turned_all.rules {of : Term × Minor → Term} {cases : List (Term × Minor)} {results : List Value} {objects : List Object} {out : Nat} (h : Turned_all world m of false cases results types objects) (there : objects[out]? = some (.list results)) (long : results.length = cases.length) :
    ∃ rules : List Term, AllHeld objects rules (.object out) ∧ rules.length = cases.length ∧ ∀ (at_ : Nat) one rule, cases[at_]? = some one → rules[at_]? = some rule → m.Turns world (typedBy types) (of one) rule ∧ Fit world types 0 rule := by
  obtain ⟨rules, count, told⟩ := listed_each results (fun place value rule => ∃ one, cases[place]? = some one ∧ m.Turns world (typedBy types) (of one) rule ∧ Held objects rule value ∧ Fit world types 0 rule) (fun place value at_ => let ⟨one, is, made, turns, held_, fits_⟩ := h place value at_; ⟨made, one, is, turns, by simpa using held_, fits_⟩)
  have value_at {place : Nat} (low : place < rules.length) : ∃ value, results[place]? = some value := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨rules, ⟨out, results, rfl, there, by omega, fun place rule at_ => ?_⟩, by omega, fun place one rule is at_ => ?_⟩
  · obtain ⟨value, value_is⟩ := value_at (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨_, _, _, held_, _⟩ := told place value rule value_is at_
    exact ⟨value, value_is, held_⟩
  · obtain ⟨value, value_is⟩ := value_at (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨_, is', turns, _, fits_⟩ := told place value rule value_is at_
    cases is.symm.trans is'; exact ⟨turns, fits_⟩
/-- The constants that stand first of the cases, listed. -/
theorem Turned_all.constants {cases : List (Term × Minor)} {results : List Value} {objects : List Object} (h : Turned_all world m Prod.fst true cases results types objects) (long : results.length = cases.length) (contains : m.Contains)
    (stood : ∀ one ∈ cases, ∃ standing, m.Stood standing ∧ one.1 = standing.applied (variables_of m.parameters ++ variables_of one.2.fields)) :
    ∃ constants : List Int, AllNamed objects constants results ∧ constants.length = cases.length ∧ ∀ (at_ : Nat) one id, cases[at_]? = some one → constants[at_]? = some id → ∃ made levels, m.Turns world (typedBy types) one.1 made ∧ made.head = .constant id levels := by
  obtain ⟨constants, count, told⟩ := listed_each results (fun place value id => ∃ one, cases[place]? = some one ∧ (∃ made levels, m.Turns world (typedBy types) one.1 made ∧ made.head = .constant id levels) ∧ Named objects id value) (fun place value at_ => by
    obtain ⟨one, is, made, turns, held_, -⟩ := h place value at_
    obtain ⟨standing, stands, one_is⟩ := stood one (List.mem_of_getElem? is)
    obtain ⟨id, levels, leads⟩ := Making.Turns.leads (one_is ▸ turns) stands contains (by simp [variables_of])
    exact ⟨id, one, is, ⟨made, levels, turns, leads⟩, Named.is.mpr ⟨levels, by simpa [leads] using held_⟩⟩)
  have value_at {place : Nat} (low : place < constants.length) : ∃ value, results[place]? = some value := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨constants, ⟨by omega, fun place id at_ => ?_⟩, by omega, fun place one id is at_ => ?_⟩
  · obtain ⟨value, value_is⟩ := value_at (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨_, _, _, named⟩ := told place value id value_is at_
    exact ⟨value, value_is, named⟩
  · obtain ⟨value, value_is⟩ := value_at (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨_, is', turns, _⟩ := told place value id value_is at_
    cases is.symm.trans is'; exact turns
rests_on Turned_all.rules
rests_on Turned_all.constants

/-- `recursor_made`. -/
theorem recursor_made_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {place : Nat} {k : Bool} {cases_ : List (Term × Minor)} {state : State} (now : backs.Now types held state.objects) (shares : Shares world types s m block counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) (recurring : Recurring world types m block made names ids) (cases_is : made[place]? = some cases_)
    (k_is : ∃ f facts, fields.lookup "facts" = some (.object f) ∧ ((s.by held).seen state.objects)[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth k)) :
    Calls (checking depth) recursing_% [.object R, .int (1 + place)] state (ComesBeside world types s held state fun types' objects value => ∃ name type facts, RecursorMade world m block counts cases_ names ids k place types types' type facts ∧
      ∃ address l x f, value = .object address ∧ objects[address]? = some (.record "Declaration" [("name", .text name), ("levels", l), ("type", x), ("kind", .case (case% "Recursor") [f])]) ∧ Items objects (names.map .text) l ∧ Held objects type x ∧ Recurs objects f facts) := by
  have h := now.beside
  have r_in := now.record
  obtain ⟨f, facts, facts_is, f_there, k_is⟩ := k_is
  obtain ⟨-, -, ⟨w, w_is, writes⟩, -, ⟨p_, p_is, parameters_⟩, -, known, fits, -⟩ := id shares
  obtain ⟨b_, levels, _, rfl, b_there, t_, families, rfl, families_there, families_long, families_each⟩ := writes
  obtain ⟨-, ⟨q_, q_is, motives_⟩, ⟨_, d_is, D, rows, rfl, D_there, rows_long, rows_each⟩, ⟨l, l_is, named⟩, -⟩ := id mades
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward indices_entered_goes (state := State.mk _ _ _ _) (by exact h) r_in (by exact shares)
  rintro i _ ⟨types1, objects1, rfl, since1, h1, indices, enters, binds1⟩
  have indices_known : Knows_all types1 indices := by obtain ⟨_, _, _, _, _, entrance, _⟩ := id enters; exact fun one among => (entrance.news one among).2
  have shares1 := shares.seen since1.sees fun is => since1.fits is
  straight []
  onward major_local_goes (state := State.mk _ _ _ _) (by exact h1) r_in (by exact shares1) (by exact binds1) (fun one among => ⟨_, indices_known one among⟩)
  rintro j _ ⟨types2, objects2, rfl, since2, h2, low, major, new, bound, free, known2⟩
  obtain ⟨j, binder, dx, y, rfl, j_there, domain_, varies⟩ := id bound
  have since12 := since1.then since2
  have shares2 := shares.seen since12.sees fun is => since12.fits is
  have mades2 := mades.seen since12.sees
  straight []
  onward shared_goes (state := State.mk _ _ _ _) (by exact h2) r_in (by exact shares2.parameters) (by exact mades2)
  rintro a _ ⟨types3, objects3, rfl, since3, h3, shared_⟩
  have binds3 : Each ((s.by held).seen objects3) (Binding ((s.by held).seen objects3)) indices i := binds1.seen (since2.then since3).sees fun _ _ is => is.seen (since2.then since3).sees
  straight []
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h3) (by exact shared_) (by exact binds3)
  rintro b _ ⟨types4, objects4, rfl, since4, h4, joined⟩
  have since24 := since3.then since4
  straight []
  obtain ⟨since5, h5, last⟩ := h4.one_binder (bound.seen since24.sees)
  have joined5 := joined.seen since5.sees fun _ _ is => Binding.seen since5.sees is
  onward locals_joined_goes (state := State.mk _ _ _ _) (by exact h5) (by exact joined5) (by exact last)
  rintro c _ ⟨types6, objects6, rfl, since6, h6, binders6⟩
  have since26 := since24.then (since5.then since6)
  have binds6 : Each ((s.by held).seen objects6) (Binding ((s.by held).seen objects6)) indices i := binds1.seen (since2.then since26).sees fun _ _ is => is.seen (since2.then since26).sees
  straight []
  onward variables_goes (state := State.mk _ _ _ _) (by exact h6) (by exact binds6)
  rintro v _ ⟨types7, objects7, rfl, since7, h7, variables_, -⟩
  have since27 := since26.then since7
  have since17 := since12.then since27
  have motives7 : Each ((s.by held).seen objects7) (Binding ((s.by held).seen objects7)) m.motives q_ := motives_.seen since17.sees fun _ _ is => is.seen since17.sees
  straight [part_is (hide_sees (since27.sees j_there (by nofun)) (by nofun)), List.lookup]
  onward motive_applied_goes (m := m) (state := State.mk _ _ _ _) (by exact h7) r_in q_is (by exact motives7) (by exact variables_) (by exact varies.held.seen since27.sees)
  rintro z _ ⟨types8, objects8, rfl, since8, h8, low', body⟩
  have since68 := since7.then since8
  have binders8 := binders6.seen since68.sees fun _ _ is => Binding.seen since68.sees is
  straight []
  onward pis_goes (state := State.mk _ _ _ _) (by exact h8) (by exact body) (by exact binders8)
  rintro t _ ⟨types9, objects9, rfl, since9, h9, whole_⟩
  have since29 := since27.then (since8.then since9)
  have since19 := since12.then since29
  have recurring9 := recurring.still since19.extends |>.still (types' := types9) fun is => is
  have now9 : backs.Now types9 held objects9 := now.goes since19 h9
  have supposed9 {id : Int} {type : Term} (is : typedBy types9 id = some type) : Fit world types9 0 type := h9.stands.checking.supposed_fits is
  have major9 : typedBy types9 major = some (m.type place (variables_of indices)) := since29.extends known2
  have indices9 : Knows_all types9 indices := fun one among => (since2.then since29).extends (indices_known one among)
  have indices_fit : ∀ value ∈ variables_of indices, Fit world types9 0 value := variables_fit fun one among => ⟨_, indices9 one among⟩
  have major_fit : Fit world types9 0 (.free major) := ⟨_, major9⟩
  have fits9 : Fit world types9 0 (Term.over false (m.shared ++ indices ++ [(major, m.type place (variables_of indices))]) (m.motive place (variables_of indices) (.free major))) := by
    refine Fit.over (fun one among => supposed9 (id := one.1) ?_) (Fit.applied (fun value among => ?_) ?_)
    · rcases List.mem_append.mp among with among | among
      · exact (List.mem_append.mp among).elim (recurring9.shared one) (indices9 one)
      · obtain rfl := List.mem_singleton.mp among; exact major9
    · rcases List.mem_append.mp among with among | among
      · exact indices_fit value among
      · obtain rfl := List.mem_singleton.mp among; exact major_fit
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [variables_of] using low')]
      exact variables_fit (fun one among => ⟨_, recurring9.shared one (by simp [Making.shared, among])⟩) _ (List.getElem_mem _)
  straight []
  onward contained_goes (backs := backs) whole owned depth (state := State.mk _ _ _ _) (by exact now9) (by exact whole_) fits9
  rintro type_ _ ⟨typesA, objectsA, rfl, sinceA, hA, type, type_turns, type_held, type_fits⟩
  have since1A := since19.then sinceA
  obtain ⟨sharesA, madesA, recurringA, nowA⟩ : Shares world typesA s m block counts anywhere ((s.by held).seen objectsA) fields ∧ SharesMade m made names ids ((s.by held).seen objectsA) fields ∧ Recurring world typesA m block made names ids ∧ backs.Now typesA held objectsA :=
    ⟨shares.seen since1A.sees fun is => since1A.fits is, mades.seen since1A.sees, recurring.still since1A.extends, now.goes since1A hA⟩
  straight [part_is (hA.is r_in), d_is]
  onward minors_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since1A.sees D_there (by nofun)) (by nofun))
  rintro cases_at _ ⟨rfl, is⟩
  obtain ⟨_, cases_is', casesV⟩ := Each.standing_at rows_long rows_each is
  cases cases_is.symm.trans cases_is'
  have inside := List.mem_of_getElem? cases_is
  have casesA := casesV.seen since1A.sees fun _ _ is => is.seen since1A.sees
  straight []
  onward cases_turned_goes (backs := backs) (fun one => m.rule ids names one.2) false depth (state := State.mk _ _ _ _) (by exact nowA) (by exact casesA) (fun less low {_ _ _ _ _} now' later sees among case_ =>
    rule_turned_goes whole owned less now' (sharesA.seen sees fun is => is.still later) (madesA.seen sees) (recurringA.still later) inside among case_)
  rintro rules_ _ ⟨typesB, objectsB, rfl, sinceB, hB, rules_at, rules_items, rfl, rules_there, rules_long, rules_turned⟩
  have since2B := since29.then (sinceA.then sinceB)
  straight [part_is (hide_sees (since2B.sees j_there (by nofun)) (by nofun)), List.lookup]
  have domain_fits : Fit world typesB 0 (m.type place (variables_of indices)) := hB.stands.checking.supposed_fits (since2B.extends known2)
  onward contained_goes (backs := backs) whole owned depth (state := State.mk _ _ _ _) (by exact nowA.goes sinceB hB) (by exact domain_.seen since2B.sees) domain_fits
  rintro domain' _ ⟨typesC, objectsC, rfl, sinceC, hC, domain, domain_turns, domain_held, -⟩
  straight []
  onward head_is domain domain' (State.mk _ _ _ _) hide_sees (by exact domain_held)
  rintro major_head _ ⟨rfl, major_leads⟩
  have sinceAC := sinceB.then sinceC
  have nowC := nowA.goes sinceAC hC
  straight []
  onward cases_turned_goes (backs := backs) Prod.fst true depth (state := State.mk _ _ _ _) (by exact nowC) (by exact casesA.seen sinceAC.sees fun _ _ is => is.seen sinceAC.sees) (fun less low {_ _ _ _ _} now' later sees among case_ =>
    case_head_goes whole owned less now' ((recurringA.still sinceAC.extends).still later) inside among case_)
  rintro heads_ _ ⟨typesD, objectsD, rfl, sinceD, hD, heads_at, heads_items, rfl, heads_there, heads_long, heads_turned⟩
  have sinceAD := sinceAC.then sinceD
  straight []
  onward fields_counted_goes (state := State.mk _ _ _ _) (by exact hD) (by exact casesA.seen sinceAD.sees fun _ _ is => is.seen sinceAD.sees)
  rintro counts_ _ ⟨typesE, objectsE, rfl, sinceE, hE, counts_at, rfl, counts_there⟩
  have sinceAE := sinceAD.then sinceE
  straight []
  onward shared_goes (state := State.mk _ _ _ _) (by exact hE) r_in (by exact (sharesA.seen sinceAE.sees fun is => sinceAE.fits is).parameters) (by exact madesA.seen sinceAE.sees)
  rintro all_ _ ⟨typesF, objectsF, rfl, sinceF, hF, all_at, all_items, rfl, all_there, all_long, -⟩
  have sinceAF := sinceAE.then sinceF
  obtain ⟨p_at, p_items, rfl, p_there, p_long, -⟩ := id parameters_
  obtain ⟨q_at, q_items, rfl, q_there, q_long, -⟩ := id motives_
  obtain ⟨i_at, i_items, rfl, i_there, i_long, -⟩ := id binds1
  have since0F := since1A.then sinceAF
  have since1F := since2.then (since2B.then (sinceC.then (sinceD.then (sinceE.then sinceF))))
  straight []
  refine (local_list_count (State.mk _ _ _ _) (by exact hide_sees all_there (by nofun)) _).mpr ?_
  straight [part_is (hF.is r_in), p_is]
  refine (local_list_count (State.mk _ _ _ _) (by exact hide_sees (since0F.sees p_there (by nofun)) (by nofun)) _).mpr ?_
  straight [↓(subtracted _ _).calls, part_is (hF.is r_in), q_is]
  refine (local_list_count (State.mk _ _ _ _) (by exact hide_sees (since0F.sees q_there (by nofun)) (by nofun)) _).mpr ?_
  straight [↓(subtracted _ _).calls, part_is (hF.is r_in), p_is]
  refine (local_list_count (State.mk _ _ _ _) (by exact hide_sees (since0F.sees p_there (by nofun)) (by nofun)) _).mpr ?_
  straight [part_is (hF.is r_in), q_is]
  refine (local_list_count (State.mk _ _ _ _) (by exact hide_sees (since0F.sees q_there (by nofun)) (by nofun)) _).mpr ?_
  straight []
  refine (local_list_count (State.mk _ _ _ _) (by exact hide_sees (since1F.sees i_there (by nofun)) (by nofun)) _).mpr ?_
  straight [part_is (hF.is r_in), facts_is, part_is (hide_sees (since0F.sees f_there (by nofun)) (by nofun)), k_is]
  refine (recursor_facts_made _ _ _ _ _ _ _ _ _ (State.mk _ _ _ _) _).mpr ?_
  obtain ⟨sinceG, hG, facts_made⟩ := hF.makes_one (.record "RecursorFacts" [("of", major_head), ("cases", .object heads_at), ("fields", .object counts_at), ("parameters", .int (p_items.length : Nat)), ("motives", .int (q_items.length : Nat)), ("minors", .int ((all_items.length : Nat) - (p_items.length : Nat) - (q_items.length : Nat))),
    ("indices", .int (i_items.length : Nat)), ("rules", .object rules_at), ("k", .truth k)]) (by nofun)
  have since0G := since0F.then sinceG
  straight [part_is (hG.is r_in), w_is, part_is (hide_sees (since0G.sees b_there (by nofun)) (by nofun)), List.lookup]
  onward written_family_list_item _ (State.mk _ _ _ _) (by exact hide_sees (since0G.sees families_there (by nofun)) (by nofun))
  rintro item _ ⟨rfl, is⟩
  obtain ⟨_, -, address, name, _, _, rfl, there, -⟩ := Each.standing_at families_long families_each is
  straight [part_is (hide_sees (since0G.sees there (by nofun)) (by nofun)), List.lookup, ↓(recursor_word _).calls, part_is (hG.is r_in), l_is]
  refine (declaration_makes _ _ _ _ (State.mk _ _ _ _) _).mpr ?_
  obtain ⟨sinceH, hH, made_⟩ := hG.makes_one (.record "Declaration" [("name", .text (name ++ ".recursor")), ("levels", l), ("type", type_), ("kind", .case (case% "Recursor") [.object objectsF.length])]) (by nofun)
  have sinceEH := (sinceF.then sinceG).then sinceH
  have sinceDH := sinceE.then sinceEH
  have sinceCH := sinceD.then sinceDH
  have sinceBH := sinceC.then sinceCH
  have sinceAH := sinceB.then sinceBH
  obtain ⟨rules, rules_held, rules_count, rules_told⟩ := (rules_turned.lasts sinceBH.extends sinceBH.sees).rules (sinceBH.sees rules_there (by nofun)) rules_long
  obtain ⟨constants, constants_named, constants_count, constants_told⟩ := (heads_turned.lasts sinceDH.extends sinceDH.sees).constants heads_long recurring.contains fun one among => (recurring.cases _ inside one among).2.2
  obtain ⟨major_id, major_levels, major_constant⟩ := domain_turns.leads (recurring.stood _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low]; exact List.getElem_mem low)) recurring.contains (by simp [variables_of])
  refine ⟨typesF, _, rfl, since1A.then sinceAH, hH, _, type, ⟨major_id, constants, cases_.map (·.2.fields.length), m.shared.length, indices.length, rules, k⟩,
    { before := recurring.shared, given := ⟨types1, indices, major, enters, ((since2.then since29).then (sinceA.then sinceAH)).extends, new, (since29.then (sinceA.then sinceAH)).extends known2, rfl, type_turns.later sinceAH.extends, domain, major_levels, domain_turns.later sinceCH.extends, major_constant⟩
      fits := sinceAH.fits type_fits, shared := rfl, k := rfl, fields := rfl, rules := ⟨rules_count, rules_told⟩, cases := ⟨constants_count, constants_told⟩ },
    _, _, _, _, rfl, made_, named.seen (since1A.then sinceAH).sees, type_held.seen sinceAH.sees, ?_⟩
  have shared_long : m.shared.length = m.parameters.length + m.motives.length + m.minors.flatten.length := by simp only [Making.shared, List.length_append, List.length_map]
  have minors_count : (all_items.length : Int) - (p_items.length : Nat) - (q_items.length : Nat) = (m.minors.flatten.length : Nat) := by rw [all_long, p_long, q_long, shared_long]; omega
  have facts_seen := (sinceH.sees facts_made (by nofun)).trans (by rw [minors_count, i_long])
  exact ⟨_, major_head, _, _, _, p_items.length, q_items.length, _, rfl, facts_seen, Named.is.mpr ⟨major_levels, by rw [← major_constant]; exact major_leads.seen (sinceD.then sinceDH).sees⟩, ⟨_, sinceDH.sees heads_there (by nofun), constants_named⟩,
    sinceEH.sees counts_there (by nofun), rules_held, by rw [p_long, q_long]; exact shared_long⟩
rests_on recursor_made_goes
end Language.Kernel
