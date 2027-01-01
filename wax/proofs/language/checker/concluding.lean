/- A judgement concluded: a term with its type, kept in the checker's table, all of whose judgements keep to the rules. -/
import definitional
import parameters
import texting
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {types : List Term} {s : Site} {names : List String}

/-- The value is a judgement of this term: it with a type it has. -/
def Judgement (world : World) (names : List String) (term : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ type, (∃ address x y, value = .object address ∧ objects[address]? = some (.record "Checked" [("term", x), ("type", y)]) ∧ Held objects term x ∧ Held objects type y) ∧
  Typed world (typedBy types) term type ∧ Fit world types 0 term ∧ Fit world types 0 type ∧ term.Owns names
theorem Judgement.seen {term : Term} {objects : List Object} {value : Value} (is : Judgement world names term types objects value) {types' : List Term} {after : List Object} (since : Since world types s before types' now) (sees : Sees objects after) : Judgement world names term types' after value := by
  obtain ⟨type, ⟨address, x, y, rfl, there, hx, hy⟩, typed, fits, fits', owns⟩ := is
  exact ⟨type, ⟨address, x, y, rfl, sees there (by nofun), hx.seen sees, hy.seen sees⟩, since.typed typed, since.fits fits, since.fits fits', owns⟩

/-- The objects with a judgement more: its record beside the old ones, and that at the end of the checker's table. -/
abbrev concluding (objects : List Object) (list : Nat) (items : List Value) (x y : Value) : List Object :=
  (objects ++ [Object.record "Checked" [("term", x), ("type", y)]]).set list (Object.list (items ++ [Value.object objects.length]))
theorem Checking.unowned {objects : List Object} (is : Checking world types s objects) : s.own objects.length = false := by
  by_cases owned : s.own objects.length = true
  · exact absurd (is.inside _ (s.own_is.mp owned)) (by omega)
  · simpa using owned
/-- A new record stands among the objects that do not change. -/
theorem Checking.record_there {objects : List Object} (is : Checking world types s objects) {list : Nat} (low : list < objects.length) {record other : Object} : (s.seen ((objects ++ [record]).set list other))[objects.length]? = some record := by
  simp only [Site.seen, hide, List.getElem?_mapIdx]
  rw [List.getElem?_set_ne (by omega), List.getElem?_concat_length]
  simp [is.unowned]
theorem Checking.concluded {term type : Term} {x y : Value} {items : List Value} {state : State} (is : Checking world types s state.objects) (hx : Held (s.seen state.objects) term x) (hy : Held (s.seen state.objects) type y)
    (typed : Typed world (typedBy types) term type) (fits : Fit world types 0 term) (fits' : Fit world types 0 type) (owns : term.Owns s.names) (there : state.objects[s.judgements]? = some (.list items)) :
    Grown state { state with objects := concluding state.objects s.judgements items x y } [s.judgements] ∧ Checking world types s (concluding state.objects s.judgements items x y) := by
  have low := is.inside s.judgements (by simp [Site.owned])
  have grown : Grown state { state with objects := concluding state.objects s.judgements items x y } [s.judgements] := (Grown.more _ _).then (.put _)
  have still := is.still rfl grown (by simp [Site.owned])
  have outs := (List.nodup_cons.mp is.apart).2
  have out := (List.nodup_cons.mp (List.nodup_cons.mp outs).2).1
  have before := (List.nodup_cons.mp outs).1
  have first := (List.nodup_cons.mp is.apart).1
  have past : ∀ address, address ∈ among s.heads ++ among s.equalities ++ among s.judged ++ s.naming → address ∉ [s.judgements] := fun address at_ is => out (List.mem_singleton.mp is ▸ at_)
  have := is.but [] still (.inl fun at_ => first (by simp [List.mem_singleton.mp at_])) (.inl ⟨fun at_ => before (by simp [List.mem_singleton.mp at_]), rfl⟩) (.inr ?_) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inl (.inl at_))))
    (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inl (.inr at_)))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inr at_))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inr at_))
  · rw [List.append_nil] at this; exact ⟨grown, this⟩
  obtain ⟨items', there', all⟩ := is.judging
  obtain rfl : items' = items := by rw [there] at there'; injection there' with is; injection is with is; exact is.symm
  refine ⟨_, List.getElem?_set_self (by simp; omega), fun value among => ?_⟩
  rcases List.mem_append.mp among with old | new
  · obtain ⟨term', type', judged⟩ := all value old
    exact ⟨term', type', judged.on still.sees []⟩
  · obtain rfl := List.mem_singleton.mp new
    rw [List.append_nil]
    exact ⟨term, type, ⟨_, x, y, rfl, is.record_there low, hx.seen still.sees, hy.seen still.sees⟩, typed, fits, fits', owns⟩
/-- What a variable is of is whole. -/
theorem Checking.supposed_fits {objects : List Object} (h : Checking world types s objects) {id : Int} {type : Term} (is : typedBy types id = some type) : Fit world types 0 type := by
  have low := (typedBy_cut is).1
  rw [typedBy, ite_eq_left low] at is
  have := (h.supposed.2 _ _ is).later (types.drop (id - 1).toNat)
  rwa [List.take_append_drop] at this
theorem checked_makes (term type : Value) (state : State) (post : Post) : Calls exported (key% "Checked (Term, Term) -> Checked") [term, type] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Checked" [("term", term), ("type", type)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
/-- What a rule concludes is a judgement, and the checker keeps it. -/
theorem concluded_comes {term type : Term} {x y : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) (hy : Held (s.seen state.objects) type y)
    (typed : Typed world (typedBy types) term type) (fits : Fit world types 0 term) (fits' : Fit world types 0 type) (owns : term.Owns s.names) :
    Calls exported (key% "concluded (Checker, Term, Term) -> Checked") [.object s.checker, x, y] state (Comes world types s state (Judgement world s.names term)) := by
  have is := h.checking
  obtain ⟨steps, budget, depth_, fields, there, is_field⟩ := is.recorded
  obtain ⟨items, items_there, all⟩ := is.judging
  have low := is.inside s.judgements (by simp [Site.owned])
  have inside := is.inside s.checker (by simp [Site.owned])
  have there' : (state.objects ++ [Object.record "Checked" [("term", x), ("type", y)]])[s.checker]? = some (.record "Checker" fields) := by rw [List.getElem?_append_left inside]; exact there
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  straight []
  refine (checked_makes _ _ _ _).mpr ?_
  straight [part_is there', is_field, Site.fields, List.lookup]
  onward checked_list_add (.object state.objects.length) (State.mk _ _ _ _) (by show (state.objects ++ _)[_]? = _; rw [List.getElem?_append_left low]; exact items_there)
  rintro _ _ rfl
  straight [State.listed]
  obtain ⟨grown, now⟩ := is.concluded hx hy typed fits fits' owns items_there
  have since := Since.of (more := []) h grown (by simp [Site.owned]) (List.append_nil _).symm now
  exact ⟨types, since, type, ⟨_, x, y, rfl, is.record_there low, hx.seen since.sees, hy.seen since.sees⟩, typed, fits, fits', owns⟩
rests_on concluded_comes

/-! ### Level parameters of a term's parts -/

theorem Term.Owns.of {names : List String} {term : Term} {parts : List Term} (h : ∀ part ∈ parts, part.Owns names) (is : term.parameters = parts.flatMap Term.parameters) : term.Owns names := fun name among => by
  rw [is] at among; obtain ⟨part, at_, named⟩ := List.mem_flatMap.mp among; exact h part at_ name named
theorem Term.Owns.none {names : List String} {term : Term} (is : term.parameters = []) : term.Owns names := fun name among => by rw [is] at among; cases among
/-- With a value put in, a term names all that it named. -/
theorem Term.parameters_placed {values : List Term} {term : Term} {name : String} (named : name ∈ term.parameters) : ∀ {depth}, name ∈ (term.placed values depth).parameters := by
  induction term with
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => intro depth; simp only [Term.parameters, Term.placed, List.mem_append] at named ⊢; exact named.imp (ih ·) (jh ·)
  | letIn _ _ _ ih jh kh => intro depth; simp only [Term.parameters, Term.placed, List.mem_append] at named ⊢; exact named.imp (·.imp (ih ·) (jh ·)) (kh ·)
  | projection _ _ _ ih => exact ih named
  | sort | constant => intro depth; exact named
  | _ => simp [Term.parameters] at named
theorem Term.Owns.unplaced {names : List String} {values : List Term} {term : Term} {depth : Nat} (h : (term.placed values depth).Owns names) : term.Owns names := fun name named => h name (Term.parameters_placed named)

/-! ### Variables of a term whole and known -/

/-- What is whole with a closed value put for its outermost variable is whole under one more binder. -/
theorem Fit.unplaced {value : Term} {term : Term} : ∀ {depth}, Fit world types depth (term.placed [value] depth) → Fit world types (depth + 1) term := by
  induction term with
  | bound index =>
    intro depth h
    simp only [Term.placed] at h
    show index < depth + 1
    split at h
    · omega
    · split at h
      · next low => simp at low; omega
      · next high => simp only [Fit, List.length_singleton] at h high; omega
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact fun ⟨a, b⟩ => ⟨ih a, jh b⟩
  | letIn _ _ _ ih jh kh => exact fun ⟨a, b, c⟩ => ⟨ih a, jh b, kh c⟩
  | projection _ _ _ ih => exact fun ⟨one, a⟩ => ⟨one, ih a⟩
  | _ => exact fun h => h
theorem Term.Known.later {term : Term} (h : term.Known types) (since : Since world types s objects types' after) : term.Known types' := fun id at_ => by
  obtain ⟨⟨more, rfl⟩, _⟩ := since
  obtain ⟨type, is⟩ := h id at_; exact ⟨type, typedBy_later _ _ is⟩
/-- Putting a value in brings only that one's variables. -/
theorem Term.frees_placed {value : Term} {id : Int} {term : Term} : ∀ {depth}, id ∈ (term.placed [value] depth).frees → id ∈ term.frees ∨ id ∈ value.frees := by
  induction term with
  | bound index =>
    intro depth h
    simp only [Term.placed] at h
    split at h
    · simp [Term.frees] at h
    · split at h
      · next low => right; simp at low; simpa [low] using h
      · simp [Term.frees] at h
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh =>
    intro depth h; simp only [Term.placed, Term.frees, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases ih h with h | h <;> simp [h]
    · rcases jh h with h | h <;> simp [h]
  | letIn _ _ _ ih jh kh =>
    intro depth h; simp only [Term.placed, Term.frees, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · rcases ih h with h | h <;> simp [h]
    · rcases jh h with h | h <;> simp [h]
    · rcases kh h with h | h <;> simp [h]
  | projection _ _ _ ih => exact fun h => ih h
  | _ => exact fun h => .inl h
theorem Term.Known.placed {term value : Term} (h : term.Known types) (is : value.Known types) : (term.placed [value] 0).Known types := fun id at_ => (Term.frees_placed at_).elim (h id) (is id)

/-! ### The rules without premises -/

/-- A variable's record, with the type the checker knows of it. -/
theorem hypothesis_of_comes (depth : Nat) (id : Int) (state : State) (is : Checking world types s state.objects) :
    Calls (checking depth) (key% "hypothesis_of (Checker, int) -> Hypothesis") [.object s.checker, .int id] state (Right fun value after => after = state ∧ (0 < id →
      ∃ type address binder x, typedBy types id = some type ∧ value = .object address ∧ (s.seen state.objects)[address]? = some (.record "Hypothesis" [("binder", .text binder), ("type", x)]) ∧ Held (s.seen state.objects) type x)) := by
  obtain ⟨steps, budget, depth_, fields, there, is_field⟩ := is.recorded
  obtain ⟨⟨items, items_there, count, all⟩, before⟩ := is.supposed
  refine Calls.right (function := function% "hypothesis_of (Checker, int) -> Hypothesis") (by known) (by known) (by rfl) fun depth _ => ?_
  have part := part_is there
  straight [part, is_field, Site.fields, List.lookup]
  have item := fun locals => binder_list_item id (State.mk locals state.globals state.objects state.world) items_there
  refine (item _).ends_so ?_
  rintro value _ ⟨rfl, item⟩
  refine ⟨rfl, fun high => ?_⟩
  obtain ⟨type, address, binder, x, known, rest⟩ := all _ _ (item.2 high)
  exact ⟨type, address, binder, x, by rw [typedBy, ite_eq_left high]; exact known, rest⟩
theorem free_rule_comes (depth : Nat) {id : Int} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) (.free id) x) (known : ∃ type, typedBy types id = some type) :
    Calls (checking depth) (key% "free_rule (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world s.names (.free id))) := by
  obtain ⟨shape, rfl, reads⟩ := hx.sight hide_sees
  have ids : ∀ locals, Calls exported (key% "variable_id (Term) -> int") [x] (State.mk locals state.globals state.objects state.world) (Right fun value after => after = State.mk locals state.globals state.objects state.world ∧ value = .int id) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  refine Calls.right (function := function% "free_rule (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward ids _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward hypothesis_of_comes depth id (State.mk _ _ _ _) h.checking
  rintro _ _ ⟨rfl, means⟩
  obtain ⟨held, first⟩ := _root_.id known
  obtain ⟨type, address, binder, y, is, rfl, there, hy⟩ := means (typedBy_cut first).1
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  ending concluded_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact hy) (.free is) known (h.checking.supposed_fits is) (.none rfl)
  rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
  exact ⟨types1, _, rfl, since1, judged⟩
rests_on free_rule_comes

/-- A sort lies in the next one. -/
theorem sort_concluded {level : Level} {state : State} (h : Stands world types s state.objects) :
    Calls exported (key% "universe (Level) -> Term") [level.held] state (Comes world types s state fun _ => (Held · (.sort level))) :=
  h.makes (universe_made level _) fun sees held => held.seen sees
/-- A text has the literals' text type. -/
theorem quoted_rule_comes (whole : world.Whole) (depth : Nat) {written : String} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) (.quoted written) x) :
    Calls (checking depth) (key% "quoted_rule (Checker, Term) -> Checked") [.object s.checker, x] state (Comes world types s state (Judgement world s.names (.quoted written))) := by
  obtain ⟨steps, budget, depth_, fields⟩ := h.reads
  obtain ⟨address, words, log, items, environment_is, environment, -, -, -, ⟨literals, numbers, quotients, literals_is, -, -, speaks, -, -⟩, -⟩ := h.tells
  have part := part_is (environment _ h.shows)
  refine Calls.right (function := function% "quoted_rule (Checker, Term) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  rcases speaks with ⟨rfl, -⟩ | ⟨record, text, truth, _, yes, no, b, y, n, _, rfl, there, held, -, -, known, -⟩
  · straight [fields, Site.fields, List.lookup, environment_is, part, literals_is, ↓literals_absent.calls]
    exact ⟨refused_never (by rfl), by easily⟩
  straight [fields, Site.fields, List.lookup, environment_is, part, literals_is, ↓(literals_there _).calls, part_is (hide_sees there (by nofun))]
  ending concluded_comes (state := State.mk _ _ _ _) (by exact h) (by exact hx) (by exact held) (.text known) trivial ((whole.literals _ known).anywhere types) (.none rfl)
  rintro value _ ⟨types1, objects1, rfl, since1, judged⟩
  exact ⟨types1, _, rfl, since1, judged⟩
rests_on quoted_rule_comes

/-! ### The rules with premises -/

/-- The parts of a judgement's record, as they are read. -/
theorem Judgement.parts {term : Term} {objects : List Object} {value : Value} (is : Judgement world names term types (s.seen objects) value) :
    ∃ type address x y, value = .object address ∧ (s.seen objects)[address]? = some (.record "Checked" [("term", x), ("type", y)]) ∧ Held (s.seen objects) term x ∧ Held (s.seen objects) type y ∧
      Typed world (typedBy types) term type ∧ Fit world types 0 term ∧ Fit world types 0 type := by
  obtain ⟨type, ⟨address, x, y, rfl, there, hx, hy⟩, typed, fits, fits', -⟩ := is
  exact ⟨type, address, x, y, rfl, there, hx, hy, typed, fits, fits'⟩
/-- The term judged names no level parameter but the declaration's. -/
theorem Judgement.owns {term : Term} {objects : List Object} {value : Value} (is : Judgement world names term types objects value) : term.Owns names := let ⟨_, _, _, _, _, owns⟩ := is; owns
/-- What a judgement's record holds is read alike after the check went on. -/
theorem Judgement.since {term : Term} {objects after : List Object} {value : Value} (is : Judgement world names term types (s.seen objects) value) {types' : List Term} (since : Since world types s objects types' after) : Judgement world names term types' (s.seen after) value := is.seen since since.sees
/-- A function given an argument of its domain. -/
theorem apply_rule_comes (depth : Nat) (less : Below world depth) {function argument : Term} {f a : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (first : Judgement world s.names function types (s.seen state.objects) f) (second : Judgement world s.names argument types (s.seen state.objects) a) :
    Calls (checking depth) (key% "apply_rule (Checker, Checked, Checked) -> Checked") [.object s.checker, f, a] state (Comes world types s state (Judgement world s.names (.apply function argument))) := by
  obtain ⟨type, one, x, y, rfl, there, hx, hy, typed, fits, fits_type⟩ := first.parts
  obtain ⟨given, two, u, v, rfl, there', hu, hv, typed', fits', fits_given⟩ := second.parts
  refine Calls.right (function := function% "apply_rule (Checker, Checked, Checked) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy) fits_type
  rintro z _ ⟨types1, objects1, rfl, since1, result, held1, computes⟩
  obtain ⟨shape, shaped, reads⟩ := held1.sight hide_sees
  have reads_of {address : Nat} {fields : List (String × Value)} (at_ : (s.seen state.objects)[address]? = some (.record "Checked" fields)) {types' : List Term} {objects' : List Object} (since : Since world types s state.objects types' objects') := part_is (hide_sees (since.sees at_ (by nofun)) (by nofun))
  cases result <;> simp only [Shaped] at shaped
  case pi domain body =>
    obtain ⟨binder, d, b, rfl, hd, hb⟩ := shaped
    straight [reads, reads_of there since1, reads_of there' since1, List.lookup]
    onward (less depth (by omega)).equal (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hv.seen since1.sees) (by exact hd) (since1.fits fits_given) computes.2.1
    rintro _ _ ⟨types2, objects2, rfl, since2, alike, rfl, means⟩
    have since := since1.then since2
    straight [↓(inverted _).calls]
    cases alike
    · straight []
      exact ⟨refused_never (by rfl), by easily⟩
    straight [reads_of there since, reads_of there' since, List.lookup]
    onward applied_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by exact hx.seen since.sees) (by exact hu.seen since.sees)
    rintro applied _ ⟨types3, objects3, rfl, since3, held3⟩
    have since' := since.then since3
    straight [reads_of there' since', List.lookup]
    onward instantiated_comes (state := State.mk _ _ _ _) (by exact since3.stands) fits'.closed (by exact hb.seen (since2.then since3).sees) (by exact hu.seen since'.sees)
    rintro result _ ⟨types4, objects4, rfl, since4, held4⟩
    have all := since'.then since4
    straight []
    ending concluded_comes (state := State.mk _ _ _ _) (by exact since4.stands) (by exact held3.seen since4.sees) (by exact held4)
      (.apply (all.typed typed) (((since2.then since3).then since4).onward computes.1) (computes.since ((since2.then since3).then since4)).3 (all.typed typed') ((since3.then since4).later (means rfl))) ⟨all.fits fits, all.fits fits'⟩
      (Fit.placed (values := [_]) (by simpa using all.fits fits') (by simpa using ((since2.then since3).then since4).fits computes.2.2))
      (.of (parts := [_, _]) (by simpa using ⟨first.owns, second.owns⟩) (by simp [Term.parameters]))
    rintro value _ ⟨types5, objects5, rfl, since5, judged⟩
    exact ⟨types5, _, rfl, all.then since5, judged⟩
  all_goals
    first
      | subst shaped
      | obtain ⟨_, _, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, _, rfl, _⟩ := shaped
      | obtain ⟨_, _, rfl, _⟩ := shaped
    straight [reads]
    exact ⟨refused_never (by rfl), by easily⟩
rests_on apply_rule_comes

/-- A function whose body has a type, its variable made the binder's. -/
theorem lambda_rule_comes (depth : Nat) (less : Below world depth) {domain body : Term} {id : Int} {x d v b : Value} (binder : String) {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (hx : Held (s.seen state.objects) (.lambda domain body) x) (hv : Held (s.seen state.objects) (.free id) v) (fresh : Fresh (typedBy types) id domain [body]) (given_type : typedBy types id = some domain)
    (first : Judgement world s.names domain types (s.seen state.objects) d) (second : Judgement world s.names (body.read id) types (s.seen state.objects) b) :
    Calls (checking depth) (key% "lambda_rule (Checker, Term, text, Checked, Term, Checked) -> Checked") [.object s.checker, x, .text binder, d, v, b] state (Comes world types s state (Judgement world s.names (.lambda domain body))) := by
  obtain ⟨sort, one, x1, y1, rfl, there, hx1, hy1, typed, fits, fits_type⟩ := first.parts
  obtain ⟨given, two, x2, y2, rfl, there', hx2, hy2, typed', fits', fits_given⟩ := second.parts
  refine Calls.right (function := function% "lambda_rule (Checker, Term, text, Checked, Term, Checked) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy1) fits_type
  rintro z _ ⟨types1, objects1, rfl, since1, result, held1, computes⟩
  straight []
  onward sort_level_is depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact held1)
  rintro _ _ ⟨rfl, level, rfl, rfl⟩
  obtain ⟨shape, rfl, reads⟩ := (hv.seen since1.sees).sight hide_sees
  have ids : ∀ locals, Calls exported (key% "variable_id (Term) -> int") [v] (State.mk locals state.globals objects1 state.world) (Right fun value after => after = State.mk locals state.globals objects1 state.world ∧ value = .int id) := fun locals => by
    refine Calls.plainly (function := _) (by known) (by rfl) ?_
    straight [reads]
  have body_type := part_is (hide_sees (since1.sees there' (by nofun)) (by nofun))
  straight [part_is (hide_sees (since1.sees there (by nofun)) (by nofun)), body_type, List.lookup]
  onward ids _
  rintro _ _ ⟨rfl, rfl⟩
  straight []
  onward Stands.makes (state := State.mk _ _ _ _) (holds := fun objects value => Held objects (given.enclosed id false 0) value) (by exact since1.stands) (abstracted_is id _ (by exact hy2.seen since1.sees)) fun sees held => held.seen sees
  rintro closed _ ⟨types2, objects2, rfl, since2, held2⟩
  have since := since1.then since2
  straight []
  onward Stands.makes (state := State.mk _ _ _ _) (holds := fun objects value => Held objects (.pi domain (given.enclosed id false 0)) value) (by exact since2.stands) (pi_made binder _ (by exact hx1.seen since.sees) (by exact held2)) fun sees held => held.seen sees
  rintro made _ ⟨types3, objects3, rfl, since3, held3⟩
  have all := since.then since3
  straight []
  ending concluded_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact hx.seen all.sees) (by exact held3)
    (.lambda (all.typed typed) ((since2.then since3).onward computes.1) (fresh.later all.extends) ((Hypotheses.with_known (all.extends given_type)).symm ▸ all.typed typed')) ⟨all.fits fits, all.fits fits'.unplaced⟩ ⟨all.fits fits, all.fits (Fit.enclosed id false fits_given)⟩
    (.of (parts := [_, _]) (by simpa using ⟨first.owns, second.owns.unplaced⟩) (by simp [Term.parameters]))
  rintro value _ ⟨types4, objects4, rfl, since4, judged⟩
  exact ⟨types4, _, rfl, all.then since4, judged⟩
rests_on lambda_rule_comes
theorem imax_level_is (left right : Level) : ∃ level : Level, Gives exported (key% "imax_level (Level, Level) -> Level") [left.held, right.held] level.held ∧ level.Same (.imax left right) := by
  obtain ⟨a, ha, one⟩ := simplified_is left; obtain ⟨b, hb, other⟩ := simplified_is right
  obtain ⟨level, is, same⟩ := imax_decided_is a b
  exact ⟨level, by word_does [↓ha.calls, ↓hb.calls, ↓is.calls], fun given => by rw [same given]; simp only [Level.value, one given, other given]⟩
/-- A function type lies at the level its domain and its result give. -/
theorem pi_rule_comes (depth : Nat) (less : Below world depth) {domain body : Term} {id : Int} {x d b : Value} {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (hx : Held (s.seen state.objects) (.pi domain body) x) (fresh : Fresh (typedBy types) id domain [body]) (given_type : typedBy types id = some domain)
    (first : Judgement world s.names domain types (s.seen state.objects) d) (second : Judgement world s.names (body.read id) types (s.seen state.objects) b) :
    Calls (checking depth) (key% "pi_rule (Checker, Term, Checked, Checked) -> Checked") [.object s.checker, x, d, b] state (Comes world types s state (Judgement world s.names (.pi domain body))) := by
  obtain ⟨sort, one, x1, y1, rfl, there, hx1, hy1, typed, fits, fits_type⟩ := first.parts
  obtain ⟨given, two, x2, y2, rfl, there', hx2, hy2, typed', fits', fits_given⟩ := second.parts
  refine Calls.right (function := function% "pi_rule (Checker, Term, Checked, Checked) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy1) fits_type
  rintro z _ ⟨types1, objects1, rfl, since1, result, held1, computes⟩
  straight []
  onward sort_level_is depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact held1)
  rintro _ _ ⟨rfl, level, rfl, rfl⟩
  straight [part_is (hide_sees (since1.sees there' (by nofun)) (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hy2.seen since1.sees) (since1.fits fits_given)
  rintro z' _ ⟨types2, objects2, rfl, since2, result', held2, computes'⟩
  straight []
  onward sort_level_is depth (state := State.mk _ _ _ _) (by exact since2.stands) (by exact held2)
  rintro _ _ ⟨rfl, level', rfl, rfl⟩
  have since := since1.then since2
  obtain ⟨larger, gives, same⟩ := imax_level_is level level'
  straight [↓gives.calls]
  onward sort_concluded (level := larger) (state := State.mk _ _ _ _) (by exact since2.stands)
  rintro made _ ⟨types3, objects3, rfl, since3, held3⟩
  have all := since.then since3
  straight []
  ending concluded_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact hx.seen all.sees) (by exact held3)
    (.pi (all.typed typed) ((since2.then since3).onward computes.1) (fresh.later all.extends) ((Hypotheses.with_known (all.extends given_type)).symm ▸ all.typed typed') ((Hypotheses.with_known (all.extends given_type)).symm ▸ since3.onward computes'.1) same) ⟨all.fits fits, all.fits fits'.unplaced⟩ trivial
    (.of (parts := [_, _]) (by simpa using ⟨first.owns, second.owns.unplaced⟩) (by simp [Term.parameters]))
  rintro value _ ⟨types4, objects4, rfl, since4, judged⟩
  exact ⟨types4, _, rfl, all.then since4, judged⟩
rests_on pi_rule_comes
/-- A let has the type of its body with the value put in, where the value has the declared type. -/
theorem let_rule_comes (depth : Nat) (less : Below world depth) {type value body : Term} {x a b c : Value} (binder : String) {state : State} (h : Stands world types s state.objects) (shares : state.globals = s.shared)
    (hx : Held (s.seen state.objects) (.letIn type value body) x) (first : Judgement world s.names type types (s.seen state.objects) a) (second : Judgement world s.names value types (s.seen state.objects) b)
    (third : Judgement world s.names (body.placed [value] 0) types (s.seen state.objects) c) :
    Calls (checking depth) (key% "let_rule (Checker, Term, text, Checked, Checked, Checked) -> Checked") [.object s.checker, x, .text binder, a, b, c] state (Comes world types s state (Judgement world s.names (.letIn type value body))) := by
  obtain ⟨sort, one, x1, y1, rfl, there1, hx1, hy1, typed1, fits1, fits_sort⟩ := first.parts
  obtain ⟨given, two, x2, y2, rfl, there2, hx2, hy2, typed2, fits2, fits_given⟩ := second.parts
  obtain ⟨result, three, x3, y3, rfl, there3, hx3, hy3, typed3, fits3, fits_result⟩ := third.parts
  refine Calls.right (function := function% "let_rule (Checker, Term, text, Checked, Checked, Checked) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight [part_is (hide_sees there1 (by nofun)), List.lookup]
  onward (less depth (by omega)).computed (state := State.mk _ _ _ _) (by exact h) (by exact shares) (by exact hy1) fits_sort
  rintro z _ ⟨types1, objects1, rfl, since1, sorted, held1, computes⟩
  straight []
  onward sort_level_is depth (state := State.mk _ _ _ _) (by exact since1.stands) (by exact held1)
  rintro _ _ ⟨rfl, level, rfl, rfl⟩
  straight [part_is (hide_sees (since1.sees there1 (by nofun)) (by nofun)), part_is (hide_sees (since1.sees there2 (by nofun)) (by nofun)), List.lookup]
  onward (less depth (by omega)).equal (state := State.mk _ _ _ _) (by exact since1.stands) (by exact shares) (by exact hy2.seen since1.sees) (by exact hx1.seen since1.sees) (since1.fits fits_given) (since1.fits fits1)
  rintro _ _ ⟨types2, objects2, rfl, since2, alike, rfl, means⟩
  have since := since1.then since2
  straight [↓(inverted _).calls]
  cases alike
  · straight []
    exact ⟨refused_never (by rfl), by easily⟩
  straight [part_is (hide_sees (since.sees there3 (by nofun)) (by nofun)), List.lookup]
  ending concluded_comes (state := State.mk _ _ _ _) (by exact since2.stands) (by exact hx.seen since.sees) (by exact hy3.seen since.sees)
    (.letIn (since.typed typed1) (since2.onward computes.1) (since.typed typed2) (means rfl) (since.typed typed3)) ⟨since.fits fits1, since.fits fits2, since.fits fits3.unplaced⟩ (since.fits fits_result)
    (.of (parts := [_, _, _]) (by simpa using ⟨first.owns, second.owns, third.owns.unplaced⟩) (by simp [Term.parameters]))
  rintro value _ ⟨types3, objects3, rfl, since3, judged⟩
  exact ⟨types3, _, rfl, since.then since3, judged⟩
rests_on let_rule_comes
/-- Each parameter a level names is the declaration's, or the checker refuses. -/
theorem levels_declared_comes (depth : Nat) {level : Level} {state : State} (h : Stands world types s state.objects) :
    Calls (checking depth) (key% "levels_declared (Checker, Level) -> ø") [.object s.checker, level.held] state (Comes world types s state fun _ _ _ => ∀ name ∈ level.parameters, name ∈ s.names) := by
  have walks (value : Value) : Gives exported (key% "walked (list<text>) -> list<text>") [value] value := by word_does []
  refine Calls.right (function := function% "levels_declared (Checker, Level) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward level_parameters_is level _ _
  rintro _ _ ⟨names, ⟨more, list, rfl, rfl, high, there⟩, covers⟩
  have since := h.beside more
  obtain ⟨steps, budget, depth_, fields⟩ := since.stands.reads
  have known := since.stands.levels
  straight [↓(walks _).calls]
  refine (text_list_count _ (by exact there) _).mpr ?_
  refine ⟨_, rfl, Meets.times (fun done now => now.read (variable% "held·" ∈ "levels_declared (Checker, Level) -> ø") = some (.object list) ∧ now.read (variable% "c" ∈ "levels_declared (Checker, Level) -> ø") = some (.object s.checker) ∧ now.globals = state.globals ∧ now.world = state.world ∧
    now.objects = state.objects ++ more ∧ ∀ name ∈ names.take done, name ∈ s.names) (names.map Value.text).length rfl ?_ ⟨by reads, by reads, rfl, rfl, rfl, by simp⟩ ?_⟩
  · rintro done ⟨locals, _, _, _⟩ within ⟨held_is, c_is, rfl, rfl, rfl, owned⟩
    turning [held_is, c_is]
    onward text_list_item _ _ (by exact there)
    rintro item _ ⟨rfl, -, item_at⟩
    have item_at := item_at (by omega)
    rw [show ((done : Int) + 1 - 1).toNat = done by omega, List.getElem?_map] at item_at
    obtain ⟨name, name_at, rfl⟩ := Option.map_eq_some_iff.mp item_at
    turning [held_is, c_is, fields, Site.fields, List.lookup]
    refine (text_contained (names := s.names) name _ (by exact known.seen hide_sees) _).mpr ?_
    turning [↓(inverted _).calls, held_is, c_is]
    refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun listed => ?_⟩
    refine ⟨fun other among => ?_, rfl⟩
    rw [List.take_succ, name_at] at among
    rcases List.mem_append.mp among with old | new
    · exact owned other old
    · obtain rfl : other = name := by simpa using new
      simpa using listed
  · rintro ⟨locals, _, _, _⟩ ⟨held_is, c_is, rfl, rfl, rfl, owned⟩
    turning []
    exact ⟨⟨types, since⟩, fun name among => owned name (by rw [List.length_map, List.take_length]; exact covers name among)⟩
rests_on levels_declared_comes
/-- A sort lies in the next one. -/
theorem sort_rule_comes (depth : Nat) {level : Level} {state : State} (h : Stands world types s state.objects) :
    Calls (checking depth) (key% "sort_rule (Checker, Level) -> Checked") [.object s.checker, level.held] state (Comes world types s state (Judgement world s.names (.sort level))) := by
  refine Calls.right (function := function% "sort_rule (Checker, Level) -> Checked") (by known) (by known) (by rfl) fun depth _ => ?_
  straight []
  onward levels_declared_comes depth (state := State.mk _ _ _ _) (by exact h)
  rintro _ _ ⟨types1, objects1, rfl, since1, owned⟩
  straight []
  onward sort_concluded (level := level) (state := State.mk _ _ _ _) (by exact since1.stands)
  rintro made _ ⟨types2, objects2, rfl, since2, held2⟩
  straight []
  onward sort_concluded (level := .successor level) (state := State.mk _ _ _ _) (by exact since2.stands)
  rintro made' _ ⟨types3, objects3, rfl, since3, held3⟩
  have all := (since1.then since2).then since3
  straight []
  ending concluded_comes (state := State.mk _ _ _ _) (by exact since3.stands) (by exact held2.seen since3.sees) (by exact held3) .sort trivial trivial owned
  rintro value _ ⟨types4, objects4, rfl, since4, judged⟩
  exact ⟨types4, _, rfl, all.then since4, judged⟩
rests_on sort_rule_comes
end Language.Kernel
