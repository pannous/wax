/- What a check of the kernel starts from and leaves, said once for all its functions: its keepings are good, its environment tells of the world, and what is held is the calculus's. -/
import tells
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem Items.seen {objects others : List Object} {items : List Value} {value : Value} (h : Items objects items value) (sees : Sees objects others) : Items others items value := by
  obtain ⟨address, is, there⟩ := h; exact ⟨address, is, sees there (by nofun)⟩
/-- What stands when a function of the checker is asked: the checker keeps to the rules, and its environment tells of the world. -/
structure Stands (world : World) (types : List Term) (s : Site) (objects : List Object) : Prop where
  checking : Checking world types s objects
  tells : Tells world s.outside (s.seen objects) s.environment
  rows : ∃ rows, s.shared.lookup (shared% "TEXT_ROWS" ∈ "row_step (Checker, text, list<Term>) -> Term?") = some rows ∧ TextRows (s.seen objects) rows
  constants : Constants (s.seen objects) s.shared
  /-- the names of the declaration's level parameters -/
  levels : Items (s.seen objects) (s.names.map .text) s.levels
/-- Between these objects and those after a check went on: new variables may have been made, what does not change is as it was, and all stands again. -/
structure Since (world : World) (types : List Term) (s : Site) (objects : List Object) (types' : List Term) (after : List Object) : Prop where
  more : ∃ more, types' = types ++ more
  sees : Sees (s.seen objects) (s.seen after)
  stands : Stands world types' s after
variable {world : World} {types types' : List Term} {s : Site} {objects after : List Object}
theorem Since.here (h : Stands world types s objects) : Since world types s objects types objects := ⟨⟨[], by simp⟩, fun there _ => there, h⟩
theorem Since.then {types'' : List Term} {last : List Object} (first : Since world types s objects types' after) (next : Since world types' s after types'' last) : Since world types s objects types'' last := by
  obtain ⟨⟨more, rfl⟩, sees, _⟩ := first
  obtain ⟨⟨more', rfl⟩, sees', stands⟩ := next
  exact ⟨⟨more ++ more', by simp⟩, sees.then sees', stands⟩
theorem Since.of {state next : State} {places : List Nat} {more : List Term} (h : Stands world types s state.objects) (grown : Grown state next places) (among : ∀ address ∈ places, address ∈ s.owned) (is : types' = types ++ more) (checking : Checking world types' s next.objects) :
    Since world types s state.objects types' next.objects :=
  have sees : Sees (s.seen state.objects) (s.seen next.objects) := grown.sees (own := s.own) fun address at_ => s.own_is.mpr (among _ at_)
  ⟨⟨more, is⟩, sees, ⟨checking, h.tells.seen sees, let ⟨rows, is, there⟩ := h.rows; ⟨rows, is, there.seen sees⟩, h.constants.seen sees, h.levels.seen sees⟩⟩
theorem Stands.shows (h : Stands world types s objects) : Shows s.outside (s.seen objects) objects := ⟨hide_sees, h.checking.naming.2⟩
/-- New objects beside leave all as it stands. -/
theorem Stands.beside (h : Stands world types s objects) (more : List Object) : Since world types s objects types (objects ++ more) :=
  .of (state := ⟨[], [], objects, {}⟩) (next := ⟨[], [], objects ++ more, {}⟩) (places := []) (more := []) h (.more _ _) (by simp) (by simp) (h.checking.beside (state := ⟨[], [], objects, {}⟩) (after := ⟨[], [], objects ++ more, {}⟩) (.more _ _))
theorem Since.later (h : Since world types s objects types' after) {of result : Term} (is : Equal world (typedBy types) of result) : Equal world (typedBy types') of result := by
  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact is.later (typedBy_later _ _)
theorem Since.onward (h : Since world types s objects types' after) {of result : Term} (is : Becomes world (typedBy types) of result) : Becomes world (typedBy types') of result := by
  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact is.later (typedBy_later _ _)
theorem Since.extends {types' : List Term} {objects after : List Object} (since : Since world types s objects types' after) : Later (typedBy types) (typedBy types') := by obtain ⟨⟨more, rfl⟩, _⟩ := since; exact typedBy_later _ _
theorem Since.typed (h : Since world types s objects types' after) {term type : Term} (is : Typed world (typedBy types) term type) : Typed world (typedBy types') term type := by
  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact is.later (typedBy_later _ _)
theorem Since.fits (h : Since world types s objects types' after) {term : Term} {depth : Nat} (is : Fit world types depth term) : Fit world types' depth term := by
  obtain ⟨⟨more, rfl⟩, _⟩ := h; exact is.later _
theorem Computes.since {of result : Term} (is : Computes world types of result) (h : Since world types s objects types' after) : Computes world types' of result := ⟨h.onward is.1, h.fits is.2, let ⟨⟨_, more⟩, _, _⟩ := h; more ▸ is.3.later (typedBy_later _ _), is.4⟩
theorem Computes.then {one next other : Term} (first : Computes world types one next) (last : Computes world types next other) : Computes world types one other := ⟨.past first.3 first.1 last.1, last.2, last.3.then first.3, fun idle => by obtain rfl := first.4 idle; exact last.4 idle⟩
/-- What a term turns into on the way: as `Computes`, though a variable may turn into the case it equals. -/
structure Becoming (world : World) (types : List Term) (of result : Term) : Prop where
  becomes : Becomes world (typedBy types) of result
  fits : Fit world types 0 result
  within : result.Within (typedBy types) of
theorem Computes.becoming {of result : Term} (is : Computes world types of result) : Becoming world types of result := ⟨is.1, is.2, is.3⟩
theorem Becoming.since {of result : Term} (is : Becoming world types of result) (h : Since world types s objects types' after) : Becoming world types' of result := ⟨h.onward is.1, h.fits is.2, let ⟨⟨_, more⟩, _, _⟩ := h; more ▸ is.3.later (typedBy_later _ _)⟩
theorem Computes.then_becoming {one next other : Term} (first : Computes world types one next) (last : Becoming world types next other) : Becoming world types one other := ⟨.past first.3 first.1 last.1, last.2, last.3.then first.3⟩
/-- What the computed term is equal to, the term is. -/
theorem Computes.equals {one next other : Term} (first : Computes world types one next) (is : Equal world (typedBy types) next other) : Equal world (typedBy types) one other := .computed first.3 first.1 is
theorem Computes.equaled {one next other : Term} (last : Computes world types other next) (is : Equal world (typedBy types) one next) : Equal world (typedBy types) one other := .turned (.computed last.3 last.1 (.turned is))
theorem Term.Within.applied {hypotheses : Hypotheses} {one other : Term} {given : List Term} (h : one.Within hypotheses other) : (one.applied given).Within hypotheses (other.applied given) :=
  Inside.applied.mpr ⟨h.of_part fun _ at_ => frees_applied.mpr (.inl at_), fun value among _ at_ => .named (frees_applied.mpr (.inr ⟨value, among, at_⟩))⟩
/-- All that is made of what the term reaches, the arguments it is applied to among it. -/
theorem Term.Within.arguments {hypotheses : Hypotheses} {function : Term} {given : List Term} : ∀ value ∈ given, value.Within hypotheses (function.applied given) := (Inside.applied.mp Term.Within.here).2
theorem Computes.here {term : Term} (fits : Fit world types 0 term) : Computes world types term term := ⟨.here _, fits, .here, fun _ => rfl⟩

/-- What a function of the checker comes to: all stands again, and this holds of its value among the types known then. -/
def Comes (world : World) (types : List Term) (s : Site) (state : State) (gives : List Term → List Object → Value → Prop) : Post := Right fun value after =>
  ∃ types' objects', after = { state with objects := objects' } ∧ Since world types s state.objects types' objects' ∧ gives types' (s.seen objects') value
/-- The value is a term that this one computes to. -/
def Result (world : World) (of : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ result, Held objects result value ∧ Computes world types of result
/-- The same, or nothing. -/
def Perhaps (gives : List Term → List Object → Value → Prop) (types : List Term) (objects : List Object) (value : Value) : Prop := value = .nothing ∨ (∃ address, value = .object address) ∧ gives types objects value

/-- A maker of something new, asked where the checker stands: it sees none of what changes. -/
theorem Stands.makes {key : String} {values : List Value} {state : State} {holds : List Object → Value → Prop} (h : Stands world types s state.objects) (makes : Calls exported key values (state.hiding s.own) (New (state.hiding s.own) holds))
    (seen : ∀ {objects others value}, Sees objects others → holds objects value → holds others value) : Calls exported key values state (Comes world types s state fun _ => holds) := by
  refine (Calls.among makes seen fun address own => h.checking.inside address (s.own_is.mp own)).then ?_
  rintro _ _ ⟨value, more, rfl, rfl, is⟩
  exact ⟨types, _, rfl, h.beside more, is⟩
theorem Held.address {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : ∃ address, value = .object address := by
  obtain ⟨address, _, _, rfl, _⟩ := Held.is.mp h; exact ⟨address, rfl⟩
theorem stepped_comes (depth : Nat) {state : State} (h : Stands world types s state.objects) :
    Calls (checking depth) (key% "stepped (Checker) -> ø") [.object s.checker] state (Comes world types s state fun _ _ _ => True) := by
  refine (stepped_is depth state h.checking).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) after given <;> first | exact given.elim | trivial | skip
  obtain ⟨grown, next⟩ := given
  refine ⟨types, after.objects, ?_, .of (more := []) h grown (by simp [Site.owned]) (by simp) next, trivial⟩
  obtain ⟨_, _, _, _⟩ := after
  obtain ⟨rfl, rfl, rfl, _⟩ := grown
  rfl
/-- Terms applied where the checker stands. -/
theorem apply_comes {function : Term} {values : List Term} {f list : Value} {state : State} (h : Stands world types s state.objects) (hf : Held (s.seen state.objects) function f) (hv : AllHeld (s.seen state.objects) values list) :
    Calls exported (key% "apply_all (Term, list<Term>) -> Term") [f, list] state (Comes world types s state fun _ => (Held · (function.applied values))) :=
  h.makes (apply_all_is (state.hiding s.own) hf hv) fun sees held => held.seen sees
theorem levels_comes {names : List String} {levels : List Level} {term : Term} {x n l : Value} {state : State} (h : Stands world types s state.objects) (long : levels.length = names.length) (hx : Held (s.seen state.objects) term x)
    (hn : Items (s.seen state.objects) (names.map .text) n) (hl : Items (s.seen state.objects) (levels.map Level.held) l) :
    Calls exported (key% "with_levels (Term, list<text>, list<Level>) -> Term") [x, n, l] state (Comes world types s state fun _ => (Held · (term.given names levels))) :=
  h.makes (with_levels_is (Nat.le_of_eq long.symm) term x (state.hiding s.own) hx hn hl) fun sees held => held.seen sees
theorem beta_comes {function : Term} {values : List Term} {f list : Value} {state : State} (h : Stands world types s state.objects) (closed : ∀ value ∈ values, value.loose = 0) (hf : Held (s.seen state.objects) function f) (hv : AllHeld (s.seen state.objects) values list) :
    Calls exported (key% "beta (Term, list<Term>) -> Term") [f, list] state (Comes world types s state fun _ => (Held · (function.given_all values))) :=
  h.makes (beta_is (state.hiding s.own) closed hf hv) fun sees held => held.seen sees
theorem instantiated_comes {body value : Term} {b v : Value} {state : State} (h : Stands world types s state.objects) (closed : value.loose = 0) (hb : Held (s.seen state.objects) body b) (hv : Held (s.seen state.objects) value v) :
    Calls exported (key% "instantiated (Term, Term) -> Term") [b, v] state (Comes world types s state fun _ => (Held · (body.placed [value] 0))) :=
  h.makes (instantiated_is (state.hiding s.own) closed hb hv) fun sees held => held.seen sees

/-- An application's arguments, in a list of their own. -/
theorem arguments_comes {term : Term} {x : Value} {state : State} (h : Stands world types s state.objects) (hx : Held (s.seen state.objects) term x) :
    Calls exported (key% "arguments (Term) -> list<Term>") [x] state (Comes world types s state fun _ objects value => AllHeld objects term.arguments value) := by
  refine (arguments_is term x state hide_sees hx).then ?_
  rintro (_ | _ | _ | _ | _ | _ | _ | _) _ given <;> first | exact given.elim | trivial | skip
  obtain ⟨items, ⟨more, address, rfl, rfl, high, there⟩, long, each⟩ := given
  have since := h.beside more
  refine ⟨types, _, rfl, since, address, items, rfl, ?_, long, fun place term is => let ⟨item, at_, held⟩ := each place term is; ⟨item, at_, held.seen since.sees⟩⟩
  have : s.own address = false := by
    by_cases owned : s.own address = true
    · exact absurd (h.checking.inside _ (s.own_is.mp owned)) (by omega)
    · simpa using owned
  simpa [Site.seen, hide, there] using this

/-- What is declared is whole: it has no variable of its own, and each constant in it as many levels as that one's declaration. -/
structure World.Whole (world : World) : Prop where
  /-- no declaration has the id 0, which a term that is no constant has -/
  unnamed : world.declared 0 = none
  types : ∀ id declared, world.declared id = some declared → Fit world [] 0 declared.type
  values : ∀ id declared value, world.declared id = some declared → declared.kind = .value value → Fit world [] 0 value
  rules : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∀ rule ∈ facts.rules, Fit world [] 0 rule
  /-- a recursor's type is declared, and each of its cases takes as many levels as it -/
  cases : ∀ id declared facts, world.declared id = some declared → declared.kind = .recursor facts → ∃ owner, world.declared facts.of = some owner ∧ ∀ case ∈ facts.cases, case ≠ 0 ∧ ∀ made, world.declared case = some made → made.levels.length = owner.levels.length
  /-- the recursor of a type of one case has that case -/
  singles : ∀ id declared facts single, world.declared id = some declared → declared.kind = .recursor facts → world.single facts.of = some single → facts.cases = [single.case] ∧ facts.fields = [single.fields] ∧ facts.indices = 0
  /-- a case declared of a type of one case is that one -/
  made : ∀ id declared of fields single, world.declared id = some declared → declared.kind = .case of fields → world.single of = some single → single.case = id ∧ single.fields = fields
  /-- a type whose values are no more than their fields is alone in its block and has one case and no index -/
  plain : ∀ id block, world.block id = some block → block.plain = true → ∃ family case, block.families = [family] ∧ family.indices = 0 ∧ family.cases = [case]
  truths : ∀ yes no, world.truths = some (yes, no) → Fit world [] 0 yes ∧ Fit world [] 0 no
  counting : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.number, counting.zero, counting.successor, counting.yes, counting.no], Fit world [] 0 term
  signs : ∀ natural negative, world.signs = some (natural, negative) → Fit world [] 0 natural ∧ Fit world [] 0 negative
  /-- a type of one case is declared, and its case's type speaks of as many levels as it -/
  structures : ∀ id single, world.single id = some single → Fit world [] 0 single.type ∧ ∃ declared, world.declared id = some declared ∧ declared.levels.length = single.levels.length
  /-- the type of a text -/
  literals : ∀ type, world.text = some type → Fit world [] 0 type
  /-- zero and successor are declared, and take no levels -/
  bare : ∀ counting, world.counting = some counting → ∀ term ∈ [counting.zero, counting.successor], ∃ id declared, term = .constant id [] ∧ id ≠ 0 ∧ world.declared id = some declared ∧ declared.levels = []
  /-- a type of a block and its cases are declared, of as many levels -/
  families : ∀ id block family case, world.block id = some block → family ∈ block.families → family.id = id → case ∈ family.cases → ∃ owner made, world.declared id = some owner ∧ world.declared case.id = some made ∧ made.levels.length = owner.levels.length
theorem World.Whole.no_variables (whole : world.Whole) : world.Bare where
  types := fun _ _ is => (whole.types _ _ is).names_none
  structures := fun _ _ is => (whole.structures _ _ is).1.names_none
  literals := fun _ is => (whole.literals _ is).names_none
  counting := fun _ is => (whole.counting _ is _ (by simp)).names_none
theorem Fit.anywhere {term : Term} {depth : Nat} (h : Fit world [] depth term) (types : List Term) : Fit world types depth term := h.later types

/-- What `type_of` comes to: the type the rules give the term. -/
def Types (world : World) (of : Term) (types : List Term) (objects : List Object) (value : Value) : Prop := ∃ type, Held objects type value ∧ Typed world (typedBy types) of type ∧ Fit world types 0 type
/-- What `equal` comes to: yes only where the rules make the two equal. -/
def Equals (world : World) (one other : Term) (types : List Term) (_ : List Object) (value : Value) : Prop := ∃ alike, value = .truth alike ∧ (alike = true → Equal world (typedBy types) one other)
/-- What the checker's functions come to, `depth` calls deep. -/
structure Kernel (world : World) (depth : Nat) : Prop where
  computed : ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "computed (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Result world term))
  typed : ∀ {types : List Term} {s : Site} {state : State} {term : Term} {x : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) term x → Fit world types 0 term →
    Calls (checking depth) (key% "type_of (Checker, Term) -> Term") [.object s.checker, x] state (Comes world types s state (Types world term))
  equal : ∀ {types : List Term} {s : Site} {state : State} {one other : Term} {x y : Value}, Stands world types s state.objects → state.globals = s.shared → Held (s.seen state.objects) one x → Held (s.seen state.objects) other y → Fit world types 0 one → Fit world types 0 other →
    Calls (checking depth) (key% "equal (Checker, Term, Term) -> bool") [.object s.checker, x, y] state (Comes world types s state (Equals world one other))
/-- What less deep calls come to. -/
abbrev Below (world : World) (depth : Nat) : Prop := ∀ less, less < depth → Kernel world less
theorem Below.under {depth less : Nat} (h : Below world depth) (is : less ≤ depth) : Below world less := fun one low => h one (by omega)
end Language.Kernel
