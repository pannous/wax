/- Levels put for the parameters of a level and of a term: `level_with` and `with_levels`. -/
import levels_lists
import placed
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

theorem constant_made {levels : List Level} {list : Value} (id : Int) (name : String) (state : State) (there : Items state.objects (levels.map Level.held) list) :
    Makes (key% "constant (int, text, list<Level>) -> Term") [.int id, .text name, list] state (.constant id levels) := by
  have tag : Gives exported (key% "CONSTANT_HASH () -> int") [] (.int 14) := by word_does []
  let sums (done : Nat) : Int := (levels.take done).foldl (fun running level => mixed running level.hash) (mixed 14 id)
  have folded (now : State) (same : now.objects = state.objects) := folded_levels (state := now) (key := key% "λ (fn λ, int, Level) -> int" ∈ "constant (int, text, list<Level>) -> Term") (held := []) (fun done => .int (sums done)) (same ▸ there) (fun done within now post same => by
    refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
    have next : sums (done + 1) = mixed (sums done) levels[done].hash := by simp only [sums]; rw [List.take_succ_eq_append_getElem within, List.foldl_append]; rfl
    rw [next]
    body_does [↓(level_hashed _).calls, ↓(mixes _ _).calls])
  have opens (now : State) (same : now.objects = state.objects) := any_level (state := now) (test := key% "level_open (Level) -> bool") (held := []) Level.isOpen (same ▸ there) (fun level _ _ now post _ => (level_open_is level).calls now post)
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls]
  refine (folded _ (by rfl) _).mpr ?_
  body_does
  refine (opens _ (by rfl) _).mpr ?_
  body_does
  obtain ⟨address, list_is, there⟩ := there
  subst list_is
  makes made (.constant id levels) rfl rfl (by simp [Term.holdsParameter]) ⟨_, _, rfl, there⟩

/-! ### Levels for a level's parameters -/

/-- The level with these levels put for the parameters of these names, each name's first. -/
def Level.given (names : List String) (levels : List Level) : Level → Level
  | .zero => .zero
  | .successor of => .successor (of.given names levels)
  | .max left right => .max (left.given names levels) (right.given names levels)
  | .imax left right => .imax (left.given names levels) (right.given names levels)
  | .parameter name => if name ∈ names then (levels[names.idxOf name]?).getD (.parameter name) else .parameter name
theorem Level.given_closed {names : List String} {levels : List Level} {level : Level} (h : level.isOpen = false) : level.given names levels = level := by
  induction level with
  | zero => rfl
  | successor of ih => simp only [Level.given]; rw [ih h]
  | max left right ih jh | imax left right ih jh => simp only [Level.isOpen, Bool.or_eq_false_iff] at h; simp only [Level.given]; rw [ih h.1, jh h.2]
  | parameter name => simp [Level.isOpen] at h

macro "place_of% " name:str : term => `(variable% $name ∈ "index_of (list<text>, text) -> position")
/-- The place of a text among these, counted from 1, or 0. -/
theorem text_placed {names : List String} {list : Value} {state : State} (name : String) (there : Items state.objects (names.map .text) list) (post : Post) :
    Calls exported (key% "index_of (list<text>, text) -> position") [list, .text name] state post ↔ post (.value (.int (if name ∈ names then names.idxOf name + 1 else 0))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does [↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine (count_texts _ _ _ there _ (by rfl) _).mpr ?_
  body_does [↓(added _ _).calls, ↓(subtracted _ _).calls]
  generalize ends : (Post.onValue _ _ : Post) = post
  refine Meets.each (fun done now => name ∉ names.take done ∧ now.read (place_of% "xs") = some list ∧ now.read (place_of% "item") = some (.text name) ∧ now.read (place_of% "first·") = some (.int 1) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) names.length rfl ?_ ⟨by simp, by reads, by reads, by reads, rfl, rfl, rfl⟩ ?_
  · rintro done now within ⟨before, xs_is, item_is, first_is, globals, world, objects⟩
    have there : Items now.objects (names.map .text) list := by rw [objects]; exact there
    round_does [xs_is, item_is, first_is, ↓(added _ _).calls, ↓(subtracted _ _).calls, ↓on_round, ↓on_round_given]
    rw [show (1 : Int) + (done + 1) - 1 = done + 1 by omega]
    refine (pick_text _ _ _ there done (.text names[done]) (by simp [List.getElem?_eq_getElem within]) _ (by rfl) _).mpr ?_
    round_does [xs_is, item_is, first_is, ↓(same_texts _ _).calls, ↓on_round, ↓on_round_given]
    refine ⟨fun same => ?_, fun differs => ?_⟩
    · subst ends
      have first : names.idxOf name = done := by
        have : (names.take done ++ names.drop done).idxOf name = done := by
          rw [List.idxOf_append, ite_eq_right before, List.drop_eq_getElem_cons within, same, List.idxOf_cons_self, List.length_take]; omega
        rwa [List.take_append_drop] at this
      round_does [show name ∈ names from same ▸ List.getElem_mem within, first, globals, world, objects]
    · have more : ¬ name ∈ names.take (done + 1) := by
        rw [List.take_succ_eq_append_getElem within, List.mem_append, List.mem_singleton]
        exact fun is => is.elim before (differs ·.symm)
      round_does [xs_is, item_is, first_is, globals, world, objects, limitOf, more]
  · rintro now ⟨before, xs_is, item_is, first_is, globals, world, objects⟩
    subst ends
    rw [List.take_length] at before
    round_does [before, globals, world, objects]

theorem level_with_there : exported.function (key% "level_with (Level, list<text>, list<Level>) -> Level") = some (function% "level_with (Level, list<text>, list<Level>) -> Level") := by known
/-- `level_with` puts the levels for the parameters, where there is a level for each name. -/
theorem level_with_is {names : List String} {levels : List Level} {n l : Value} (whole : names.length ≤ levels.length) (level : Level) (state : State) (hn : Items state.objects (names.map .text) n) (hl : Items state.objects (levels.map Level.held) l) (post : Post) :
    Calls exported (key% "level_with (Level, list<text>, list<Level>) -> Level") [level.held, n, l] state post ↔ post (.value (level.given names levels).held) state := by
  induction level generalizing state post with
  | zero => refine Calls.gives (.of_does level_with_there rfl ?_) post; body_does [Level.held, Level.given]
  | successor of ih => refine Calls.gives (.of_does level_with_there rfl ?_) post; body_does [Level.held, Level.given]; refine (ih _ (by exact hn) (by exact hl) _).mpr ?_; body_does
  | max left right ih jh | imax left right ih jh =>
    refine Calls.gives (.of_does level_with_there rfl ?_) post; body_does [Level.held, Level.given]
    refine (ih _ (by exact hn) (by exact hl) _).mpr ?_; body_does
    refine (jh _ (by exact hn) (by exact hl) _).mpr ?_; body_does
  | parameter name =>
    refine Calls.gives (.of_does level_with_there rfl ?_) post
    body_does [Level.held, Level.given]
    refine (text_placed name (by exact hn) _).mpr ?_
    by_cases named : name ∈ names
    · have within : names.idxOf name < levels.length := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem named) whole
      body_does [named, ↓(above _ _).calls]
      refine (pick_level _ _ _ hl (names.idxOf name) levels[names.idxOf name].held (by simp [within]) _ (by rfl) _).mpr ?_
      body_does [within]
    · body_does [named, ↓(above _ _).calls, Level.held]

/-! ### A term made again of its parts -/

def Term.parts : Term → List Term
  | .apply a b | .lambda a b | .pi a b => [a, b]
  | .letIn a b c => [a, b, c]
  | .projection _ _ of => [of]
  | _ => []
/-- The term with `read` done to each of its parts. -/
def Term.rebuilt (read : Term → Term) : Term → Term
  | .apply a b => .apply (read a) (read b)
  | .lambda a b => .lambda (read a) (read b)
  | .pi a b => .pi (read a) (read b)
  | .letIn a b c => .letIn (read a) (read b) (read c)
  | .projection owner field of => .projection owner field (read of)
  | term => term
/-- The function value makes this term of a term that holds, whatever objects came since. -/
def Remakes (objects : List Object) (key : String) (held : List (String × Value)) (read : Term → Term) (part : Term) : Prop :=
  ∀ (more : List Object) (state : State) (x : Value), state.objects = objects ++ more → Held state.objects part x → Calls exported key [x] state (New state (Held · (read part))) held
/-- A binder's body is read as every other part is. -/
theorem under_is {read : Term → Term} {key : String} {held : List (String × Value)} {objects : List Object} {part : Term} (remakes : Remakes objects key held read part) (more : List Object) (state : State) (binder typed x : Value)
    (same : state.objects = objects ++ more) (hx : Held state.objects part x) :
    Calls exported (key% "λ (fn λ<(Term) -> Term>, text, Term, Term) -> Term" ∈ "rebuilt (Term, (Term) -> Term) -> Term") [binder, typed, x] state (New state (Held · (read part))) [(variable% "read" ∈ "rebuilt (Term, (Term) -> Term) -> Term", .function key held)] := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine ⟨_, _, ⟨rfl, rfl⟩, (remakes more (State.mk _ _ _ _) x (by exact same) (by exact hx)).new ?_⟩
  intro value more is
  body_does
  exact ⟨_, _, rfl, rfl, is⟩
/-- Past the reading of the next part. -/
macro "reads_part " call:term : tactic => `(tactic| (
  try refine ⟨_, _, ⟨Eq.refl _, Eq.refl _⟩, ?_⟩
  refine Calls.new ($call _ (State.mk _ _ _ _) _ (by first | exact (List.append_nil _).symm | exact Eq.refl _ | (simp only [List.append_assoc]; exact Eq.refl _)) (by still_held)) ?_
  intro _ _ _; body_does))
macro "reads_under " remakes:term : tactic => `(tactic| (
  try refine ⟨_, _, ⟨Eq.refl _, Eq.refl _⟩, ?_⟩
  refine Calls.new (under_is $remakes _ (State.mk _ _ _ _) _ _ _ (by first | exact (List.append_nil _).symm | exact Eq.refl _ | (simp only [List.append_assoc]; exact Eq.refl _)) (by still_held)) ?_
  intro _ _ _; body_does))
macro "parts_of " parts:ident : tactic => `(tactic| simp only [Term.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at $parts:ident)
set_option maxHeartbeats 4000000 in
theorem rebuilt_is {read : Term → Term} {key : String} {held : List (String × Value)} (term : Term) (x : Value) (state : State) (hx : Held state.objects term x) (parts : ∀ part ∈ term.parts, Remakes state.objects key held read part) :
    Makes (key% "rebuilt (Term, (Term) -> Term) -> Term") [x, .function key held] state (term.rebuilt read) := by
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  refine Calls.new (state := State.mk _ _ _ _) (holds := (Held · (term.rebuilt read))) ?_ (by intro value more is; body_does; exact ⟨_, _, rfl, rfl, is⟩)
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  cases term with
  | apply p q =>
    parts_of parts
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    body_does [facts]
    reads_part parts.1
    reads_part parts.2
    past apply_made (function := read p) (argument := read q) _ ?_ ?_
    given_back
  | lambda p q =>
    parts_of parts
    obtain ⟨_, ⟨binder, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    body_does [facts]
    reads_part parts.1
    reads_under parts.2
    past lambda_made (domain := read p) (body := read q) binder _ ?_ ?_
    given_back
  | pi p q =>
    parts_of parts
    obtain ⟨_, ⟨binder, f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    body_does [facts]
    reads_part parts.1
    reads_under parts.2
    past pi_made (domain := read p) (body := read q) binder _ ?_ ?_
    given_back
  | letIn p q r =>
    parts_of parts
    obtain ⟨_, ⟨binder, f, a, c, rfl, hf, ha, hc⟩, facts⟩ := hx.read
    body_does [facts]
    reads_part parts.1
    reads_part parts.2.1
    reads_under parts.2.2
    past let_in_made (type := read p) (value := read q) (body := read r) binder _ ?_ ?_ ?_
    given_back
  | projection owner field of =>
    parts_of parts
    obtain ⟨_, ⟨f, a, rfl, hf, ha⟩, facts⟩ := hx.read
    body_does [facts]
    reads_part parts
    past projection_made (owner := owner) (of := read of) field _ ?_ ?_
    given_back
  | constant id levels =>
    obtain ⟨_, ⟨name, list, rfl, items⟩, facts⟩ := hx.read
    body_does [facts]
    exact New.same hx
  | large limbs =>
    obtain ⟨_, ⟨number, list, rfl, items⟩, facts⟩ := hx.read
    body_does [facts]
    exact New.same hx
  | _ =>
    obtain ⟨_, rfl, facts⟩ := hx.read
    body_does [facts]
    exact New.same hx

/-! ### Levels for a term's parameters -/

/-- The term with these levels put for the parameters of these names, wherever it names one. -/
def Term.given (names : List String) (levels : List Level) : Term → Term
  | .sort level => .sort (level.given names levels)
  | .constant id held => .constant id (held.map (Level.given names levels))
  | .apply a b => .apply (a.given names levels) (b.given names levels)
  | .lambda a b => .lambda (a.given names levels) (b.given names levels)
  | .pi a b => .pi (a.given names levels) (b.given names levels)
  | .letIn a b c => .letIn (a.given names levels) (b.given names levels) (c.given names levels)
  | .projection owner field of => .projection owner field (of.given names levels)
  | term => term
theorem Level.given_none {levels : List Level} (level : Level) : level.given [] levels = level := by
  induction level <;> simp_all [Level.given]
theorem Term.given_none {levels : List Level} (term : Term) : term.given [] levels = term := by
  have same : Level.given [] levels = id := funext Level.given_none
  induction term <;> simp_all [Term.given]
/-- A term that names no parameter stays as it is. -/
theorem Term.given_closed {names : List String} {levels : List Level} {term : Term} (h : term.holdsParameter = false) : term.given names levels = term := by
  induction term with
  | sort level => simp only [Term.given]; rw [Level.given_closed h]
  | constant key held =>
    simp only [Term.holdsParameter, List.any_eq_false, Bool.not_eq_true] at h
    simp only [Term.given]; congr 1
    exact (List.map_congr_left fun level inside => Level.given_closed (h level inside)).trans (List.map_id _)
  | _ => simp_all [Term.given, Term.holdsParameter]

theorem no_texts {names : List String} {list : Value} {state : State} (there : Items state.objects (names.map .text) list) (post : Post) :
    Calls exported (key% "empty (list<text>) -> bool") [list] state post ↔ post (.value (.truth (names = []))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does
  refine (count_texts _ _ _ there _ (by rfl) _).mpr ?_
  body_does [↓(same_ints _ _).calls, List.length_eq_zero_iff]

/-- Ends a branch that makes a term again of its parts. -/
macro "by_parts" : tactic => `(tactic| (
  refine Calls.new (rebuilt_is _ _ (State.mk _ _ _ _) (by assumption) (by assumption)) ?_
  intro _ _ is; body_does; exact ⟨_, _, Eq.refl _, Eq.refl _, is⟩))
theorem with_levels_there : exported.function (key% "with_levels (Term, list<text>, list<Level>) -> Term") = some (function% "with_levels (Term, list<text>, list<Level>) -> Term") := by known
set_option maxHeartbeats 4000000 in
/-- `with_levels` puts the levels for the parameters, where there is a level for each name. -/
theorem with_levels_is {names : List String} {levels : List Level} {n l : Value} (whole : names.length ≤ levels.length) (term : Term) : ∀ (x : Value) (state : State), Held state.objects term x →
    Items state.objects (names.map .text) n → Items state.objects (levels.map Level.held) l →
    Makes (key% "with_levels (Term, list<text>, list<Level>) -> Term") [x, n, l] state (term.given names levels) := by
  have step (term : Term) (parts : ∀ part ∈ term.parts, ∀ (x : Value) (state : State), Held state.objects part x → Items state.objects (names.map .text) n → Items state.objects (levels.map Level.held) l →
      Makes (key% "with_levels (Term, list<text>, list<Level>) -> Term") [x, n, l] state (part.given names levels))
      (x : Value) (state : State) (hx : Held state.objects term x) (hn : Items state.objects (names.map .text) n) (hl : Items state.objects (levels.map Level.held) l) :
      Makes (key% "with_levels (Term, list<text>, list<Level>) -> Term") [x, n, l] state (term.given names levels) := by
    have remakes : ∀ part ∈ term.parts, Remakes state.objects (key% "λ (fn λ<list<text>, list<Level>>, Term) -> Term" ∈ "with_levels (Term, list<text>, list<Level>) -> Term")
        [(variable% "names" ∈ "with_levels (Term, list<text>, list<Level>) -> Term", n), (variable% "levels" ∈ "with_levels (Term, list<text>, list<Level>) -> Term", l)] (Term.given names levels) part := by
      intro part inside more now y same hy
      refine Calls.of_does (function := _) (by known) (by rfl) ?_
      body_does
      refine Calls.new (parts part inside y (State.mk _ _ _ _) (by exact hy) (by simpa only [same] using hn.later more) (by simpa only [same] using hl.later more)) ?_
      intro value more is
      body_does
      exact ⟨_, _, rfl, rfl, is⟩
    refine Calls.of_does (function := _) with_levels_there rfl ?_
    body_does
    refine (no_texts (by exact hn) _).mpr ?_
    by_cases empty : names = []
    · subst empty
      body_does
      rw [Term.given_none]; exact New.same (by exact hx)
    · obtain ⟨_, shape, facts⟩ := hx.read
      by_cases closed : term.holdsParameter = false
      · body_does [facts, empty, closed, ↓(inverted _).calls]
        rw [Term.given_closed closed]; exact New.same (by exact hx)
      · rw [Bool.not_eq_false] at closed
        cases term with
        | sort level =>
          subst shape
          body_does [facts, empty, closed, ↓(inverted _).calls]
          refine (level_with_is whole level _ (by exact hn) (by exact hl) _).mpr ?_
          body_does
          makes universe_made _ _
        | constant id held =>
          obtain ⟨name, list, rfl, items⟩ := shape
          body_does [facts, empty, closed, ↓(inverted _).calls]
          refine Calls.new (mapped_levels (items := held) (value := Level.held) (state := State.mk _ _ _ _) (fun level => (level.given names levels).held) ⟨_, rfl, by exact items⟩ ?_) ?_
          · intro level inside more now post same
            refine Calls.gives (Calls.of_does (function := _) (by known) (by rfl) ?_) post
            body_does
            refine (level_with_is whole level (State.mk _ _ _ _) (by simpa only [same] using hn.later more) (by simpa only [same] using hl.later more) _).mpr ?_
            body_does
          · intro list more is
            body_does
            past constant_made (levels := held.map (Level.given names levels)) id name _ (by rw [List.map_map]; exact is)
            given_back
        | bound | free | numeral | quoted | large => simp [Term.holdsParameter] at closed
        | apply =>
          obtain ⟨f, a, rfl, _, _⟩ := shape
          body_does [facts, empty, closed, ↓(inverted _).calls]
          by_parts
        | lambda | pi =>
          obtain ⟨binder, f, a, rfl, _, _⟩ := shape
          body_does [facts, empty, closed, ↓(inverted _).calls]
          by_parts
        | letIn =>
          obtain ⟨binder, f, a, c, rfl, _, _, _⟩ := shape
          body_does [facts, empty, closed, ↓(inverted _).calls]
          by_parts
        | projection =>
          obtain ⟨f, a, rfl, _, _⟩ := shape
          body_does [facts, empty, closed, ↓(inverted _).calls]
          by_parts
  induction term with
  | apply _ _ ih jh | lambda _ _ ih jh | pi _ _ ih jh => exact step _ (by simp only [Term.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ih, jh⟩)
  | letIn _ _ _ ih jh kh => exact step _ (by simp only [Term.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ih, jh, kh⟩)
  | projection _ _ _ ih => exact step _ (by simp only [Term.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ih)
  | _ => exact step _ (by simp only [Term.parts, List.not_mem_nil, false_implies, implies_true])
end Language.Kernel
