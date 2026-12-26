/- What the comparison of two terms asks of their parts: levels in pairs, large numbers, a projection's structure. -/
import every
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

/-- What a call is known to give and leave is all there is to say of it. -/
theorem _root_.Language.Forms.Calls.known {program : Program} {key : String} {values : List Value} {state after : State} {outcome : Outcome}
    (h : Calls program key values state (fun o a => o = outcome ∧ a = after)) (post : Post) (whole : program.reach = none := by rfl) : Calls program key values state post ↔ post outcome after :=
  ⟨(h.only · whole), fun holds => h.then (by rintro _ _ ⟨rfl, rfl⟩; exact holds)⟩
theorem range_made (first last : Int) (state : State) (post : Post) : Calls exported (key% "Range (int, int) -> Range") [.int first, .int last] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Range" [("from", .int first), ("last", .int last)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  body_does

/-! ### Two lists of levels alike -/

theorem levels_count {items : List Value} {address : Nat} {objects : List Object} (there : objects[address]? = some (.list items)) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "# (list<Level>) -> int") [.object address] state post ↔ post (.value (.int items.length)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  subst same
  body_does [State.items, there]
theorem levels_item {items : List Value} {address place : Nat} {item : Value} (is : items[place]? = some item) {objects : List Object} (there : objects[address]? = some (.list items)) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "# (list<Level>, int) -> Level") [.object address, .int (place + 1)] state post ↔ post (.value item) state := by
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  subst same
  have a : ¬ (place : Int) + 1 < 0 := by omega
  have b : ¬ (place : Int) < 0 := by omega
  body_does [↓(below _ _).calls, ↓(subtracted _ _).calls, State.items, there, is, a, b]

theorem pairwise_levels {left right : List Level} {a b : Nat} (state : State) (ha : state.objects[a]? = some (.list (left.map Level.held))) (hb : state.objects[b]? = some (.list (right.map Level.held))) :
    Calls exported (key% "pairwise (list<Level>, list<Level>, (Level, Level) -> bool) -> bool") [.object a, .object b, .function (key% "level_same (Level, Level) -> bool") []] state (New state (Says (left = right) True)) := by
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓levels_count ha, ↓levels_count hb, ↓(same_ints _ _).calls, ↓(added _ _).calls, ↓(subtracted _ _).calls]
  refine ⟨fun long => ?_, fun other => ?_⟩
  · refine (range_made _ _ _ _).mpr ?_
    body_does
    refine (range_list 1 left.length left.length (by omega) (State.mk _ _ _ _) _ (by simp [Ranges])).new ?_
    rintro list more held
    body_does
    refine (all_is (fun place => left[place]? = right[place]?) (State.mk _ _ _ _) held ?_).new ?_
    · intro place item there
      simp only [ints, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at there
      obtain ⟨_, ⟨inside, rfl⟩, rfl⟩ := there
      have inside' : place < right.length := by omega
      refine ⟨_, _, rfl, fun after more objects => Calls.of_does (function := _) (by rfl) (by rfl) ?_⟩
      have ha' : after.objects[a]? = some (.list (left.map Level.held)) := by rw [objects]; exact kept _ (kept _ (kept _ ha))
      have hb' : after.objects[b]? = some (.list (right.map Level.held)) := by rw [objects]; exact kept _ (kept _ (kept _ hb))
      rw [Int.add_comm]
      body_does [↓levels_item (place := place) (item := left[place].held) (by simp [inside]) ha', ↓levels_item (place := place) (item := right[place].held) (by simp [inside']) hb']
      refine ⟨_, _, ⟨rfl, rfl⟩, ((level_same_is _ _).calls _ _).mpr ?_⟩
      body_does
      exact ⟨_, [], rfl, by simp, _, rfl, by simp [inside, inside'], by simp⟩
    · rintro value new ⟨truth, rfl, is, _⟩
      body_does
      refine ⟨_, _, rfl, by simp only [List.append_assoc]; rfl, truth, rfl, fun yes => List.ext_getElem? fun place => ?_, fun _ => trivial⟩
      have is := is yes place
      simp only [ints, List.length_map, List.length_range] at is
      by_cases inside : place < left.length
      · exact is inside
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · exact ⟨_, [], rfl, by simp, false, rfl, by simp, by simp⟩

/-! ### Two terms alike -/

/-- What the comparison reads of a term, its hash some int. -/
theorem Held.compared {objects : List Object} {term : Term} {value : Value} (h : Held objects term value) : ∃ shape hash, Shaped objects term shape ∧ ∀ state : State, state.objects = objects →
    state.part "shape" value = some shape ∧ state.part "hash" value = some (.int hash) := by
  obtain ⟨_, shape, hash, rfl, there, shaped⟩ := Held.is.mp h
  refine ⟨shape, hash, shaped, fun state same => ?_⟩
  subst same
  simp [State.part, there, Term.object, Object.fields, List.lookup]
theorem id_is {id : Int} {objects : List Object} {x : Value} (h : Named objects id x) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "constant_id (Term) -> int") [x] state post ↔ post (.value (.int id)) state := by
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  subst same
  obtain ⟨_, _, _, _, _, _, _, rfl, there⟩ := h
  body_does [State.part, there, Object.fields]
theorem is_constant_is {one other : Int} {objects : List Object} {x y : Value} (hx : Named objects one x) (hy : Named objects other y) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "is_constant (Term, Term) -> bool") [x, y] state post ↔ post (.value (.truth (one ≠ 0 ∧ one = other))) state := by
  have differs : Gives exported (key% "!= (int, int) -> bool") [.int one, .int 0] (.truth (one ≠ 0)) := by word_does []
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  subst same
  body_does [↓id_is hx, ↓id_is hy, ↓differs.calls, ↓(same_ints _ _).calls]
  exact ⟨fun h => fun _ => h, fun h g => absurd h g⟩

set_option maxHeartbeats 800000 in
theorem compared_is {left right : List Int} {a b p q : Nat} {word other_word : String} (state : State) (ha : state.objects[a]? = some (.record word [("limbs", .object p)])) (hb : state.objects[b]? = some (.record other_word [("limbs", .object q)]))
    (hp : state.objects[p]? = some (.list (left.map .int))) (hq : state.objects[q]? = some (.list (right.map .int))) :
    Calls exported (key% "compared (Magnitude, Magnitude) -> int" ∈ "same_shape (Shape, Shape) -> bool") [.object a, .object b] state (New state fun _ value => ∃ order : Int, value = .int order ∧ (order = 0 → left = right)) := by
  have differs (one other : Int) : Gives exported (key% "!= (int, int) -> bool") [.int one, .int other] (.truth (one ≠ other)) := by word_does []
  have not_below (one other : Int) : Gives exported (key% ">= (int, int) -> bool") [.int one, .int other] (.truth (one ≥ other)) := by word_does []
  have position (index : Nat) : Gives exported (key% "position_of_index (int) -> int") [.int index] (.int (index + 1)) := by
    have : ¬ (index : Int) < 0 := by omega
    word_does [↓(below _ _).calls, ↓(added _ _).calls, this]
  have hp' : Items state.objects (left.map .int) (.object p) := ⟨p, rfl, hp⟩
  have hq' : Items state.objects (right.map .int) (.object q) := ⟨q, rfl, hq⟩
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [State.part, Object.fields, ha, hb, ↓ints_count hp', ↓ints_count hq', ↓(differs _ _).calls, ↓(below _ _).calls, ↓(subtracted _ _).calls]
  have back (value : Value) (h : ∃ order : Int, value = .int order ∧ (order = 0 → left = right)) : New state (fun _ value => ∃ order : Int, value = .int order ∧ (order = 0 → left = right)) (.value value) state := .same h
  refine ⟨fun _ => ⟨fun _ => back _ ⟨_, rfl, by simp⟩, fun _ => back _ ⟨_, rfl, by simp⟩⟩, fun long => ?_⟩
  refine Meets.loop (fun rest now => rest ≤ left.length ∧ now.read (variable% "i" ∈ "compared (Magnitude, Magnitude) -> int" ∈ "same_shape (Shape, Shape) -> bool") = some (.int (rest - 1)) ∧ now.read (variable% "a" ∈ "compared (Magnitude, Magnitude) -> int" ∈ "same_shape (Shape, Shape) -> bool") = some (.object a) ∧ now.read (variable% "b" ∈ "compared (Magnitude, Magnitude) -> int" ∈ "same_shape (Shape, Shape) -> bool") = some (.object b) ∧
    now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects ∧ ∀ place, rest ≤ place → left[place]? = right[place]?) ?_ left.length _ ?_
  · rintro rest now ⟨within, at_, is_a, is_b, globals, world, objects, before⟩
    have around (outcome : Outcome) (h : New state (fun _ value => ∃ order : Int, value = .int order ∧ (order = 0 → left = right)) outcome state) :
        New state (fun _ value => ∃ order : Int, value = .int order ∧ (order = 0 → left = right)) outcome { locals := state.locals, globals := now.globals, objects := now.objects, world := now.world } := by rw [globals, world, objects]; exact h
    cases rest with
    | zero =>
      round_does [at_, ↓(not_below _ _).calls]
      exact around _ (back _ ⟨0, rfl, fun _ => List.ext_getElem? fun place => before place (by omega)⟩)
    | succ index =>
      have one : (left.map Value.int)[index]? = some (.int left[index]) := by simp
      have other : (right.map Value.int)[index]? = some (.int (right[index]'(by omega))) := by simp
      have at_ : now.read (variable% "i" ∈ "compared (Magnitude, Magnitude) -> int" ∈ "same_shape (Shape, Shape) -> bool") = some (.int index) := by rw [at_]; congr; omega
      rw [← objects] at hp' hq'
      have seen {name : String} : State.read { locals := now.locals, globals := now.globals, objects := state.objects, world := now.world } name = now.read name := rfl
      round_does [seen, at_, is_a, is_b, ↓(not_below _ _).calls, State.part, Object.fields, objects, ha, hb, ↓(position _).calls, ↓ints_item hp' rfl one, ↓ints_item hq' rfl other, ↓(differs _ _).calls, ↓(below _ _).calls, ↓(subtracted _ _).calls]
      rw [objects] at around
      refine ⟨fun _ => ⟨fun _ => around _ (back _ ⟨_, rfl, by simp⟩), fun _ => around _ (back _ ⟨_, rfl, by simp⟩)⟩, fun alike => ⟨index, by omega, by omega, rfl, globals, world, fun place past => ?_⟩⟩
      by_cases here : place = index
      · subst here; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), alike]
      · exact before place (by omega)
  · exact ⟨by omega, by simp [State.read, List.lookup], by simp [State.read, List.lookup], by simp [State.read, List.lookup], rfl, rfl, rfl,
      fun place past_all => by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]⟩
end Language.Kernel
