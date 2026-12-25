/- Lists of values: their count, their items, the list of a range. -/
import trees
import ranges
namespace Language.Forms
theorem lookup_replaced {key other : String} {value : Value} {variables : List (String × Value)} : (replaced key value variables).lookup other = if other = key then some value else variables.lookup other := by
  unfold replaced
  by_cases is : other = key
  · subst is; simp [List.lookup]
  · rw [look_past' is, ite_eq_right is]
    induction variables with
    | nil => rfl
    | cons first rest ih =>
      obtain ⟨name, held⟩ := first
      by_cases same : name = key
      · subst same; simp [List.filter, look_past' is, ih]
      · rw [List.filter_cons_of_pos (by simpa using same)]
        by_cases here : other = name
        · subst here; simp [List.lookup]
        · rw [look_past' here, look_past' here, ih]
where look_past' {key other : String} {value : Value} {rest : List (String × Value)} (h : ¬ key = other) : ((other, value) :: rest).lookup key = rest.lookup key := by simp [List.lookup, beq_eq_false_iff_ne.mpr h]
variable {state : State} {key other : String} {value : Value}
theorem read_write : (state.write key value).read other = if other = key then some value else state.read other := lookup_replaced
theorem write_objects : (state.write key value).objects = state.objects := rfl
theorem write_globals : (state.write key value).globals = state.globals := rfl
theorem write_output : (state.write key value).output = state.output := rfl
theorem read_objects {locals globals : List (String × Value)} {objects : List Object} {output : List String} {place : String} : (State.mk locals globals objects output).read place = locals.lookup place := rfl
theorem locals_read : state.locals.lookup other = state.read other := rfl
theorem on_rounds {more : State → Prop} {post : Post} : Rounds more post (.value value) state ↔ more state := .rfl
theorem on_rounds_given {more : State → Prop} {post : Post} : Rounds more post (.given value) state ↔ post (.given value) state := .rfl
theorem on_rounds_raised {more : State → Prop} {post : Post} : Rounds more post (.raised value) state ↔ post (.raised value) state := .rfl
end Language.Forms
namespace Language.Forms
/-- A call ends in one way only: what is known of it holds of every other account of it. -/
theorem Calls.only {program : Program} {key : String} {values : List Value} {state after : State} {outcome : Outcome} {post : Post} (h : Calls program key values state (fun o a => o = outcome ∧ a = after))
    (g : Calls program key values state post) : post outcome after := by
  obtain ⟨function, a, o, known, _, ends, _, rfl, rfl⟩ := h
  obtain ⟨function', a', o', known', _, ends', _, holds⟩ := g
  cases known.symm.trans known'
  obtain ⟨rfl, rfl⟩ := ends.same ends'
  exact holds
end Language.Forms
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
/-- Computes what a round of a loop does, the variables known by what is read of them. -/
syntax "round_does" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| round_does [$more,*]) => `(tactic| simp [if_does, ↓first_case, ↓first_any, ↓first_name, ↓on_value, ↓on_given, ↓on_raised, ↓on_rounds, ↓on_rounds_given, ↓on_rounds_raised, ↓there, ↓chooses, ↓does, ↓doesAll, read_write, write_objects, write_globals, write_output, hold_done, hold_next, State.operate, operation, held_case, held_name, held_any, all_held, none_held, last, called_value, called_given, called_raised, -List.append_assoc, $more,*])

/-- A list of wax that holds these items. -/
def Items (objects : List Object) (items : List Value) (value : Value) : Prop := ∃ address, value = .object address ∧ objects[address]? = some (.list items)
theorem Items.later {objects : List Object} {items : List Value} {value : Value} (more : List Object) (h : Items objects items value) : Items (objects ++ more) items value := by
  obtain ⟨address, is, there⟩ := h; exact ⟨address, is, kept more there⟩

theorem ints_count {objects : List Object} {items : List Value} {list : Value} (h : Items objects items list) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "# (list<int>) -> int") [list] state post ↔ post (.value (.int items.length)) state := by
  obtain ⟨address, rfl, there⟩ := h
  refine Calls.gives ?_ post
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  subst same
  body_does [State.items, there]
theorem ints_item {objects : List Object} {items : List Value} {list : Value} (h : Items objects items list) {place : Nat} {at_ : Int} (counted : at_ = place + 1) {item : Value} (is : items[place]? = some item) (state : State) (same : state.objects = objects) (post : Post) :
    Calls exported (key% "# (list<int>, int) -> int") [list, .int at_] state post ↔ post (.value item) state := by
  have count := ints_count h
  obtain ⟨address, rfl, there⟩ := h
  refine Calls.gives ?_ post
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  subst same counted
  have a : ¬ (place : Int) + 1 < 0 := by omega
  have b : ¬ (place : Int) < 0 := by omega
  body_does [↓(below _ _).calls, ↓(subtracted _ _).calls, State.items, there, is, a, b]

/-- The ints a range holds, in turn. -/
def ints (first : Int) (count : Nat) : List Value := (List.range count).map fun (place : Nat) => .int (first + place)
/-- What reads a range reads its two ends. -/
def Ranges (objects : List Object) (address : Nat) (first last : Int) : Prop := objects[address]? = some (.record "Range" [("from", .int first), ("last", .int last)])
theorem range_count {first last : Int} {address : Nat} (state : State) (there : Ranges state.objects address first last) (post : Post) :
    Calls exported (key% "# (Range) -> int") [.object address] state post ↔ post (.value (.int (last - first + 1))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  unfold Ranges at there
  body_does [↓(added _ _).calls, ↓(subtracted _ _).calls, State.part, Object.fields, there]
theorem range_item {first last : Int} {address : Nat} (at_ : Int) (state : State) (there : Ranges state.objects address first last) (post : Post) :
    Calls exported (key% "# (Range, int) -> int") [.object address, .int at_] state post ↔ post (.value (.int (first + at_ - 1))) state := by
  refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
  unfold Ranges at there
  body_does [↓(added _ _).calls, ↓(subtracted _ _).calls, State.part, Object.fields, there]
theorem set_last {objects : List Object} {old new : Object} : (objects ++ [old]).set objects.length new = objects ++ [new] := by simp
theorem int_added {objects : List Object} {items : List Value} {item : Value} (state : State) (same : state.objects = objects ++ [.list items]) (post : Post) :
    Calls exported (key% "add (list<int>, int) -> ø") [.object objects.length, item] state post ↔ post (.value .nothing) { state with objects := objects ++ [.list (items ++ [item])] } := by
  constructor
  · intro h
    have known : Calls exported (key% "add (list<int>, int) -> ø") [.object objects.length, item] state (fun outcome after => outcome = .value .nothing ∧ after = { state with objects := objects ++ [.list (items ++ [item])] }) := by
      refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
      body_does [State.items, same]
    exact (known.only h)
  · intro h
    refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
    body_does [State.items, same]
    exact h
theorem ints_more {first : Int} {count : Nat} : ints first count ++ [.int (first + count)] = ints first (count + 1) := by simp [ints, List.range_succ]
theorem range_list (first last : Int) (count : Nat) (long : (count : Int) = last - first + 1) (state : State) (address : Nat) (there : Ranges state.objects address first last) :
    Calls exported (key% "list (Range) -> list<int>") [.object address] state (New state (Items · (ints first count))) := by
  have walked : ∀ (state : State) (post : Post), Calls exported (key% "walked (Range) -> Range") [.object address] state post ↔ post (.value (.object address)) state := by
    intro state post
    refine Calls.gives (Calls.of_does (function := _) (by rfl) (by rfl) ?_) post
    body_does
  refine Calls.of_does (function := _) (by rfl) (by rfl) ?_
  body_does [↓walked]
  refine (range_count (first := first) (last := last) (State.mk _ _ _ _) ?_ _).mpr ?_
  · exact kept _ there
  refine ⟨_, rfl, Meets.loop (fun rest now => ∃ done, rest + done = count ∧ now.read (variable% "at·" ∈ "list (Range) -> list<int>") = some (.int done) ∧ now.read (variable% "held·" ∈ "list (Range) -> list<int>") = some (.object address) ∧
    now.read (variable% "out" ∈ "list (Range) -> list<int>") = some (.object state.objects.length) ∧ now.globals = state.globals ∧ now.output = state.output ∧ now.objects = state.objects ++ [.list (ints first done)]) ?_ count _ ?_⟩
  · rintro rest now ⟨done, whole, at_, held, out, globals, output, objects⟩
    have ranges : Ranges now.objects address first last := by rw [objects]; exact kept _ there
    round_does [at_, held, out]
    refine ⟨fun more => ?_, fun done_all => ?_⟩
    · refine (range_item (first := first) (last := last) _ (State.write now _ _) ranges _).mpr ?_
      round_does [out]
      refine (int_added _ (by simpa only [write_objects] using objects) _).mpr ?_
      round_does [read_objects, locals_read, out, held, globals, output]
      exact ⟨rest - 1, by omega, done + 1, by omega, by simp, by rw [← ints_more]; congr; omega⟩
    · have : done = count := by omega
      subst this
      round_does [locals_read, out]
      exact ⟨_, [.list (ints first done)], rfl, by simp [globals, output, objects], _, rfl, by simp [objects]⟩
  · exact ⟨0, by simp [State.read, List.lookup, ints]⟩
end Language.Kernel
