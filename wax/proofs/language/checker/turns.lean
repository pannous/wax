/- The checker's own small steps: a step counted, a variable made and looked up. -/
import checking
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {world : World} {types : List Term} {s : Site}

/-- What a field put into a record leaves, whatever else the state holds. -/
theorem changed_is {objects : List Object} {address : Nat} {word : String} {fields : List (String × Value)} (there : objects[address]? = some (.record word fields)) (now : State) (field : String) (value : Value) (still : now.objects = objects) :
    now.changed field [.object address, value] = ({ now with objects := objects.set address (.record word (replaced field value fields)) }, .value value) := by
  subst still; simp [State.changed, there]
theorem part_put {objects : List Object} {address : Nat} {word : String} {fields : List (String × Value)} {old : Object} (there : objects[address]? = some old) (locals globals : List (String × Value)) (outside : Host.World) (field : String) :
    (State.mk locals globals (objects.set address (.record word fields)) outside).part field (.object address) = fields.lookup field :=
  part_is (List.getElem?_set_self (List.getElem?_eq_some_iff.mp there).1) _ field rfl
theorem lookup_others {key other : String} (apart : other ≠ key) (fields : List (String × Value)) : (fields.filter fun field => field.1 != key).lookup other = fields.lookup other := by
  have := lookup_replaced (key := key) (other := other) (value := .nothing) (variables := fields)
  simpa [replaced, List.lookup, apart, beq_eq_false_iff_ne.mpr apart] using this
theorem Grown.put {state : State} {address : Nat} (object : Object) : Grown state { state with objects := state.objects.set address object } [address] :=
  ⟨rfl, rfl, rfl, by simp, fun other _ out => List.getElem?_set_ne fun is => out (by simp [is])⟩

/-- The checker's own counts may change. -/
theorem Checking.counts {state : State} (is : Checking world types s state.objects) {fields : List (String × Value)} (held : ∃ steps budget depth, ∀ name, fields.lookup name = (s.fields steps budget depth).lookup name) :
    Checking world types s (state.objects.set s.checker (.record "Checker" fields)) := by
  obtain ⟨steps, budget, depth, held⟩ := held
  have low := is.inside s.checker (by simp [Site.owned])
  have out := (List.nodup_cons.mp is.apart).1
  have grown : Grown state { state with objects := state.objects.set s.checker (.record "Checker" fields) } [s.checker] := .put _
  have := is.but [] (is.still rfl grown (by simp [Site.owned])) (.inr ⟨steps, budget, depth, fields, List.getElem?_set_self low, held⟩)
  simp only [List.append_nil] at this
  have far : ∀ address, address ∈ s.hypotheses :: s.judgements :: (among s.heads ++ among s.equalities ++ among s.judged ++ s.naming) → address ∉ [s.checker] := fun address at_ is => out (List.mem_singleton.mp is ▸ at_)
  have past : ∀ address, address ∈ among s.heads ++ among s.equalities ++ among s.judged ++ s.naming → address ∉ [s.checker] := fun address at_ => far _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ at_))
  exact this (.inl ⟨far _ (by simp), trivial⟩) (.inl (far _ (by simp))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inl (.inl at_)))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inl (.inr at_))))
    (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inr at_))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inr at_))

theorem stepped_is (depth : Nat) (state : State) (is : Checking world types s state.objects) :
    Calls (checking depth) (key% "stepped (Checker) -> ø") [.object s.checker] state (Right fun _ after => Grown state after [s.checker] ∧ Checking world types s after.objects) := by
  obtain ⟨steps, budget, depth_, fields, there, held⟩ := is.recorded
  refine Calls.right (function := function% "stepped (Checker) -> ø") (by known) (by known) (by rfl) fun depth _ => ?_
  have part := part_is there
  have put := changed_is there
  have again := fun fields => part_put (word := "Checker") (fields := fields) there
  straight [part, again, put, held, lookup_others, Site.fields, List.lookup, ↓(added _ _).calls, ↓(above _ _).calls]
  refine ⟨fun _ => ⟨refused_never (by rfl), by easily⟩, fun _ => ⟨.put _, is.counts ⟨steps + 1, budget, depth_, fun name => ?_⟩⟩⟩
  by_cases is : name = "steps"
  · subst is; simp [List.lookup, Site.fields]
  · have other := lookup_replaced (key := "steps") (other := name) (value := .int (steps + 1)) (variables := fields)
    rw [replaced, ite_eq_right is, held] at other
    rw [other]; simp [List.lookup, Site.fields, beq_eq_false_iff_ne.mpr is]
rests_on stepped_is

/-- A free variable as the kernel makes it, its hash that of its id. -/
def Varies (objects : List Object) (id : Int) (value : Value) : Prop := ∃ address, value = .object address ∧ objects[address]? = some (Term.object (.free id) (.case (case% "Free") [.int id]) (mixed 12 id))
theorem Varies.held {objects : List Object} {id : Int} {value : Value} (h : Varies objects id value) : Held objects (.free id) value :=
  let ⟨address, is, there⟩ := h; Held.is.mpr ⟨address, _, _, is, there, rfl⟩
theorem Varies.seen {objects others : List Object} {id : Int} {value : Value} (sees : Sees objects others) (h : Varies objects id value) : Varies others id value :=
  let ⟨address, is, there⟩ := h; ⟨address, is, sees there (by nofun)⟩
theorem free_made (id : Int) (state : State) : Calls exported (key% "free (int) -> Term") [.int id] state (New state (Varies · id)) := by
  have tag : Gives exported (key% "FREE_HASH () -> int") [] (.int 12) := by word_does []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓tag.calls, ↓(mixes _ _).calls, ↓(added _ _).calls]
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does
  exact ⟨_, _, rfl, rfl, _, rfl, by simp [Term.object, Term.loose, Term.holdsFree, Term.holdsParameter]⟩
/-- A new object beside the old. -/
theorem binder_is (binder type : Value) (state : State) (post : Post) : Calls exported (key% "Hypothesis (text, Term) -> Hypothesis") [binder, type] state post ↔
    post (.value (.object state.objects.length)) { state with objects := state.objects ++ [.record "Hypothesis" [("binder", binder), ("type", type)]] } := by
  refine Calls.known (Calls.of_does (function := _) (by known) (by rfl) ?_) post
  body_does

/-- What does not change what the checker owns leaves all it keeps. -/
theorem Checking.beside {state after : State} (is : Checking world types s state.objects) (grown : Grown state after []) : Checking world types s after.objects := by
  have := is.but [] (is.still rfl grown (by simp)) (.inl (by simp)) (.inl ⟨by simp, rfl⟩) (.inl (by simp)) (.inl (by simp)) (.inl (by simp)) (.inl (by simp)) (.inl (by simp))
  rwa [List.append_nil] at this

/-- The objects with a variable more: its record beside the old ones, and that at the end of the checker's list. -/
abbrev supposing (objects : List Object) (list : Nat) (items : List Value) (binder : String) (type : Value) : List Object :=
  (objects ++ [Object.record "Hypothesis" [("binder", .text binder), ("type", type)]]).set list (Object.list (items ++ [Value.object objects.length]))
/-- The checker's list of variables with one more, of a type that stands beside the old objects. -/
theorem Checking.assumed {type : Term} {x : Value} {items : List Value} {state : State} (is : Checking world types s state.objects) (held : Held (s.seen state.objects) type x) (known : Fit world types 0 type)
    (there : state.objects[s.hypotheses]? = some (.list items)) (binder : String) :
    Checking world (types ++ [type]) s (supposing state.objects s.hypotheses items binder x) := by
  have low := is.inside s.hypotheses (by simp [Site.owned])
  have grown : Grown state { state with objects := supposing state.objects s.hypotheses items binder x } [s.hypotheses] :=
    (Grown.more _ _).then (.put _)
  have still := is.still rfl grown (by simp [Site.owned])
  have out := (List.nodup_cons.mp (List.nodup_cons.mp is.apart).2).1
  have first := (List.nodup_cons.mp is.apart).1
  have past : ∀ address, address ∈ among s.heads ++ among s.equalities ++ among s.judged ++ s.naming → address ∉ [s.hypotheses] := fun address at_ is => out (List.mem_cons_of_mem _ (List.mem_singleton.mp is ▸ at_))
  refine is.but [type] still (.inl fun at_ => first (by simp [List.mem_singleton.mp at_])) (.inr ?_) (.inl fun at_ => out (by simp [List.mem_singleton.mp at_])) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inl (.inl at_))))
    (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inl (.inr at_)))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inl (.inr at_))) (.inl fun x at_ => past x (by simp only [List.mem_append]; exact .inr at_))
  obtain ⟨⟨items', there', count, all⟩, before⟩ := is.supposed
  obtain rfl : items' = items := by rw [there] at there'; injection there' with is; injection is with is; exact is.symm
  refine ⟨⟨_, List.getElem?_set_self (by simp; omega), by simp [count], fun place value is_ => ?_⟩, fun place type' is_ => ?_⟩
  · by_cases last : place < items'.length
    · rw [List.getElem?_append_left last] at is_
      obtain ⟨type', address, binder', y, a, b, c, d⟩ := all place value is_
      exact ⟨type', address, binder', y, by rw [List.getElem?_append_left (count ▸ last)]; exact a, b, still.sees c (by simp), d.seen still.sees⟩
    · have end_ : place = items'.length := by have := (List.getElem?_eq_some_iff.mp is_).1; simp at this; omega
      subst end_
      simp only [List.getElem?_concat_length, Option.some.injEq] at is_
      refine ⟨type, state.objects.length, binder, x, by rw [count, List.getElem?_concat_length], is_.symm, ?_, held.seen still.sees⟩
      have : s.own state.objects.length = false := by
        by_cases owned : s.own state.objects.length = true
        · exact absurd (is.inside _ (s.own_is.mp owned)) (by omega)
        · simpa using owned
      simp only [Site.seen, hide, List.getElem?_mapIdx]
      rw [List.getElem?_set_ne (by omega), List.getElem?_concat_length]
      simp [this]
  · by_cases last : place < types.length
    · rw [List.getElem?_append_left last] at is_
      rw [List.take_append_of_le_length (Nat.le_of_lt last)]; exact before place type' is_
    · have end_ : place = types.length := by have := (List.getElem?_eq_some_iff.mp is_).1; simp at this; omega
      subst end_
      simp only [List.getElem?_concat_length, Option.some.injEq] at is_
      subst is_
      simpa using known

theorem hypothesis_is {type : Term} {x : Value} (binder : String) (state : State) (is : Checking world types s state.objects) (held : Held (s.seen state.objects) type x) (known : Fit world types 0 type) :
    Calls exported (key% "hypothesis (Checker, text, Term) -> Term") [.object s.checker, .text binder, x] state (Right fun value after =>
      Grown state after [s.hypotheses] ∧ Checking world (types ++ [type]) s after.objects ∧ Varies (s.seen after.objects) (types.length + 1) value) := by
  obtain ⟨steps, budget, depth_, fields, there, is_field⟩ := is.recorded
  obtain ⟨⟨items, items_there, count, all⟩, before⟩ := is.supposed
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  have part := part_is there
  straight [part, is_field, Site.fields, List.lookup, ↓(binder_is _ _ _)]
  have low := is.inside s.hypotheses (by simp [Site.owned])
  have inside := is.inside s.checker (by simp [Site.owned])
  have apart : s.checker ≠ s.hypotheses := fun is_ => (List.nodup_cons.mp is.apart).1 (by simp [is_])
  have added := fun locals => binder_list_add (.object state.objects.length) (State.mk locals state.globals (state.objects ++ [Object.record "Hypothesis" [("binder", .text binder), ("type", x)]]) state.world) (by rw [List.getElem?_append_left low]; exact items_there)
  onward added _
  rintro _ _ rfl
  have there' : (supposing state.objects s.hypotheses items binder x)[s.checker]? = some (.record "Checker" fields) := by
    show (List.set _ _ _)[_]? = _
    rw [List.getElem?_set_ne (Ne.symm apart), List.getElem?_append_left inside]; exact there
  have part' := part_is there'
  have counts := fun locals post => binder_list_count (State.mk locals state.globals (supposing state.objects s.hypotheses items binder x) state.world) (List.getElem?_set_self (by simp; omega)) post
  straight [part', is_field, Site.fields, List.lookup, ↓counts, State.listed]
  have is' := is.assumed held known items_there binder
  have made := fun locals => Calls.among (places := s.own) (free_made (items.length + 1) ((State.mk locals state.globals (supposing state.objects s.hypotheses items binder x) state.world).hiding s.own)) (fun sees h => h.seen sees)
    (fun address own => is'.inside address (s.own_is.mp own))
  refine Calls.new (made _) fun value more is_ => ?_
  have grown : Grown state { state with objects := supposing state.objects s.hypotheses items binder x ++ more } [s.hypotheses] :=
    ((Grown.more _ _).then (.put _)).then (.more _ more)
  straight []
  exact ⟨grown, is'.beside (state := { state with objects := supposing state.objects s.hypotheses items binder x }) (.more _ more), count ▸ is_⟩
rests_on hypothesis_is

/-- A variable's record, with the type the checker knows of it. -/
theorem hypothesis_of_is (id : Int) (state : State) (is : Checking world types s state.objects) :
    Calls exported (key% "hypothesis_of (Checker, int) -> Hypothesis") [.object s.checker, .int id] state (Right fun value after => after = state ∧ (0 < id →
      ∃ type address binder x, typedBy types id = some type ∧ value = .object address ∧ (s.seen state.objects)[address]? = some (.record "Hypothesis" [("binder", .text binder), ("type", x)]) ∧ Held (s.seen state.objects) type x)) := by
  obtain ⟨steps, budget, depth_, fields, there, is_field⟩ := is.recorded
  obtain ⟨⟨items, items_there, count, all⟩, before⟩ := is.supposed
  refine Calls.plainly (function := _) (by known) (by rfl) ?_
  have part := part_is there
  straight [part, is_field, Site.fields, List.lookup]
  have item := fun locals => binder_list_item id (State.mk locals state.globals state.objects state.world) items_there
  refine (item _).ends_so ?_
  rintro value _ ⟨rfl, item⟩
  refine ⟨rfl, fun high => ?_⟩
  obtain ⟨type, address, binder, x, known, rest⟩ := all _ _ (item.2 high)
  exact ⟨type, address, binder, x, by rw [typedBy, ite_eq_left high]; exact known, rest⟩
rests_on hypothesis_of_is
end Language.Kernel
