/- The recursors of a declared block, all of them: `recursors_made` (wax/kernel/recursors.wax). -/
import spanning
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
variable {world : World} {own : Nat → Bool} {before : State} {block : Block} {levels : List Level} {names : List String} {plain : WrittenBlock} {nested : List Term} {counts : List Nat} {anywhere : Bool} {found : List (List CaseFound)} {f : Nat}
  {types : List Term} {s : Site} {m : Making} {news : List Int} {adds : List StandIn} {made : List (List (Term × Minor))} {R T : Nat} {p : Nat × Nat × Nat} {fields : List (String × Value)} {keys : List Int} {values slots : List Value} {objects : List Object}

/-- What the checker shows is no object of those that hide what it stands on. -/
theorem shown_beside {objects' : List Object} {held : List (Nat × Object)} (old : ∀ address, own address = true → address < objects.length) (outside : ∀ address object, own address = true → objects[address]? = some object → (address, object) ∈ s.outside) :
    Sees ((s.by held).seen objects') (hide own objects') := fun {address object} there shown => by
  obtain ⟨open_, there⟩ := hidden_at there shown
  refine shown_at there ?_
  cases mine : own address
  · rfl
  · have := Site.own_is.mpr ((s.by held).naming_owned (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·.1)) (outside address _ mine (List.getElem?_eq_getElem (old address mine)))))))
    exact absurd (this.symm.trans open_) (by simp)
/-- The making of all of them has as many parameters as the block. -/
theorem AllMade.parameters_full {first : WrittenType} (h : AllMade world own before block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (first_is : plain.types[0]? = some first) (enough : plain.parameters ≤ first.type.spans) : m.parameters.length = plain.parameters := by
  obtain ⟨_, _, _, _, -, -, -, -, binds⟩ := h.bound
  obtain ⟨_, _, other, _, is, enters, most, stops, -⟩ := binds.parts
  have : first.type = other.type := by
    simp only [WrittenBlock.stood, WrittenBlock.turned, List.getElem?_map, first_is, Option.map_some, Option.some.injEq] at is
    exact is ▸ rfl
  exact enters.opens.full most stops (this ▸ enough)
/-- What the record of the making says once the ids are in it. -/
theorem AllMade.with_ids (h : AllMade world own before block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (ground : Grounded world types m (plain.stood m.types)) (nested_fit : ∀ one ∈ nested, Fit world [] 0 one)
    {i : Value} {ids : List Int} (given : Items (hide own before.objects) (ids.map .int) i) : ∃ objects', objects' = objects.set R (.record "Making" (replaced "ids" i fields)) ∧ Beside world types s (closing R T p (replaced "ids" i fields) keys values slots) objects' ∧ Sees ((s.closes R T p).seen objects) ((s.closes R T p).seen objects') ∧
      Shares world types s (m.filled made) (plain.stood m.types) counts anywhere ((s.closes R T p).seen objects') (replaced "ids" i fields) ∧ SharesMade (m.filled made) made (recursor_levels anywhere names) ids ((s.closes R T p).seen objects') (replaced "ids" i fields) ∧
      Backs world s (m.filled made) types ((s.closes R T p).seen objects') R T p (replaced "ids" i fields) keys values slots := by
  obtain ⟨since2, h2⟩ := making_put [] (by exact h.stands) "ids" i
  refine ⟨_, rfl, h2, since2.sees, ?_⟩
  generalize objects.set R (.record "Making" (replaced "ids" i fields)) = objects2 at since2 h2 ⊢
  have sees2 : Sees ((s.closes R T p).seen objects) ((s.closes R T p).seen objects2) := since2.sees
  have same : ∀ name, name ≠ "ids" → (replaced "ids" i fields).lookup name = fields.lookup name := fun name apart => by rw [lookup_replaced, ite_eq_right apart]
  obtain ⟨⟨f', facts, j, a, b, c, d, e⟩, checker, ⟨v, v_is, writes⟩, ⟨t, t_is, standing⟩, ⟨q, q_is, parameters⟩, long, known, fits, headers⟩ := h.shares.seen sees2 fun is => is
  obtain ⟨-, -, ⟨o, o_is, motives⟩, -⟩ := h.shares_cases.seen sees2 fun is => is
  obtain ⟨D, D_is, cases_⟩ := h.cases
  obtain ⟨l, l_is, named⟩ := h.names
  obtain ⟨turned, map, says⟩ := h.containers
  refine ⟨⟨⟨f', facts, j, by rw [same _ (by simp)]; exact a, b, c, d, e⟩, by rw [same _ (by simp)]; exact checker, ⟨v, by rw [same _ (by simp)]; exact v_is, writes⟩, ⟨t, by rw [same _ (by simp)]; exact t_is, standing⟩, ⟨q, by rw [same _ (by simp)]; exact q_is, parameters⟩, long, known, fits, headers⟩,
    ⟨rfl, ⟨o, by rw [same _ (by simp)]; exact o_is, motives⟩, ⟨D, by rw [same _ (by simp)]; exact D_is, cases_.seen sees2 fun _ _ is => is.seen sees2 fun _ _ is => is.seen sees2⟩, ⟨l, by rw [same _ (by simp)]; exact l_is, named.seen sees2⟩, ⟨i, by simp [lookup_replaced], (given.seen h.sees).seen sees2⟩⟩,
    ⟨by rw [same _ (by simp)]; exact checker, by rw [same _ (by simp)]; exact turned, ⟨q, by rw [same _ (by simp)]; exact q_is, parameters⟩, fun {after} all => ?_, says.seen sees2, ground.typed, fun one among => nested_fit _ (h.container.2 one among)⟩⟩
  obtain ⟨-, -, -, ⟨slots', every, there⟩, rest⟩ := map
  cases there.symm.trans (h.stands.is (place := p.2.2) (object := .list slots) (by simp [closing, mapped]))
  simp only [mapped, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at all
  exact ⟨all.1, all.2.1, all.2.2.1, ⟨slots, every, all.2.2.2⟩, rest⟩
rests_on AllMade.with_ids

/-- The recursors of a block's making, declared one after another; and the type of each is one, of no variable. -/
def MadeRecursors (world : World) (base : List Term) (m : Making) (written : WrittenBlock) (counts : List Nat) (made : List (List (Term × Minor))) (names : List String) (ids : List Int) (k : Bool) (objects : List Object) (told : List (Term × Recursor)) (value : Value) : Prop := ∃ types out results, Later (typedBy base) (typedBy types) ∧ value = .object out ∧ objects[out]? = some (.list results) ∧
  results.length = made.length ∧ told.length = made.length ∧ ∀ (place : Nat) value one, results[place]? = some value → told[place]? = some one → RecursorAt world m written counts made names ids k place types objects one.1 one.2 value ∧ one.1.frees = [] ∧ ∃ types level, Ranks world (typedBy types) one.1 level
theorem MadeRecursors.seen {base : List Term} {written : WrittenBlock} {ids : List Int} {k : Bool} {told : List (Term × Recursor)} {value : Value} {others : List Object} (sees : Sees objects others) (h : MadeRecursors world base m written counts made names ids k objects told value) : MadeRecursors world base m written counts made names ids k others told value := by
  obtain ⟨types, out, results, later, rfl, there, long, long', each⟩ := h
  exact ⟨types, out, results, later, rfl, sees there (by nofun), long, long', fun place value one is is' => let ⟨a, b⟩ := each place value one is is'; ⟨a.still (fun is => is) sees, b⟩⟩
theorem hide_kept {one other : List Object} (raw : Sees one other) : Sees (hide own one) (hide own other) := fun there shown => let ⟨open_, there⟩ := hidden_at there shown; shown_at (raw there shown) open_
/-- Their types checked, they are what is given. -/
theorem recursors_end (whole : world.Whole) (depth : Nat) {base : List Term} (later : Later (typedBy base) (typedBy types)) {written : WrittenBlock} {ids : List Int} {k : Bool} {e : Value} {out : Nat} {results : List Value} {state : State} {next : List Value → State → Prop} {post : Post} (easy : post.easy)
    (e_is : state.read (recursors% "e") = some e) (made_is : state.read (recursors% "made") = some (.object out)) (ready : Ready world own e state.globals state.objects) (listed : (hide own state.objects)[out]? = some (.list results)) (long : results.length = made.length)
    (each : ∀ (place : Nat) value, results[place]? = some value → ∃ type facts, RecursorAt world m written counts made names ids k place types (hide own state.objects) type facts value ∧ type.frees = [])
    (goes : ∀ one locals objects' told, Sees state.objects objects' → MadeRecursors world base m written counts made names ids k (hide own objects') told (.object out) → next [one, .object out] ⟨locals, state.globals, objects', state.world⟩) :
    doesAll (checking depth) [recursors_statement% 3, recursors_statement% 4] state next post := by
  obtain ⟨told, told_long, told_is⟩ := listed_each results (fun place value (one : Term × Recursor) => RecursorAt world m written counts made names ids k place types (hide own state.objects) one.1 one.2 value ∧ one.1.frees = []) fun place value at_ =>
    let ⟨type, facts, is⟩ := each place value at_; ⟨(type, facts), is⟩
  refine statement_first (recursors_checked whole _ (own := own) (items := results) (asked := told.map Prod.fst) (names := names) (by easily) e_is made_is ready listed (fun place value at_ => ?_) fun locals5 objects5 raw5 ranks made_is => ?_)
  · have low : place < told.length := by rw [told_long]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨⟨_, _, -, -, address, name, l, x, k', rfl, there, named, hx, -⟩, bare⟩ := told_is place value _ at_ (List.getElem?_eq_getElem low)
    exact ⟨told[place].1, by simp [List.getElem?_map, List.getElem?_eq_getElem low], address, name, l, x, _, rfl, there, named, hx, fun id among => by rw [bare] at among; cases among⟩
  turning [State.read, made_is]
  refine goes _ locals5 objects5 told raw5 ⟨types, out, results, later, rfl, hide_kept raw5 listed (by nofun), long, told_long.trans long, fun place value one at_ is => ?_⟩
  obtain ⟨right, bare⟩ := told_is place value one at_ is
  exact ⟨right.still (fun is => is) (hide_kept raw5), bare, ranks place one.1 (List.getElem?_eq_some_iff.mp at_).1 (by rw [List.getElem?_map, is]; rfl)⟩
rests_on recursors_end
theorem AllMade.anew {state : State} (h : AllMade world own before block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects) (same : state.globals = before.globals) (same' : state.objects = before.objects) :
    AllMade world own state block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects := by
  obtain ⟨_, _, _, _⟩ := state; obtain ⟨_, _, _, _⟩ := before; cases same; cases same'
  exact { shared := h.shared, outside := h.outside, stands := h.stands, sees := h.sees, count := h.count, bound := h.bound, is := h.is, shares := h.shares, shares_cases := h.shares_cases, cases := h.cases, names := h.names, containers := h.containers, ids := h.ids, facts := h.facts }
theorem recursors_begin (whole : world.Whole) (depth : Nat) {e : Value} {first : WrittenType} {state : State} {post : Post} (easy : post.easy) (e_is : state.read (recursors% "e") = some e) (facts_is : state.read (recursors% "facts") = some (.object f))
    (ready : Ready world own e state.globals state.objects) (given : FactsGiven (hide own state.objects) block levels names plain nested counts anywhere found f) (apart : block.Apart) (first_is : plain.types[0]? = some first) (long : plain.types.length = block.families.length + nested.length)
    (constants_fit : ∀ family ∈ block.families, Fit world [] 0 (.constant family.id levels)) (standing_fit : ∀ family ∈ block.families, ∀ case ∈ family.cases, Fit world [] 0 (.constant case.id levels)) (headers_fit : ∀ type ∈ plain.types, Fit world [] 0 type.type) (cases_fit : ∀ type ∈ plain.types, ∀ case ∈ type.cases, Fit world [] 0 case)
    (goes : ∀ types s m news adds made R T p fields keys values slots objects', AllMade world own state block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects' → post (.value (.object R)) (({ state with objects := objects' } : State).write (recursors% "m") (.object R))) :
    does (checking depth) (recursors_statement% 0) state post := by
  turning [e_is, facts_is]
  onward making_goes (fun less _ => kernel whole less) ready given apart first_is long constants_fit standing_fit headers_fit cases_fit
  rintro _ _ ⟨types, s, m, news, adds, made, R, T, p, fields, keys, values, slots, objects1, rfl, rfl, all⟩
  exact goes types s m news adds made R T p fields keys values slots objects1 all
theorem ids_put (depth : Nat) {i : Value} {state : State} {post : Post} (m_is : state.read (recursors% "m") = some (.object R)) (ids_is : state.read (recursors% "ids") = some i) (there : state.objects[R]? = some (.record "Making" fields))
    (goes : post (.value i) { state with objects := state.objects.set R (.record "Making" (replaced "ids" i fields)) }) : does (checking depth) (recursors_statement% 1) state post := by
  turning [m_is, ids_is]
  rw [changed_is there _ _ _ rfl]
  exact ⟨by nofun, goes⟩
theorem recursors_listing (whole : world.Whole) (owned : world.Owned) (depth : Nat) {written : WrittenBlock} {ids : List Int} {k : Bool} {types0 : List Term} {objects0 : List Object} {held : List (Nat × Object)} {state : State} {post : Post} {backs : Backs world s m types0 objects0 R T p fields keys values slots} (easy : post.easy)
    (m_is : state.read (recursors% "m") = some (.object R)) (now : backs.Now types held state.objects) (shares : Shares world types s m written counts anywhere ((s.by held).seen state.objects) fields)
    (mades : SharesMade m made names ids ((s.by held).seen state.objects) fields) (recurring : Recurring world types m written made names ids)
    (k_is : ∃ f facts, fields.lookup "facts" = some (.object f) ∧ ((s.by held).seen state.objects)[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth k)) (long : made.length = written.types.length)
    (goes : ∀ types' objects' out results, Later (typedBy types) (typedBy types') → Sees ((s.by held).seen state.objects) ((s.by held).seen objects') → Beside world types' s held objects' → ((s.by held).seen objects')[out]? = some (.list results) → results.length = made.length → Recursors world m written counts made names ids k results types' ((s.by held).seen objects') →
      post (.value (.object out)) (({ state with objects := objects' } : State).write (recursors% "made") (.object out))) : does (checking depth) (recursors_statement% 2) state post := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  have m_now := fun globals objects world => (show (State.mk locals globals objects world).read (recursors% "m") = some (.object R) from m_is)
  obtain ⟨b, b_is, writes⟩ := id shares.block
  obtain ⟨B, blevels, _, rfl, block_there, Q, families, rfl, families_there, families_long, -⟩ := id writes
  turning [m_now, part_is (now.beside.is now.record), b_is, part_is (hide_sees block_there (by nofun)), List.lookup]
  refine (written_family_list_count _ (by exact hide_sees families_there (by nofun)) _).mpr ?_
  turning []
  refine (range_makes _ _ _ _).mpr ?_
  turning []
  onward places_listed now.beside families.length _ _ _
  rintro _ _ ⟨types3, objects3, P, rfl, since3, h3, rfl, places_there⟩
  turning [m_now]
  obtain ⟨f, facts, facts_is, facts_there, facts_k⟩ := k_is
  onward all_recursors_goes whole owned _ (state := State.mk _ _ _ _) (by exact now.goes since3 h3) (by exact shares.seen since3.sees since3.fits) (by exact mades.seen since3.sees) (recurring.still since3.extends) ⟨f, facts, facts_is, by exact since3.sees facts_there (by nofun), facts_k⟩ (by rw [long, ← families_long]; exact places_there)
  rintro _ _ ⟨types4, objects4, rfl, since4, h4, out, results, rfl, results_there, results_long, each⟩
  exact goes types4 objects4 out results (fun is => since4.extends (since3.extends is)) (Sees.then since3.sees since4.sees) h4 results_there results_long each
rests_on recursors_begin
rests_on ids_put
rests_on recursors_listing
/-- `recursors_made`. -/
theorem recursors_made_goes (whole : world.Whole) (owned : world.Owned) (depth : Nat) {e i : Value} {first : WrittenType} {k : Bool} {ids : List Int} {state : State}
    (ready : Ready world own e state.globals state.objects) (given : FactsGiven (hide own state.objects) block levels names plain nested counts anywhere found f) (k_is : ∃ facts, (hide own state.objects)[f]? = some (.record "InductiveFacts" facts) ∧ facts.lookup "k" = some (.truth k)) (ids_ : Items (hide own state.objects) (ids.map .int) i)
    (apart : block.Apart) (first_is : plain.types[0]? = some first) (long : plain.types.length = block.families.length + nested.length) (ids_long : ids.length = plain.types.length) (free : world.Room ids (recursor_levels anywhere names))
    (constants_fit : ∀ family ∈ block.families, Fit world [] 0 (.constant family.id levels)) (standing_fit : ∀ family ∈ block.families, ∀ case ∈ family.cases, Fit world [] 0 (.constant case.id levels)) (headers_fit : ∀ type ∈ plain.types, Fit world [] 0 type.type) (cases_fit : ∀ type ∈ plain.types, ∀ case ∈ type.cases, Fit world [] 0 case)
    (nested_fit : ∀ one ∈ nested, Fit world [] 0 one) (contains : Contained_all nested plain.parameters) (enough : plain.parameters ≤ first.type.spans) :
    Calls (checking depth) making_all% [e, .object f, i] state (Right fun value after => ∃ objects', after = { state with objects := objects' } ∧ Sees state.objects objects' ∧ Sees (hide own state.objects) (hide own objects') ∧
      ∃ types s m news adds made R T p fields keys values slots objects1 told, AllMade world own state block levels names plain nested counts anywhere found f types s m news adds made R T p fields keys values slots objects1 ∧
        MadeRecursors world types (m.filled made) (plain.stood m.types) counts made (recursor_levels anywhere names) ids k (hide own objects') told value) := by
  obtain ⟨locals, globals, objects, world'⟩ := state
  refine Calls.right (function := _) (by known) (by known) (by rfl) fun depth _ => block_starts ?_
  refine statement_first (recursors_begin whole depth (by easily) (by reads) (by reads) ready given apart first_is long constants_fit standing_fit headers_fit cases_fit fun types s m news adds made R T p fields keys values slots objects1 all => ?_)
  have ground := all.grounded (fun type among => (headers_fit type among).names_none) fun type among case inside => (cases_fit type among case inside).names_none
  have count := all.parameters_full first_is enough
  have types_long : m.types.length = plain.types.length := by rw [all.shares.long]; simp [WrittenBlock.stood, WrittenBlock.turned]
  obtain ⟨recurring, stays⟩ := all.recurring ground standing_fit (by rw [count]; exact contains) (ids_long.trans types_long.symm) free
  obtain ⟨objects2, objects_is, h2, sees2, shares, mades, backs⟩ := all.with_ids ground nested_fit ids_
  have record := all.stands.is (place := R) (object := .record "Making" fields) (by simp [closing])
  have facts_is : (replaced "ids" i fields).lookup "facts" = some (.object f) := by rw [lookup_replaced, ite_eq_right (by simp)]; exact all.facts
  refine statement_next (ids_put (R := R) (i := i) depth (by reads) (by reads) (by exact record) ?_)
  dsimp only [State.write]
  rw [← objects_is]
  generalize replaced "ids" i fields = fields1 at h2 shares mades backs facts_is
  obtain ⟨facts, facts_there, facts_k⟩ := k_is
  have onto2 : Sees (hide own objects) ((s.by (closing R T p fields1 keys values slots)).seen objects2) := Sees.then all.sees sees2
  have made_long : made.length = (plain.stood m.types).types.length := by
    obtain ⟨_, _, _, _, -, -, -, -, binds⟩ := all.bound
    have := binds.minors; simp only [WrittenBlock.stood, WrittenBlock.turned, List.length_map] at this ⊢; exact this
  refine statement_next (recursors_listing whole owned depth (backs := backs) (k := k) (by easily) (by simp [State.write, State.read, lookup_replaced]) ⟨h2, fun _ among => among, fun there _ => there, fun is => is⟩ shares mades recurring ⟨f, facts, facts_is, by exact onto2 facts_there (by nofun), facts_k⟩ made_long fun types4 objects4 out results later4 sees4 h4 results_there results_long each => ?_)
  have shows : Sees ((s.by (closing R T p fields1 keys values slots)).seen objects4) (hide own objects4) := shown_beside ready.old all.outside
  have raw4 : Sees objects objects4 := h4.outlasts all.outside (Sees.then onto2 sees4)
  refine statements_rest (recursors_end whole depth later4 (own := own) (m := m.filled made) (written := plain.stood m.types) (counts := counts) (names := recursor_levels anywhere names) (ids := ids) (k := k) (types := types4) (e := e) (out := out) (results := results) (by easily) (by simp [State.write, State.read, lookup_replaced]) (by simp [State.write, State.read, lookup_replaced]) (by exact ready.seen raw4) (by exact shows results_there (by nofun)) results_long (fun place value at_ => ?_) fun one locals5 objects5 told raw5 are => ?_)
  · obtain ⟨type, facts, is⟩ := each place value at_
    obtain ⟨_, _, -, right, -⟩ := id is
    exact ⟨type, facts, is.still (fun is => is) shows, right.closed (ground.draws.seen rfl rfl rfl) (fun one among => (nested_fit _ (all.container.2 one among)).names_none) stays⟩
  exact ⟨objects5, rfl, Sees.then raw4 raw5, hide_kept (Sees.then raw4 raw5), types, s, m, news, adds, made, R, T, p, fields, keys, values, slots, objects1, told, all.anew rfl rfl, are⟩
rests_on recursors_made_goes
end Language.Kernel
